module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urmee Maitra, Ashish R. Hota, Rohit Gupta,
   Alfred O. Hero, "Optimal protection and vaccination against epidemics with reinfection risk",
   arXiv:2504.08191, https://arxiv.org/abs/2504.08191. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08191.Model
public import Papers.arxiv_2504_08191.OptimalControl
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Existence of Singular Controls and Numerical Parameter Regimes

Formalizes Section 4 (`\label{sec5}`, `main.tex:468-660`) and
Section 5 Table 1 parameter regimes (`\label{sec:numerical}`, `main.tex:662-682`) of Urmee Maitra,
Ashish R. Hota, Rohit Gupta, and Alfred O. Hero, *Optimal protection and vaccination against
epidemics with reinfection risk* (`arXiv:2504.08191`):

1. **Vector-field Lie brackets (`\eqref{eq:lie_bracket}`, `\eqref{eq:dphi_matrix_new}`,
   `\eqref{eq:ddot_phiv}`)**: coordinate formulas for `[f, g_V]`, `[g_V, g_V]`, `[g_P, g_V]`,
   `[f, [g_P, g_V]]`, `[g_P, [g_P, g_V]]`, and `[g_V, [g_P, g_V]]` via `VectorField.lieBracket ℝ`.
2. **Higher time-derivatives of `ϕ_V(t)` (`\eqref{eq:phi_c_new}`–`\eqref{eq:ddphi_c_new}`)**:
   pointwise differentiability of `ϕ_V(t)` and `⟪λ(t), [g_P, g_V](z(t))⟫` along Pontryagin
   extremals without differentiating `u(t)`, and necessary vanishing identities on singular
   intervals (`\eqref{eq:lamb_gpgv=0}`).
3. **Simultaneous non-singularity (Assumption 1 & Proposition 2)**:
   under `CompromisedImmunity` (`β < β̂`), the determinant identity `\eqref{eq:det}` rules out
   simultaneous singularity of `u_P` and `u_V` on any open time interval `I ⊆ [0, T]`.
4. **Non-singularity of vaccination (Assumption 2 & Theorem 3)**:
   linear decomposition `\eqref{eq:ep_mu_kap}`, impossibility of `κ = -1` and `κ = -1 / u_{Pmin}`,
   and strict non-singularity (hence bang-bang structure) of `u_V` on every open interval `I`.
5. **Section 5 Table 1 parameter witnesses**: concrete `SIRIParams` instances
   for Cases 1–3 verifying Assumptions 1–2 and `γ < β̂ u_{Pmin}` in Cases 1–2 and their violation
   in Case 3.

## Source correspondence

- `main.tex` (`arXiv:2504.08191`):
  - Eqs. `\eqref{eq:dphi_matrix_new}` and `\eqref{eq:ddot_phiv}` (`main.tex:518-530, 571-588`):
    `lieBracket_mayerDrift_mayerVacc`, `lieBracket_mayerVacc_mayerVacc`,
    `lieBracket_mayerProt_mayerVacc`, `lieBracket_mayerDrift_protVacc`,
    `lieBracket_mayerProt_protVacc`, `lieBracket_mayerVacc_protVacc`.
  - Eqs. `\eqref{eq:phi_c_new}`–`\eqref{eq:ddphi_c_new}` (`main.tex:482-490, 565-569, 608-617`):
    `hasDerivAt_mayerSwitchingVacc`, `hasDerivAt_inner_protVacc`,
    `inner_protVacc_eq_zero_of_isSingularOn`,
    `second_deriv_mayerSwitchingVacc_eq_zero_of_isSingularOn`.
  - Assumption 1 (`\label{assump:comp_imm}`, `main.tex:492-495`) & Proposition 2
    (`\label{prop:simul_sing}`, `main.tex:500-557`): `CompromisedImmunity`, `simulSingMatrix`,
    `simulSingMatrix_det`, `simulSingMatrix_det_eq`, `no_simultaneous_singularity`.
  - Assumption 2 (`\label{assump:beta_c_i}`, `main.tex:591-599`) & Theorem 3
    (`\label{theorem:uv_nonsing}`, `main.tex:602-655`): `VaccinationNonsingularityAssumptions`,
    `singDecompEps`, `singDecompMu`, `singDecompKappa`, `lieBracket_mayerProt_protVacc_decomp`,
    `kappa_eq_neg_one_impossible`, `kappa_eq_neg_inv_uPMin_impossible`, `vaccination_nonsingular`,
    `vaccination_bang_bang_on_const_sign`.
  - Section 5 Table 1 (`\label{table1}`, `main.tex:664-682`): `case1Params`, `case2Params`,
    `case3Params`, `case1Params_valid`, `case2Params_valid`, `case3Params_violates`.

## Formalization Notes

- In Assumption 2(i) (`\label{assump:beta_c_i}`, `main.tex:594`) and `main.tex:630`, the condition
  is printed with a sign typo as `(β - β̂)(c_I - c_P) ≠ -β c_V γ` rather than
  `(β̂ - β)(c_I - c_P) ≠ -β c_V γ` (equivalently `(β - β̂)(c_I - c_P) ≠ β c_V γ`), which is the
  actual non-vanishing condition for the denominator `(β̂ - β)(c_I - c_P) + β c_V γ` of `κ(z)` in
  Eq. `\eqref{eq:ep_mu_kap}` (`main.tex:627`). `VaccinationNonsingularityAssumptions.cond_i` uses
  the sharp repaired inequality `(β̂ - β)(c_I - c_P) ≠ -β c_V γ`, and
  `assumption2_printed_cond_i_vanishing_denom` exhibits a valid parameter vector satisfying the
  printed inequality together with `β < β̂` and Assumptions 2(ii)–(iii) where the denominator of
  `κ(z)` vanishes.
- In Eq. `\eqref{eq:up_contradict1}` (`main.tex:644`), the factor `β β̂ c_V` is omitted on the
  right-hand side `2 x^*_I(t)`, and in Eq. `\eqref{eq:up_contradict2}` (`main.tex:649-652`), the
  term `- β c_V γ` from the denominator of `κ` is omitted; both inequalities remain strictly
  valid since `2 β β̂ c_V x^*_I(t) ≥ 0` and `- β c_V γ < 0`.
-/

namespace Papers.arxiv_2504_08191

open Filter Topology Metric Set
open scoped Matrix

public section

/-! ### Coordinate Fréchet derivatives and Lie brackets (`\eqref{eq:lie_bracket}`) -/

private noncomputable def zSLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := zS, map_add' := zS_add, map_smul' := fun a z ↦ by simp [zS_smul] }

private noncomputable def zRLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := zR, map_add' := zR_add, map_smul' := fun a z ↦ by simp [zR_smul] }

private lemma zSLM_apply (h : EuclideanSpace ℝ (Fin 3)) : zSLM h = zS h := rfl
private lemma zRLM_apply (h : EuclideanSpace ℝ (Fin 3)) : zRLM h = zR h := rfl

private lemma zC_zero : zC 0 = 0 := by
  have h := zC_smul (0 : ℝ) 0
  simpa using h

private lemma zS_zero : zS 0 = 0 := by
  have h := zS_smul (0 : ℝ) 0
  simpa using h

private lemma zR_zero : zR 0 = 0 := by
  have h := zR_smul (0 : ℝ) 0
  simpa using h

private lemma zC_neg (z : EuclideanSpace ℝ (Fin 3)) : zC (-z) = -zC z := by
  simpa using zC_smul (-1 : ℝ) z

private lemma zS_neg (z : EuclideanSpace ℝ (Fin 3)) : zS (-z) = -zS z := by
  simpa using zS_smul (-1 : ℝ) z

private lemma zR_neg (z : EuclideanSpace ℝ (Fin 3)) : zR (-z) = -zR z := by
  simpa using zR_smul (-1 : ℝ) z

private lemma zC_sub (z w : EuclideanSpace ℝ (Fin 3)) : zC (z - w) = zC z - zC w := by
  rw [sub_eq_add_neg, zC_add, zC_neg, sub_eq_add_neg]

private lemma zS_sub (z w : EuclideanSpace ℝ (Fin 3)) : zS (z - w) = zS z - zS w := by
  rw [sub_eq_add_neg, zS_add, zS_neg, sub_eq_add_neg]

private lemma zR_sub (z w : EuclideanSpace ℝ (Fin 3)) : zR (z - w) = zR z - zR w := by
  rw [sub_eq_add_neg, zR_add, zR_neg, sub_eq_add_neg]

private noncomputable def mkMayerStateCLM (dc ds dr : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  dc.smulRight (mkMayerState 1 0 0) + ds.smulRight (mkMayerState 0 1 0) +
    dr.smulRight (mkMayerState 0 0 1)

private lemma mkMayerStateCLM_apply (dc ds dr : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (h : EuclideanSpace ℝ (Fin 3)) :
    mkMayerStateCLM dc ds dr h = mkMayerState (dc h) (ds h) (dr h) := by
  rw [← mkMayerState_eta (mkMayerStateCLM dc ds dr h)]
  simp [mkMayerStateCLM, zC_add, zS_add, zR_add, zC_smul, zS_smul, zR_smul]

private lemma hasFDerivAt_mkMayerState {c s r : EuclideanSpace ℝ (Fin 3) → ℝ}
    {dc ds dr : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {z : EuclideanSpace ℝ (Fin 3)}
    (hc : HasFDerivAt c dc z) (hs : HasFDerivAt s ds z) (hr : HasFDerivAt r dr z) :
    HasFDerivAt (fun w ↦ mkMayerState (c w) (s w) (r w)) (mkMayerStateCLM dc ds dr) z := by
  have heq : (fun w ↦ mkMayerState (c w) (s w) (r w)) = fun w ↦
      c w • mkMayerState 1 0 0 + s w • mkMayerState 0 1 0 + r w • mkMayerState 0 0 1 := by
    ext w
    rw [← mkMayerState_eta (_ + _ + _)]
    simp [zC_add, zS_add, zR_add, zC_smul, zS_smul, zR_smul]
  rw [heq]
  exact ((hc.smul_const (mkMayerState 1 0 0)).add (hs.smul_const (mkMayerState 0 1 0))).add
    (hr.smul_const (mkMayerState 0 0 1))

private lemma hasFDerivAt_one_sub_zS_sub_zR (z : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun w ↦ 1 - zS w - zR w) (-zSLM - zRLM) z := by
  have h1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) 0 z :=
    hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) z
  convert (h1.sub zSLM.hasFDerivAt).sub zRLM.hasFDerivAt using 1
  · ext h; simp [zSLM, zRLM]
  · rw [zero_sub]

private lemma hasFDerivAt_zS_mul_inf (z : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun w ↦ zS w * (1 - zS w - zR w))
      ((1 - zS z - zR z) • zSLM + zS z • (-zSLM - zRLM)) z := by
  convert zSLM.hasFDerivAt.mul (hasFDerivAt_one_sub_zS_sub_zR z) using 1
  · rfl
  · exact add_comm ((1 - zS z - zR z) • zSLM) (zS z • (-zSLM - zRLM))

private lemma hasFDerivAt_zR_mul_inf (z : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun w ↦ zR w * (1 - zS w - zR w))
      ((1 - zS z - zR z) • zRLM + zR z • (-zSLM - zRLM)) z := by
  convert zRLM.hasFDerivAt.mul (hasFDerivAt_one_sub_zS_sub_zR z) using 1
  · rfl
  · exact add_comm ((1 - zS z - zR z) • zRLM) (zR z • (-zSLM - zRLM))

private lemma hasFDerivAt_mayerDrift (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (mayerDrift p)
      (mkMayerStateCLM
        (p.cP • (zSLM + zRLM) + p.cI • (-zSLM - zRLM)) 0 (p.gamma • (-zSLM - zRLM))) z := by
  have h0 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) 0 z :=
    hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z
  rw [funext (mayerDrift_def p)]
  refine hasFDerivAt_mkMayerState ?_ h0 ?_
  · exact ((zSLM.hasFDerivAt.add zRLM.hasFDerivAt).const_mul p.cP).add
      ((hasFDerivAt_one_sub_zS_sub_zR z).const_mul p.cI)
  · exact (hasFDerivAt_one_sub_zS_sub_zR z).const_mul p.gamma

private lemma hasFDerivAt_mayerProtField (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (mayerProtField p)
      (mkMayerStateCLM
        ((-p.cP) • (zSLM + zRLM))
        ((-p.beta) • ((1 - zS z - zR z) • zSLM + zS z • (-zSLM - zRLM)))
        ((-p.betaHat) • ((1 - zS z - zR z) • zRLM + zR z • (-zSLM - zRLM)))) z := by
  rw [funext (mayerProtField_def p)]
  refine hasFDerivAt_mkMayerState
    ((zSLM.hasFDerivAt.add zRLM.hasFDerivAt).const_mul (-p.cP)) ?_ ?_
  · convert (hasFDerivAt_zS_mul_inf z).const_mul (-p.beta) using 1
    ext w; ring
  · convert (hasFDerivAt_zR_mul_inf z).const_mul (-p.betaHat) using 1
    ext w; ring

private lemma hasFDerivAt_mayerVaccField (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (mayerVaccField p) (mkMayerStateCLM (p.cV • zSLM) (-zSLM) zSLM) z := by
  rw [funext (mayerVaccField_def p)]
  exact hasFDerivAt_mkMayerState (zSLM.hasFDerivAt.const_mul p.cV)
    zSLM.hasFDerivAt.neg zSLM.hasFDerivAt

private lemma lieBracket_of_hasFDerivAt
    {V W : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {DV DW : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {z : EuclideanSpace ℝ (Fin 3)} (hV : HasFDerivAt V DV z) (hW : HasFDerivAt W DW z) :
    VectorField.lieBracket ℝ V W z = DW (V z) - DV (W z) := by
  rw [VectorField.lieBracket, hV.fderiv, hW.fderiv]

/-- Lie bracket `[f, g_V](z) = 0` (`\eqref{eq:dphi_matrix_new}`, `main.tex:519-523`). -/
theorem lieBracket_mayerDrift_mayerVacc (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) :
    VectorField.lieBracket ℝ (mayerDrift p) (mayerVaccField p) z = 0 := by
  rw [lieBracket_of_hasFDerivAt (hasFDerivAt_mayerDrift p z) (hasFDerivAt_mayerVaccField p z),
    mayerDrift_def, mayerVaccField_def, ← mkMayerState_eta (_ - _), ← mkMayerState_eta 0]
  simp only [zC_sub, zS_sub, zR_sub, mkMayerStateCLM_apply, zC_mkMayerState, zS_mkMayerState,
    zR_mkMayerState, add_apply, sub_apply, neg_apply, smul_apply, zero_apply, smul_eq_mul,
    zSLM_apply, zRLM_apply, zC_zero, zS_zero, zR_zero]
  congr 1 <;> ring

/-- Lie bracket `[g_V, g_V](z) = 0` (`main.tex:564`). -/
theorem lieBracket_mayerVacc_mayerVacc (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) :
    VectorField.lieBracket ℝ (mayerVaccField p) (mayerVaccField p) z = 0 := by
  simp

/-- Lie bracket `[g_P, g_V](z)` in Eq. `\eqref{eq:dphi_matrix_new}` (`main.tex:524-528`). -/
theorem lieBracket_mayerProt_mayerVacc (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) :
    VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p) z =
      mkMayerState (-p.beta * p.cV * zS z * (1 - zS z - zR z)) 0
        (-zS z * (p.beta - p.betaHat) * (1 - zS z - zR z)) := by
  rw [lieBracket_of_hasFDerivAt (hasFDerivAt_mayerProtField p z) (hasFDerivAt_mayerVaccField p z),
    mayerProtField_def, mayerVaccField_def, ← mkMayerState_eta (_ - _)]
  simp only [zC_sub, zS_sub, zR_sub, mkMayerStateCLM_apply, zC_mkMayerState, zS_mkMayerState,
    zR_mkMayerState, add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, zSLM_apply,
    zRLM_apply]
  congr 1 <;> ring

private lemma hasFDerivAt_protVacc (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p))
      (mkMayerStateCLM
        ((-p.beta * p.cV) • ((1 - zS z - zR z) • zSLM + zS z • (-zSLM - zRLM))) 0
        ((-(p.beta - p.betaHat)) • ((1 - zS z - zR z) • zSLM + zS z • (-zSLM - zRLM)))) z := by
  have h0 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) 0 z :=
    hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z
  rw [funext (lieBracket_mayerProt_mayerVacc p)]
  refine hasFDerivAt_mkMayerState ?_ h0 ?_
  · convert (hasFDerivAt_zS_mul_inf z).const_mul (-p.beta * p.cV) using 1
    ext w; ring
  · convert (hasFDerivAt_zS_mul_inf z).const_mul (-(p.beta - p.betaHat)) using 1
    ext w; ring

/-- Iterated Lie bracket `[f, [g_P, g_V]](z)` in Eq. `\eqref{eq:ddot_phiv}`
(`main.tex:572-576`). -/
theorem lieBracket_mayerDrift_protVacc (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) :
    VectorField.lieBracket ℝ (mayerDrift p)
        (VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p)) z =
      mkMayerState
        (zS z * (1 - zS z - zR z) *
          ((p.betaHat - p.beta) * (p.cI - p.cP) + p.beta * p.cV * p.gamma))
        0 0 := by
  rw [lieBracket_of_hasFDerivAt (hasFDerivAt_mayerDrift p z) (hasFDerivAt_protVacc p z),
    mayerDrift_def, lieBracket_mayerProt_mayerVacc, ← mkMayerState_eta (_ - _)]
  simp only [zC_sub, zS_sub, zR_sub, mkMayerStateCLM_apply, zC_mkMayerState, zS_mkMayerState,
    zR_mkMayerState, add_apply, sub_apply, neg_apply, smul_apply, zero_apply, smul_eq_mul,
    zSLM_apply, zRLM_apply]
  congr 1 <;> ring

/-- Iterated Lie bracket `[g_P, [g_P, g_V]](z)` in Eq. `\eqref{eq:ddot_phiv}`
(`main.tex:577-581`). -/
theorem lieBracket_mayerProt_protVacc (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) :
    VectorField.lieBracket ℝ (mayerProtField p)
        (VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p)) z =
      mkMayerState
        (zS z * (1 - zS z - zR z) *
          ((p.betaHat - p.beta) * p.cP +
            p.beta ^ 2 * p.cV * (1 - zR z - 2 * zS z) -
            p.beta * p.betaHat * p.cV * zR z))
        (p.beta * zS z ^ 2 * (p.beta - p.betaHat) * (1 - zS z - zR z))
        (zS z * (p.beta - p.betaHat) * (1 - zS z - zR z) *
          ((p.beta - p.betaHat) * (1 - zR z) + (p.betaHat - 2 * p.beta) * zS z)) := by
  rw [lieBracket_of_hasFDerivAt (hasFDerivAt_mayerProtField p z) (hasFDerivAt_protVacc p z),
    mayerProtField_def, lieBracket_mayerProt_mayerVacc, ← mkMayerState_eta (_ - _)]
  simp only [zC_sub, zS_sub, zR_sub, mkMayerStateCLM_apply, zC_mkMayerState, zS_mkMayerState,
    zR_mkMayerState, add_apply, sub_apply, neg_apply, smul_apply, zero_apply, smul_eq_mul,
    zSLM_apply, zRLM_apply]
  congr 1 <;> ring

/-- Iterated Lie bracket `[g_V, [g_P, g_V]](z) = -[g_P, g_V](z)` in Eq. `\eqref{eq:ddot_phiv}`
(`main.tex:582-587`). -/
theorem lieBracket_mayerVacc_protVacc (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) :
    VectorField.lieBracket ℝ (mayerVaccField p)
        (VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p)) z =
      -VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p) z := by
  rw [lieBracket_of_hasFDerivAt (hasFDerivAt_mayerVaccField p z) (hasFDerivAt_protVacc p z),
    mayerVaccField_def, lieBracket_mayerProt_mayerVacc, ← mkMayerState_eta (_ - _),
    ← mkMayerState_eta (-mkMayerState _ _ _)]
  simp only [zC_sub, zS_sub, zR_sub, zC_neg, zS_neg, zR_neg, mkMayerStateCLM_apply,
    zC_mkMayerState, zS_mkMayerState, zR_mkMayerState, add_apply, sub_apply, neg_apply,
    smul_apply, zero_apply, smul_eq_mul, zSLM_apply, zRLM_apply]
  congr 1 <;> ring

/-! ### Time derivatives of `ϕ_V(t)` along PMP extremals
(`\eqref{eq:phi_c_new}`–`\eqref{eq:ddphi_c_new}`) -/

private noncomputable def mayerFieldFDeriv (p : SIRIParams) (u : ℝ × ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mkMayerStateCLM
    (p.cP • (zSLM + zRLM) + p.cI • (-zSLM - zRLM)) 0 (p.gamma • (-zSLM - zRLM)) +
  u.1 • mkMayerStateCLM
    ((-p.cP) • (zSLM + zRLM))
    ((-p.beta) • ((1 - zS z - zR z) • zSLM + zS z • (-zSLM - zRLM)))
    ((-p.betaHat) • ((1 - zS z - zR z) • zRLM + zR z • (-zSLM - zRLM))) +
  u.2 • mkMayerStateCLM (p.cV • zSLM) (-zSLM) zSLM

private lemma hasFDerivAt_mayerField (p : SIRIParams) (u : ℝ × ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (mayerField p u) (mayerFieldFDeriv p u z) z := by
  rw [funext (mayerField_def p u)]
  exact ((hasFDerivAt_mayerDrift p z).add ((hasFDerivAt_mayerProtField p z).const_smul u.1)).add
    ((hasFDerivAt_mayerVaccField p z).const_smul u.2)

private lemma inner_mayerCostateField_eq_neg (p : SIRIParams)
    (z lam v : EuclideanSpace ℝ (Fin 3)) (u : ℝ × ℝ) :
    inner ℝ (mayerCostateField p z u lam) v = -inner ℝ lam (mayerFieldFDeriv p u z v) := by
  rw [mayerCostateField_def, real_inner_comm, inner_mkMayerState_left]
  have hrhs : mayerFieldFDeriv p u z v =
      mkMayerState (zC (mayerFieldFDeriv p u z v)) (zS (mayerFieldFDeriv p u z v))
        (zR (mayerFieldFDeriv p u z v)) :=
    (mkMayerState_eta (mayerFieldFDeriv p u z v)).symm
  rw [hrhs, inner_mkMayerState_left]
  simp only [mayerFieldFDeriv, zC_add, zS_add, zR_add, zC_smul, zS_smul, zR_smul,
    mkMayerStateCLM_apply, zC_mkMayerState, zS_mkMayerState, zR_mkMayerState,
    add_apply, sub_apply, neg_apply, smul_apply, zero_apply, smul_eq_mul,
    zSLM_apply, zRLM_apply]
  have hlamS : lamS v = zS v := by
    calc lamS v = lamS (mkMayerState (zC v) (zS v) (zR v)) := by rw [mkMayerState_eta]
      _ = zS v := lamS_mkMayerState _ _ _
  have hlamR : lamR v = zR v := by
    calc lamR v = lamR (mkMayerState (zC v) (zS v) (zR v)) := by rw [mkMayerState_eta]
      _ = zR v := lamR_mkMayerState _ _ _
  rw [hlamS, hlamR]
  ring

private lemma hasDerivAt_inner_costate_vectorField {p : SIRIParams}
    {z lam : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ × ℝ} {t : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Dg : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hg : HasFDerivAt g Dg (z t))
    (hz : HasDerivAt z (mayerField p (u t) (z t)) t)
    (hlam : HasDerivAt lam (mayerCostateField p (z t) (u t) (lam t)) t) :
    HasDerivAt (fun τ ↦ inner ℝ (lam τ) (g (z τ)))
      (inner ℝ (lam t) (VectorField.lieBracket ℝ (mayerDrift p) g (z t)) +
        (u t).1 * inner ℝ (lam t) (VectorField.lieBracket ℝ (mayerProtField p) g (z t)) +
        (u t).2 * inner ℝ (lam t) (VectorField.lieBracket ℝ (mayerVaccField p) g (z t))) t := by
  have hprod : HasDerivAt (fun τ ↦ inner ℝ (lam τ) (g (z τ)))
      (inner ℝ (lam t) (Dg (mayerField p (u t) (z t))) +
        inner ℝ (mayerCostateField p (z t) (u t) (lam t)) (g (z t))) t :=
    hlam.inner ℝ (hg.comp_hasDerivAt t hz)
  convert hprod using 1
  rw [inner_mayerCostateField_eq_neg, ← (hasFDerivAt_mayerField p (u t) (z t)).fderiv,
    ← hg.fderiv, ← sub_eq_add_neg, ← inner_sub_right]
  have hd0 := (hasFDerivAt_mayerDrift p (z t)).differentiableAt
  have hd1 := (hasFDerivAt_mayerProtField p (z t)).differentiableAt
  have hd2 := (hasFDerivAt_mayerVaccField p (z t)).differentiableAt
  have hfield : mayerField p (u t) =
      mayerDrift p + (u t).1 • mayerProtField p + (u t).2 • mayerVaccField p :=
    funext (mayerField_def p (u t))
  have hlb : VectorField.lieBracket ℝ (mayerField p (u t)) g (z t) =
      VectorField.lieBracket ℝ (mayerDrift p) g (z t) +
        (u t).1 • VectorField.lieBracket ℝ (mayerProtField p) g (z t) +
        (u t).2 • VectorField.lieBracket ℝ (mayerVaccField p) g (z t) := by
    rw [hfield,
      VectorField.lieBracket_add_left (hd0.add (hd1.const_smul _)) (hd2.const_smul _),
      VectorField.lieBracket_add_left hd0 (hd1.const_smul _),
      VectorField.lieBracket_const_smul_left hd1, VectorField.lieBracket_const_smul_left hd2]
  rw [← VectorField.lieBracket, hlb, inner_add_right, inner_add_right, inner_smul_right,
    inner_smul_right]

/-- First time-derivative of `ϕ_V(t) = mayerSwitchingVacc p (z t) (lam t)` along a PMP extremal
trajectory without differentiability assumptions on `u` (`\eqref{eq:dphi_c_new}`,
`main.tex:485, 517`). -/
theorem hasDerivAt_mayerSwitchingVacc {p : SIRIParams}
    {z lam : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ × ℝ} {t : ℝ}
    (hz : HasDerivAt z (mayerField p (u t) (z t)) t)
    (hlam : HasDerivAt lam (mayerCostateField p (z t) (u t) (lam t)) t) :
    HasDerivAt (fun τ ↦ mayerSwitchingVacc p (z τ) (lam τ))
      ((u t).1 * inner ℝ (lam t)
        (VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p) (z t))) t := by
  simp_rw [mayerSwitchingVacc_def]
  convert hasDerivAt_inner_costate_vectorField (hasFDerivAt_mayerVaccField p (z t)) hz hlam using 1
  simp [lieBracket_mayerDrift_mayerVacc, lieBracket_mayerVacc_mayerVacc]

/-- Time-derivative of `t ↦ ⟪λ(t), [g_P, g_V](z(t))⟫` along a PMP extremal trajectory without
differentiability assumptions on `u` (`\eqref{eq:ddot_phiv}`, `main.tex:565-569`). -/
theorem hasDerivAt_inner_protVacc {p : SIRIParams}
    {z lam : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ × ℝ} {t : ℝ}
    (hz : HasDerivAt z (mayerField p (u t) (z t)) t)
    (hlam : HasDerivAt lam (mayerCostateField p (z t) (u t) (lam t)) t) :
    HasDerivAt
      (fun τ ↦ inner ℝ (lam τ)
        (VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p) (z τ)))
      (inner ℝ (lam t) (VectorField.lieBracket ℝ (mayerDrift p)
        (VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p)) (z t)) +
        (u t).1 * inner ℝ (lam t) (VectorField.lieBracket ℝ (mayerProtField p)
          (VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p)) (z t)) +
        (u t).2 * inner ℝ (lam t) (VectorField.lieBracket ℝ (mayerVaccField p)
          (VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p)) (z t))) t :=
  hasDerivAt_inner_costate_vectorField (hasFDerivAt_protVacc p (z t)) hz hlam

/-- Vanishing of `⟪λ(t), [g_P, g_V](z(t))⟫` on any singular interval `I ⊆ [0, T]` for `ϕ_V`
(Eq. `\eqref{eq:lamb_gpgv=0}`, `main.tex:609-612`). -/
theorem inner_protVacc_eq_zero_of_isSingularOn {p : SIRIParams} {T : ℝ} {I : Set ℝ}
    {z lam : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ × ℝ}
    (hext : IsPMPExtremal p T z lam u) (hI : I ⊆ Icc 0 T)
    (hsing : IsSingularOn (fun t ↦ mayerSwitchingVacc p (z t) (lam t)) I)
    {t : ℝ} (ht : t ∈ I) :
    inner ℝ (lam t) (VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p) (z t)) = 0 := by
  rw [isPMPExtremal_iff] at hext
  rw [isSingularOn_iff] at hsing
  have hev : (fun τ ↦ mayerSwitchingVacc p (z τ) (lam τ)) =ᶠ[𝓝 t] 0 := by
    filter_upwards [hsing.1.mem_nhds ht] with τ hτ
    exact hsing.2.2 τ hτ
  have hd0 : HasDerivAt (fun τ ↦ mayerSwitchingVacc p (z τ) (lam τ)) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  have hd1 := hasDerivAt_mayerSwitchingVacc (hext.2.2.1 t (hI ht)) (hext.2.2.2.1 t (hI ht))
  have hmul : (u t).1 * inner ℝ (lam t)
      (VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p) (z t)) = 0 :=
    hd1.unique hd0
  have hu1 : 0 < (u t).1 :=
    lt_of_lt_of_le p.uPMin_pos (mem_siriControlSet_iff.mp (hext.1 t (hI ht))).1
  exact (mul_eq_zero.mp hmul).resolve_left hu1.ne'

/-- Second-derivative singular identity for `ϕ_V` on any singular interval `I ⊆ [0, T]`
(`main.tex:613`). -/
theorem second_deriv_mayerSwitchingVacc_eq_zero_of_isSingularOn {p : SIRIParams} {T : ℝ}
    {I : Set ℝ} {z lam : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ × ℝ}
    (hext : IsPMPExtremal p T z lam u) (hI : I ⊆ Icc 0 T)
    (hsing : IsSingularOn (fun t ↦ mayerSwitchingVacc p (z t) (lam t)) I)
    {t : ℝ} (ht : t ∈ I) :
    inner ℝ (lam t) (VectorField.lieBracket ℝ (mayerDrift p)
      (VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p)) (z t)) +
      (u t).1 * inner ℝ (lam t) (VectorField.lieBracket ℝ (mayerProtField p)
        (VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p)) (z t)) = 0 := by
  have hsing' := isSingularOn_iff.mp hsing
  have hext' := isPMPExtremal_iff.mp hext
  have hev : (fun τ ↦ inner ℝ (lam τ)
      (VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p) (z τ))) =ᶠ[𝓝 t] 0 := by
    filter_upwards [hsing'.1.mem_nhds ht] with τ hτ
    exact inner_protVacc_eq_zero_of_isSingularOn hext hI hsing hτ
  have hd0 : HasDerivAt (fun τ ↦ inner ℝ (lam τ)
      (VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p) (z τ))) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  have hd1 := hasDerivAt_inner_protVacc (hext'.2.2.1 t (hI ht)) (hext'.2.2.2.1 t (hI ht))
  have hsum := hd1.unique hd0
  have hthird : inner ℝ (lam t) (VectorField.lieBracket ℝ (mayerVaccField p)
      (VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p)) (z t)) = 0 := by
    rw [lieBracket_mayerVacc_protVacc, inner_neg_right,
      inner_protVacc_eq_zero_of_isSingularOn hext hI hsing ht, neg_zero]
  rw [hthird, mul_zero, add_zero] at hsum
  exact hsum

/-! ### Assumption 1 and Proposition 2: simultaneous non-singularity -/

/-- Assumption 1 (`\label{assump:comp_imm}`, `main.tex:492-495`): compromised immunity where the
reinfection rate `β̂` exceeds the initial infection rate `β`. -/
def CompromisedImmunity (p : SIRIParams) : Prop :=
  p.beta < p.betaHat

/-- Matrix `Δ₁` whose columns are `g_V(z)`, `g_P(z)`, and `[f + u_P g_P, g_V](z)` in
Eq. `\eqref{eq:det}` (`main.tex:533-543`). -/
def simulSingMatrix (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) (uP : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![p.cV * zS z, -p.cP * (zS z + zR z), -p.beta * p.cV * zS z * (1 - zS z - zR z) * uP;
     -zS z, -p.beta * zS z * (1 - zS z - zR z), 0;
     zS z, -p.betaHat * zR z * (1 - zS z - zR z),
       (p.betaHat - p.beta) * zS z * (1 - zS z - zR z) * uP]

/-- Exact factored determinant identity `\eqref{eq:det}` (`main.tex:533-543`). -/
theorem simulSingMatrix_det (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) (uP : ℝ) :
    (simulSingMatrix p z uP).det =
      (!![p.cV, -p.cP * (zS z + zR z), -p.beta * p.cV;
          (-1 : ℝ), -p.beta * zS z * (1 - zS z - zR z), 0;
          (1 : ℝ), -p.betaHat * zR z * (1 - zS z - zR z), p.betaHat - p.beta]).det *
        (zS z ^ 2 * (1 - zS z - zR z) * uP) := by
  simp only [simulSingMatrix, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Polynomial factorization of `(simulSingMatrix p z uP).det` yielding Eq. `\eqref{eq:simul_xi}`
(`main.tex:546-555`). -/
theorem simulSingMatrix_det_eq (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) (uP : ℝ) :
    (simulSingMatrix p z uP).det =
      zS z ^ 2 * (1 - zS z - zR z) * uP * (zS z + zR z) *
        (p.cP * (p.beta - p.betaHat) - p.beta * p.betaHat * p.cV * (1 - zS z - zR z)) := by
  rw [simulSingMatrix_det]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **Proposition 2 (`\label{prop:simul_sing}`, `main.tex:500-557`).** Under `CompromisedImmunity p`
(`β < β̂`), the optimal controls `u_P` and `u_V` cannot be simultaneously singular on any open
time interval `I ⊆ [0, T]` along an endemic PMP extremal trajectory. -/
theorem no_simultaneous_singularity {p : SIRIParams} {T : ℝ} {I : Set ℝ}
    {z lam : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ × ℝ}
    (hcomp : CompromisedImmunity p)
    (hext : IsPMPExtremal p T z lam u)
    (hI : I ⊆ Icc 0 T)
    (hzS : ∀ t ∈ I, 0 < zS (z t))
    (hzI : ∀ t ∈ I, 0 < 1 - zS (z t) - zR (z t)) :
    ¬ (IsSingularOn (fun t ↦ mayerSwitchingProt p (z t) (lam t)) I ∧
       IsSingularOn (fun t ↦ mayerSwitchingVacc p (z t) (lam t)) I) := by
  rintro ⟨hsingP, hsingV⟩
  have hsingP' := isSingularOn_iff.mp hsingP
  have hsingV' := isSingularOn_iff.mp hsingV
  have hext' := isPMPExtremal_iff.mp hext
  obtain ⟨t, ht⟩ := hsingV'.2.1
  have htIcc : t ∈ Icc 0 T := hI ht
  have hlamC : lamC (lam t) = 1 :=
    costate_lamC_eq_one hext'.2.2.2.1 hext'.2.2.2.2.1 htIcc
  have hphiV : mayerSwitchingVacc p (z t) (lam t) = 0 := hsingV'.2.2 t ht
  have hphiP : mayerSwitchingProt p (z t) (lam t) = 0 := hsingP'.2.2 t ht
  have hlb0 : inner ℝ (lam t)
      (VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p) (z t)) = 0 :=
    inner_protVacc_eq_zero_of_isSingularOn hext hI hsingV ht
  rw [mayerSwitchingVacc_eq, hlamC] at hphiV
  rw [mayerSwitchingProt_eq, hlamC] at hphiP
  have hlb_coord :
      -p.beta * p.cV * zS (z t) * (1 - zS (z t) - zR (z t)) -
        lamR (lam t) * (zS (z t) * (p.beta - p.betaHat) * (1 - zS (z t) - zR (z t))) = 0 := by
    rw [lieBracket_mayerProt_mayerVacc, inner_mkMayerState_left, hlamC] at hlb0
    linarith
  have hdet_zero :
      zS (z t) ^ 2 * (1 - zS (z t) - zR (z t)) * (u t).1 * (zS (z t) + zR (z t)) *
        (p.cP * (p.beta - p.betaHat) -
          p.beta * p.betaHat * p.cV * (1 - zS (z t) - zR (z t))) = 0 := by
    linear_combination
      (-p.beta * (p.betaHat - p.beta) * zS (z t) ^ 2 * (1 - zS (z t) - zR (z t)) ^ 2 * (u t).1) *
        hphiV +
      ((p.betaHat - p.beta) * zS (z t) ^ 2 * (1 - zS (z t) - zR (z t)) * (u t).1) * hphiP +
      (zS (z t) * (1 - zS (z t) - zR (z t)) *
        (p.betaHat * zR (z t) + p.beta * zS (z t)) * (u t).1) * hlb_coord
  have hzSt : 0 < zS (z t) := hzS t ht
  have hzIt : 0 < 1 - zS (z t) - zR (z t) := hzI t ht
  have hu1 : 0 < (u t).1 :=
    lt_of_lt_of_le p.uPMin_pos (mem_siriControlSet_iff.mp (hext'.1 t htIcc)).1
  have hzRt : 0 ≤ zR (z t) := by
    have hs := mem_siriSimplex_iff.mp (hext'.2.1 t htIcc)
    simpa using hs.2.2.1
  have hpref_ne :
      zS (z t) ^ 2 * (1 - zS (z t) - zR (z t)) * (u t).1 * (zS (z t) + zR (z t)) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hzSt.ne') hzIt.ne') hu1.ne') (by linarith)
  have hlin : p.cP * (p.beta - p.betaHat) -
      p.beta * p.betaHat * p.cV * (1 - zS (z t) - zR (z t)) = 0 :=
    (mul_eq_zero.mp hdet_zero).resolve_left hpref_ne
  have hneg1 : p.cP * (p.beta - p.betaHat) < 0 :=
    mul_neg_of_pos_of_neg p.cP_pos (sub_neg.mpr hcomp)
  have hpos2 : 0 < p.beta * p.betaHat * p.cV * (1 - zS (z t) - zR (z t)) :=
    mul_pos (mul_pos (mul_pos p.beta_pos p.betaHat_pos) p.cV_pos) hzIt
  linarith

/-! ### Assumption 2 and Theorem 3: non-singularity of `u_V` -/

/-- Assumption 2 (`\label{assump:beta_c_i}`, `main.tex:591-599`): parameter and cost inequalities
ensuring non-singularity of the vaccination control input `u_V`, with the sign-repaired condition
(i) `(β̂ - β)(c_I - c_P) ≠ -β c_V γ` ensuring the denominator of `κ(z)` is nonzero. -/
structure VaccinationNonsingularityAssumptions (p : SIRIParams) : Prop where
  /-- Condition (i) (repaired from `main.tex:594`): `(β̂ - β)(c_I - c_P) ≠ -β c_V γ`. -/
  cond_i : (p.betaHat - p.beta) * (p.cI - p.cP) ≠ -p.beta * p.cV * p.gamma
  /-- Condition (ii): `(β - β̂)c_I + β β̂ c_V - β c_V γ < 0`. -/
  cond_ii :
    (p.beta - p.betaHat) * p.cI + p.beta * p.betaHat * p.cV - p.beta * p.cV * p.gamma < 0
  /-- Condition (iii): `(β - β̂)(c_I - c_P(1 - u_{Pmin})) + β β̂ c_V u_{Pmin} < 0`. -/
  cond_iii :
    (p.beta - p.betaHat) * (p.cI - p.cP * (1 - p.uPMin)) +
      p.beta * p.betaHat * p.cV * p.uPMin < 0

/-- Counterexample to the literal sign printed in Assumption 2(i) (`main.tex:594, 630`):
there exists a valid `SIRIParams` satisfying `CompromisedImmunity`, the printed inequality
`(β - β̂)(c_I - c_P) ≠ -β c_V γ`, and Assumptions 2(ii)–(iii), for which the denominator
`(β̂ - β)(c_I - c_P) + β c_V γ` of `κ(z)` in Eq. `\eqref{eq:ep_mu_kap}` vanishes. -/
theorem assumption2_printed_cond_i_vanishing_denom :
    ∃ p : SIRIParams,
      CompromisedImmunity p ∧
      (p.beta - p.betaHat) * (p.cI - p.cP) ≠ -p.beta * p.cV * p.gamma ∧
      ((p.beta - p.betaHat) * p.cI + p.beta * p.betaHat * p.cV - p.beta * p.cV * p.gamma < 0) ∧
      ((p.beta - p.betaHat) * (p.cI - p.cP * (1 - p.uPMin)) +
        p.beta * p.betaHat * p.cV * p.uPMin < 0) ∧
      (p.betaHat - p.beta) * (p.cI - p.cP) + p.beta * p.cV * p.gamma = 0 := by
  refine ⟨{
    beta := 1
    betaHat := 3
    gamma := 2
    uPMin := 1 / 2
    uVMax := 1 / 2
    cP := 6
    cV := 1
    cI := 5
    beta_pos := by norm_num
    betaHat_pos := by norm_num
    gamma_pos := by norm_num
    uPMin_pos := by norm_num
    uPMin_lt_one := by norm_num
    uVMax_pos := by norm_num
    uVMax_lt_one := by norm_num
    cP_pos := by norm_num
    cV_pos := by norm_num
    cI_pos := by norm_num
  }, ?_⟩
  dsimp [CompromisedImmunity]
  norm_num

/-- Coefficient `ε(z) = β x_S (β̂ - β)(1 - x_S - x_R)` in Eq. `\eqref{eq:ep_mu_kap}`
(`main.tex:625`). -/
def singDecompEps (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  p.beta * zS z * (p.betaHat - p.beta) * (1 - zS z - zR z)

/-- Coefficient `μ(z) = (β̂ - β)(1 - x_S - x_R)` in Eq. `\eqref{eq:ep_mu_kap}`
(`main.tex:626`). -/
def singDecompMu (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (p.betaHat - p.beta) * (1 - zS z - zR z)

/-- Coefficient `κ(z)` in Eq. `\eqref{eq:ep_mu_kap}` (`main.tex:627`). -/
noncomputable def singDecompKappa (p : SIRIParams) (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((p.betaHat - p.beta) * p.cP + p.beta * p.betaHat * p.cV * (1 - 2 * zS z - 2 * zR z)) /
    ((p.betaHat - p.beta) * (p.cI - p.cP) + p.beta * p.cV * p.gamma)

private lemma singDecomp_denom_ne_zero {p : SIRIParams}
    (hassump : VaccinationNonsingularityAssumptions p) :
    (p.betaHat - p.beta) * (p.cI - p.cP) + p.beta * p.cV * p.gamma ≠ 0 := by
  intro h0
  exact hassump.cond_i (by
    calc
      (p.betaHat - p.beta) * (p.cI - p.cP)
          = ((p.betaHat - p.beta) * (p.cI - p.cP) + p.beta * p.cV * p.gamma) -
              p.beta * p.cV * p.gamma := by ring
      _ = -p.beta * p.cV * p.gamma := by rw [h0]; ring)

/-- Basis decomposition `\eqref{eq:ep_mu_kap}` of `[g_P, [g_P, g_V]](z)` along `g_V(z)`,
`[g_P, g_V](z)`, and `[f, [g_P, g_V]](z)` (`main.tex:620-628`). -/
theorem lieBracket_mayerProt_protVacc_decomp {p : SIRIParams}
    (hassump : VaccinationNonsingularityAssumptions p) (z : EuclideanSpace ℝ (Fin 3)) :
    VectorField.lieBracket ℝ (mayerProtField p)
        (VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p)) z =
      singDecompEps p z • mayerVaccField p z +
        singDecompMu p z • VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p) z +
        singDecompKappa p z • VectorField.lieBracket ℝ (mayerDrift p)
          (VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p)) z := by
  have hden := singDecomp_denom_ne_zero hassump
  rw [lieBracket_mayerProt_protVacc, lieBracket_mayerProt_mayerVacc,
    lieBracket_mayerDrift_protVacc, mayerVaccField_def, ← mkMayerState_eta (_ + _ + _)]
  simp only [zC_add, zS_add, zR_add, zC_smul, zS_smul, zR_smul, zC_mkMayerState, zS_mkMayerState,
    zR_mkMayerState, singDecompEps, singDecompMu, singDecompKappa]
  congr 1
  · field_simp [hden]; ring
  · ring
  · ring

/-- Impossibility of `κ(z) = -1` (i.e. `u_P = 1`) on `0 ≤ 1 - z_S - z_R` under Assumption 2(ii)
(Eq. `\eqref{eq:up_contradict1}`, `main.tex:641-646`). -/
theorem kappa_eq_neg_one_impossible {p : SIRIParams}
    (hassump : VaccinationNonsingularityAssumptions p)
    {z : EuclideanSpace ℝ (Fin 3)} (hzI : 0 ≤ 1 - zS z - zR z) :
    singDecompKappa p z ≠ -1 := by
  intro hkap
  have hden := singDecomp_denom_ne_zero hassump
  unfold singDecompKappa at hkap
  rw [div_eq_iff hden] at hkap
  have hb := p.beta_pos
  have hbh := p.betaHat_pos
  have hcV := p.cV_pos
  have hpos : 0 ≤ 2 * p.beta * p.betaHat * p.cV * (1 - zS z - zR z) := by positivity
  have h2 := hassump.cond_ii
  nlinarith

/-- Impossibility of `κ(z) = -1 / u_{Pmin}` (i.e. `u_P = u_{Pmin}`) on `0 ≤ 1 - z_S - z_R` under
Assumption 2(iii) (Eq. `\eqref{eq:up_contradict2}`, `main.tex:648-653`). -/
theorem kappa_eq_neg_inv_uPMin_impossible {p : SIRIParams}
    (hassump : VaccinationNonsingularityAssumptions p)
    {z : EuclideanSpace ℝ (Fin 3)} (hzI : 0 ≤ 1 - zS z - zR z) :
    singDecompKappa p z ≠ -1 / p.uPMin := by
  intro hkap
  have hden := singDecomp_denom_ne_zero hassump
  unfold singDecompKappa at hkap
  rw [div_eq_div_iff hden p.uPMin_pos.ne'] at hkap
  have hb := p.beta_pos
  have hbh := p.betaHat_pos
  have hcV := p.cV_pos
  have hu := p.uPMin_pos
  have hgam := p.gamma_pos
  have hpos1 : 0 ≤ 2 * p.beta * p.betaHat * p.cV * p.uPMin * (1 - zS z - zR z) := by positivity
  have hpos2 : 0 < p.beta * p.cV * p.gamma := by positivity
  have h3 := hassump.cond_iii
  nlinarith

/-- **Theorem 3 (`\label{theorem:uv_nonsing}`, `main.tex:602-655`).** Under `CompromisedImmunity p`
and `VaccinationNonsingularityAssumptions p`, the vaccination control input `u_V` cannot be
singular on any open time interval `I ⊆ [0, T]` along an endemic PMP extremal trajectory. -/
theorem vaccination_nonsingular {p : SIRIParams} {T : ℝ} {I : Set ℝ}
    {z lam : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ × ℝ}
    (hcomp : CompromisedImmunity p)
    (hassump : VaccinationNonsingularityAssumptions p)
    (hext : IsPMPExtremal p T z lam u)
    (hI : I ⊆ Icc 0 T)
    (hzS : ∀ t ∈ I, 0 < zS (z t))
    (hzI : ∀ t ∈ I, 0 < 1 - zS (z t) - zR (z t)) :
    ¬ IsSingularOn (fun t ↦ mayerSwitchingVacc p (z t) (lam t)) I := by
  intro hsingV
  have hsingV' := isSingularOn_iff.mp hsingV
  have hext' := isPMPExtremal_iff.mp hext
  have hnotP : ¬ IsSingularOn (fun t ↦ mayerSwitchingProt p (z t) (lam t)) I := fun hsingP ↦
    no_simultaneous_singularity hcomp hext hI hzS hzI ⟨hsingP, hsingV⟩
  have hexP : ∃ t ∈ I, mayerSwitchingProt p (z t) (lam t) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnotP (isSingularOn_iff.mpr ⟨hsingV'.1, hsingV'.2.1, hall⟩)
  obtain ⟨t, ht, hphiP_ne⟩ := hexP
  have htIcc : t ∈ Icc 0 T := hI ht
  have hu1_bang : (u t).1 = p.uPMin ∨ (u t).1 = 1 := by
    rcases lt_or_gt_of_ne hphiP_ne with hneg | hpos
    · exact Or.inr (hamiltonian_min_uP_neg (hext'.1 t htIcc) (hext'.2.2.2.2.2 t htIcc) hneg)
    · exact Or.inl (hamiltonian_min_uP_pos (hext'.1 t htIcc) (hext'.2.2.2.2.2 t htIcc) hpos)
  have hphiV : inner ℝ (lam t) (mayerVaccField p (z t)) = 0 := by
    rw [← mayerSwitchingVacc_def]
    exact hsingV'.2.2 t ht
  have hlb1 : inner ℝ (lam t)
      (VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p) (z t)) = 0 :=
    inner_protVacc_eq_zero_of_isSingularOn hext hI hsingV ht
  have hlb2 := second_deriv_mayerSwitchingVacc_eq_zero_of_isSingularOn hext hI hsingV ht
  have hdecomp := congrArg (inner ℝ (lam t)) (lieBracket_mayerProt_protVacc_decomp hassump (z t))
  rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
    hphiV, hlb1, mul_zero, mul_zero, zero_add, zero_add] at hdecomp
  rw [hdecomp] at hlb2
  have hfactor : (1 + (u t).1 * singDecompKappa p (z t)) *
      inner ℝ (lam t) (VectorField.lieBracket ℝ (mayerDrift p)
        (VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p)) (z t)) = 0 := by
    linarith
  have hlamC : lamC (lam t) = 1 :=
    costate_lamC_eq_one hext'.2.2.2.1 hext'.2.2.2.2.1 htIcc
  have hbase_ne : inner ℝ (lam t) (VectorField.lieBracket ℝ (mayerDrift p)
      (VectorField.lieBracket ℝ (mayerProtField p) (mayerVaccField p)) (z t)) ≠ 0 := by
    rw [lieBracket_mayerDrift_protVacc, inner_mkMayerState_left, hlamC]
    simp only [mul_one, zero_mul, add_zero]
    exact mul_ne_zero (mul_ne_zero (hzS t ht).ne' (hzI t ht).ne') (singDecomp_denom_ne_zero hassump)
  have hkap_eq : 1 + (u t).1 * singDecompKappa p (z t) = 0 :=
    (mul_eq_zero.mp hfactor).resolve_right hbase_ne
  rcases hu1_bang with hu_min | hu_one
  · rw [hu_min] at hkap_eq
    have hkap : singDecompKappa p (z t) = -1 / p.uPMin := by
      rw [eq_div_iff p.uPMin_pos.ne']
      linarith
    exact kappa_eq_neg_inv_uPMin_impossible hassump (hzI t ht).le hkap
  · rw [hu_one, one_mul] at hkap_eq
    exact kappa_eq_neg_one_impossible hassump (hzI t ht).le (by linarith)

/-- **Bang-bang structure of `u_V` on constant-sign intervals (`\eqref{eq:uv_phi_v}`,
`main.tex:450-458, 658`).** Along any PMP extremal trajectory `(z, λ, u)` on `[0, T]` and any
subset `I ⊆ [0, T]`, `u_V(t) = u_{Vmax}` whenever `ϕ_V(t) < 0` on `I`, and `u_V(t) = 0` whenever
`ϕ_V(t) > 0` on `I`. -/
theorem vaccination_bang_bang_on_const_sign {p : SIRIParams} {T : ℝ} {I : Set ℝ}
    {z lam : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ × ℝ}
    (hext : IsPMPExtremal p T z lam u) (hI : I ⊆ Icc 0 T) :
    ((∀ t ∈ I, mayerSwitchingVacc p (z t) (lam t) < 0) → ∀ t ∈ I, (u t).2 = p.uVMax) ∧
    ((∀ t ∈ I, 0 < mayerSwitchingVacc p (z t) (lam t)) → ∀ t ∈ I, (u t).2 = 0) := by
  have hext' := isPMPExtremal_iff.mp hext
  exact ⟨fun hneg t ht ↦
      hamiltonian_min_uV_neg (hext'.1 t (hI ht)) (hext'.2.2.2.2.2 t (hI ht)) (hneg t ht),
    fun hpos t ht ↦
      hamiltonian_min_uV_pos (hext'.1 t (hI ht)) (hext'.2.2.2.2.2 t (hI ht)) (hpos t ht)⟩

/-! ### Section 5 Table 1 parameter witnesses -/

/-- Table 1 Case 1 parameter witness (`main.tex:664, 674`):
`u_{Pmin} = 0.2`, `u_{Vmax} = 0.9`, `(c_P, c_V, c_I, β, β̂, γ) = (7.1, 2, 7, 1, 2.5, 0.38)`. -/
noncomputable def case1Params : SIRIParams where
  beta := 1
  betaHat := 5 / 2
  gamma := 19 / 50
  uPMin := 1 / 5
  uVMax := 9 / 10
  cP := 71 / 10
  cV := 2
  cI := 7
  beta_pos := by norm_num
  betaHat_pos := by norm_num
  gamma_pos := by norm_num
  uPMin_pos := by norm_num
  uPMin_lt_one := by norm_num
  uVMax_pos := by norm_num
  uVMax_lt_one := by norm_num
  cP_pos := by norm_num
  cV_pos := by norm_num
  cI_pos := by norm_num

/-- Table 1 Case 2 parameter witness (`main.tex:664, 676`):
`u_{Pmin} = 0.2`, `u_{Vmax} = 0.9`, `(c_P, c_V, c_I, β, β̂, γ) = (0.3, 2, 5, 1, 2, 0.1)`. -/
noncomputable def case2Params : SIRIParams where
  beta := 1
  betaHat := 2
  gamma := 1 / 10
  uPMin := 1 / 5
  uVMax := 9 / 10
  cP := 3 / 10
  cV := 2
  cI := 5
  beta_pos := by norm_num
  betaHat_pos := by norm_num
  gamma_pos := by norm_num
  uPMin_pos := by norm_num
  uPMin_lt_one := by norm_num
  uVMax_pos := by norm_num
  uVMax_lt_one := by norm_num
  cP_pos := by norm_num
  cV_pos := by norm_num
  cI_pos := by norm_num

/-- Table 1 Case 3 parameter witness (`main.tex:664, 678`):
`u_{Pmin} = 0.2`, `u_{Vmax} = 0.9`, `(c_P, c_V, c_I, β, β̂, γ) = (0.3, 3, 5, 3, 2, 0.1)`. -/
noncomputable def case3Params : SIRIParams where
  beta := 3
  betaHat := 2
  gamma := 1 / 10
  uPMin := 1 / 5
  uVMax := 9 / 10
  cP := 3 / 10
  cV := 3
  cI := 5
  beta_pos := by norm_num
  betaHat_pos := by norm_num
  gamma_pos := by norm_num
  uPMin_pos := by norm_num
  uPMin_lt_one := by norm_num
  uVMax_pos := by norm_num
  uVMax_lt_one := by norm_num
  cP_pos := by norm_num
  cV_pos := by norm_num
  cI_pos := by norm_num

/-- Case 1 satisfies `CompromisedImmunity`, `VaccinationNonsingularityAssumptions`, and the
endemic equilibrium threshold `γ < β̂ u_{Pmin}` (`main.tex:664, 674`). -/
theorem case1Params_valid :
    CompromisedImmunity case1Params ∧
      VaccinationNonsingularityAssumptions case1Params ∧
      case1Params.gamma < case1Params.betaHat * case1Params.uPMin := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩ <;> dsimp [CompromisedImmunity, case1Params] <;> norm_num

/-- Case 2 satisfies `CompromisedImmunity`, `VaccinationNonsingularityAssumptions`, and the
endemic equilibrium threshold `γ < β̂ u_{Pmin}` (`main.tex:664, 676`). -/
theorem case2Params_valid :
    CompromisedImmunity case2Params ∧
      VaccinationNonsingularityAssumptions case2Params ∧
      case2Params.gamma < case2Params.betaHat * case2Params.uPMin := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩ <;> dsimp [CompromisedImmunity, case2Params] <;> norm_num

/-- Case 3 violates both `CompromisedImmunity` and `VaccinationNonsingularityAssumptions`
(`main.tex:664, 678`). -/
theorem case3Params_violates :
    ¬ CompromisedImmunity case3Params ∧
      ¬ VaccinationNonsingularityAssumptions case3Params := by
  refine ⟨?_, fun h ↦ ?_⟩
  · dsimp [CompromisedImmunity, case3Params]; norm_num
  · have h2 := h.cond_ii
    dsimp [case3Params] at h2
    norm_num at h2

end

end Papers.arxiv_2504_08191
