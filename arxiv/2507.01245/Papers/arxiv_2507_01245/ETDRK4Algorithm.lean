module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wisdom Kwame Attipoe, Andreas Kleefeld,
   Emmanuel Asante-Asamani, "A fourth-order exponential time differencing scheme with real and
   distinct poles rational approximation for solving non-linear reaction-diffusion systems",
   arXiv:2507.01245 (v1), https://arxiv.org/abs/2507.01245v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01245.ETDRK4Scheme
public import Papers.arxiv_2507_01245.SpatialDiscretization
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour

/-!
# ETDRK4RDP Time-Stepping Algorithm, Linear Solves, and Structural Properties (`arXiv:2507.01245`)

Formalization of the ETDRK4RDP stage recurrence (Section 3.3, Eqs. `\eqref{eqn2.42}`–
`\eqref{eqn2.44}`, lines 389–406), the parallel linear-system algorithm (Section 3.4, Steps 1–8),
well-posedness on 2D multi-species Dirichlet and Neumann finite-difference operators, classical RK4
reduction at $A = 0$, and equilibrium preservation for Attipoe, Kleefeld, and Asante-Asamani
(`ETDRK4RDP_Scheme_Paper.tex`, `arXiv:2507.01245v1`).

## Main declarations

- **Sections 3.3–3.4 scheme & Cox–Matthews equivalence**: `etdrk4rdpTermA`–`etdrk4rdpStep`,
  `etdrk4rdpTrajectory`, `etdrk4rdpStageA_eq_pf`–`etdrk4rdpStep_eq_pf`,
  `rdpSubstStageA`–`rdpSubstCoxMatthewsStep`,
  `etdrk4rdpStageA_eq_substituted`–`etdrk4rdpStep_eq_substituted_coxMatthews`.
- **Section 3.4 parallel linear-system formulation**: `IsETDRK4RDPLinearSolveStep`,
  `isETDRK4RDPLinearSolveStep_iff`, `etdrk4rdp_linear_solves_iff`,
  `existsUnique_etdrk4rdp_linear_solves`.
- **2D multi-species reaction-diffusion well-posedness**:
  `existsUnique_etdrk4rdp_linear_solves_dirichlet2D`,
  `existsUnique_etdrk4rdp_linear_solves_neumann2D`,
  `etdrk4rdpStep_eq_substituted_coxMatthews_dirichlet2D`.
- **Structural properties (RK4 limit & equilibrium preservation)**:
  `etdrk4rdpStep_zero_matrix`, `etdrk4rdpStep_zero_eq_rk4Step`,
  `etdrk4rdpStep_zero_eq_coxMatthewsStep`,
  `etdrk4rdpStageA_equilibrium`–`etdrk4rdpTrajectory_equilibrium`.
- **Non-degenerate joint-hypothesis witnesses**:
  `existsUnique_etdrk4rdp_linear_solves_dirichlet2D_witness`,
  `existsUnique_etdrk4rdp_linear_solves_neumann2D_witness`,
  `etdrk4rdpStep_eq_substituted_coxMatthews_dirichlet2D_witness`,
  `etdrk4rdpTrajectory_equilibrium_neumann2D_witness`.

## Source correspondence

- `ETDRK4RDP_Scheme_Paper.tex` (`arXiv:2507.01245v1`):
  - Section 3.3, Eqs. `\eqref{eqn2.42}`–`\eqref{eqn2.44}`, lines 389–406:
    `etdrk4rdpTermA`–`etdrk4rdpStep`, `rdpSubstStageA`–`rdpSubstCoxMatthewsStep`,
    `etdrk4rdpStep_eq_substituted_coxMatthews`.
  - Section 3.4, Steps 1–8 (lines 410–422): `IsETDRK4RDPLinearSolveStep`,
    `etdrk4rdp_linear_solves_iff`, `existsUnique_etdrk4rdp_linear_solves`.

## Formalization Notes

- Section 3.4, Steps 3 and 5 (lines 413 and 415) write `q_j` inside an `i`-indexed loop;
  `IsETDRK4RDPLinearSolveStep` uses `q_i` matching Eqs. `\eqref{eqn2.43}`–`\eqref{eqn2.44}`.
-/

@[expose] public section

namespace Papers.arxiv_2507_01245

open Polynomial
open scoped Matrix

/-! ### Sections 3.3 & 3.4: ETDRK4RDP Scheme, Operator Equivalence, and Linear Systems -/

section ETDRK4RDPScheme

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Partial-fraction sub-term $J_{ia} = (I + \frac{b_i}{2} k A)^{-1} (w_i U_n - q_i F(U_n, t_n))$
for stage $a_n$ (Eq. (2.42), Step 1). -/
noncomputable def etdrk4rdpTermA (p : RDPParams) (A : Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t : ℝ) (U : ι → ℝ) (i : Fin 4) : ι → ℝ :=
  (1 + (p.b i / 2 * k) • A)⁻¹ *ᵥ (p.weight i • U - p.qCoeff k i • F U t)
lemma etdrk4rdpTermA_def (p : RDPParams) (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ))
    (k t : ℝ) (U : ι → ℝ) (i : Fin 4) : etdrk4rdpTermA p A F k t U i =
      (1 + (p.b i / 2 * k) • A)⁻¹ *ᵥ (p.weight i • U - p.qCoeff k i • F U t) := rfl

/-- First internal stage $a_n = \sum_{i=0}^3 J_{ia}$ of ETDRK4RDP (Eq. (2.42), Step 2). -/
noncomputable def etdrk4rdpStageA (p : RDPParams) (A : Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t : ℝ) (U : ι → ℝ) : ι → ℝ :=
  ∑ i : Fin 4, etdrk4rdpTermA p A F k t U i
lemma etdrk4rdpStageA_def (p : RDPParams) (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ))
    (k t : ℝ) (U : ι → ℝ) :
    etdrk4rdpStageA p A F k t U = ∑ i : Fin 4, etdrk4rdpTermA p A F k t U i := rfl

/-- Partial-fraction sub-term
$J_{ib} = (I + \frac{b_i}{2} k A)^{-1} (w_i U_n - q_i F(a_n, t_n + k/2))$ (Eq. (2.43), Step 3). -/
noncomputable def etdrk4rdpTermB (p : RDPParams) (A : Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t : ℝ) (U : ι → ℝ) (i : Fin 4) : ι → ℝ :=
  (1 + (p.b i / 2 * k) • A)⁻¹ *ᵥ
    (p.weight i • U - p.qCoeff k i • F (etdrk4rdpStageA p A F k t U) (t + k / 2))
lemma etdrk4rdpTermB_def (p : RDPParams) (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ))
    (k t : ℝ) (U : ι → ℝ) (i : Fin 4) : etdrk4rdpTermB p A F k t U i =
      (1 + (p.b i / 2 * k) • A)⁻¹ *ᵥ
        (p.weight i • U - p.qCoeff k i • F (etdrk4rdpStageA p A F k t U) (t + k / 2)) := rfl

/-- Second internal stage $b_n = \sum_{i=0}^3 J_{ib}$ of ETDRK4RDP (Eq. (2.43), Step 4). -/
noncomputable def etdrk4rdpStageB (p : RDPParams) (A : Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t : ℝ) (U : ι → ℝ) : ι → ℝ :=
  ∑ i : Fin 4, etdrk4rdpTermB p A F k t U i
lemma etdrk4rdpStageB_def (p : RDPParams) (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ))
    (k t : ℝ) (U : ι → ℝ) :
    etdrk4rdpStageB p A F k t U = ∑ i : Fin 4, etdrk4rdpTermB p A F k t U i := rfl

/-- Partial-fraction sub-term
$J_{ic} = (I + \frac{b_i}{2} k A)^{-1} (w_i a_n - q_i [2 F(b_n, t_n + k/2) - F(U_n, t_n)])$
(Eq. (2.44), Step 5). -/
noncomputable def etdrk4rdpTermC (p : RDPParams) (A : Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t : ℝ) (U : ι → ℝ) (i : Fin 4) : ι → ℝ :=
  (1 + (p.b i / 2 * k) • A)⁻¹ *ᵥ
    (p.weight i • etdrk4rdpStageA p A F k t U -
      p.qCoeff k i • ((2 : ℝ) • F (etdrk4rdpStageB p A F k t U) (t + k / 2) - F U t))
lemma etdrk4rdpTermC_def (p : RDPParams) (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ))
    (k t : ℝ) (U : ι → ℝ) (i : Fin 4) : etdrk4rdpTermC p A F k t U i =
      (1 + (p.b i / 2 * k) • A)⁻¹ *ᵥ (p.weight i • etdrk4rdpStageA p A F k t U -
        p.qCoeff k i • ((2 : ℝ) • F (etdrk4rdpStageB p A F k t U) (t + k / 2) - F U t)) := rfl

/-- Third internal stage $c_n = \sum_{i=0}^3 J_{ic}$ of ETDRK4RDP (Eq. (2.44), Step 6). -/
noncomputable def etdrk4rdpStageC (p : RDPParams) (A : Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t : ℝ) (U : ι → ℝ) : ι → ℝ :=
  ∑ i : Fin 4, etdrk4rdpTermC p A F k t U i
lemma etdrk4rdpStageC_def (p : RDPParams) (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ))
    (k t : ℝ) (U : ι → ℝ) :
    etdrk4rdpStageC p A F k t U = ∑ i : Fin 4, etdrk4rdpTermC p A F k t U i := rfl

/-- Partial-fraction output sub-term $Y_i$ (Section 3.3, line 402; Section 3.4, Step 7). -/
noncomputable def etdrk4rdpTermY (p : RDPParams) (A : Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t : ℝ) (U : ι → ℝ) (i : Fin 4) : ι → ℝ :=
  (1 + (p.b i * k) • A)⁻¹ *ᵥ (p.weight i • U + p.rCoeff k i • F U t +
    (2 * p.gCoeff k i) • (F (etdrk4rdpStageA p A F k t U) (t + k / 2) +
      F (etdrk4rdpStageB p A F k t U) (t + k / 2)) +
    p.hCoeff k i • F (etdrk4rdpStageC p A F k t U) (t + k))
lemma etdrk4rdpTermY_def (p : RDPParams) (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ))
    (k t : ℝ) (U : ι → ℝ) (i : Fin 4) : etdrk4rdpTermY p A F k t U i =
      (1 + (p.b i * k) • A)⁻¹ *ᵥ (p.weight i • U + p.rCoeff k i • F U t +
        (2 * p.gCoeff k i) • (F (etdrk4rdpStageA p A F k t U) (t + k / 2) +
          F (etdrk4rdpStageB p A F k t U) (t + k / 2)) +
        p.hCoeff k i • F (etdrk4rdpStageC p A F k t U) (t + k)) := rfl

/-- Full single-step ETDRK4RDP update $U_{n+1} = \sum_{i=0}^3 Y_i$ (Section 3.3, line 397;
Section 3.4, Step 8). Singularity-free (requires no $A^{-1}$). -/
noncomputable def etdrk4rdpStep (p : RDPParams) (A : Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t : ℝ) (U : ι → ℝ) : ι → ℝ :=
  ∑ i : Fin 4, etdrk4rdpTermY p A F k t U i
lemma etdrk4rdpStep_def (p : RDPParams) (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ))
    (k t : ℝ) (U : ι → ℝ) :
    etdrk4rdpStep p A F k t U = ∑ i : Fin 4, etdrk4rdpTermY p A F k t U i := rfl

/-- Discrete ETDRK4RDP trajectory starting from `U0` at `t0` with uniform step `k`. -/
noncomputable def etdrk4rdpTrajectory (p : RDPParams) (A : Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t0 : ℝ) (U0 : ι → ℝ) : ℕ → ι → ℝ
  | 0 => U0
  | n + 1 => etdrk4rdpStep p A F k (t0 + n * k) (etdrk4rdpTrajectory p A F k t0 U0 n)
@[simp] lemma etdrk4rdpTrajectory_zero (p : RDPParams) (A : Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t0 : ℝ) (U0 : ι → ℝ) :
    etdrk4rdpTrajectory p A F k t0 U0 0 = U0 := rfl
lemma etdrk4rdpTrajectory_succ (p : RDPParams) (A : Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t0 : ℝ) (U0 : ι → ℝ) (n : ℕ) :
    etdrk4rdpTrajectory p A F k t0 U0 (n + 1) =
      etdrk4rdpStep p A F k (t0 + n * k) (etdrk4rdpTrajectory p A F k t0 U0 n) := rfl

omit [DecidableEq ι] in
private lemma sum_smul_inv_mulVec (w : Fin 4 → ℝ) (M : Fin 4 → Matrix ι ι ℝ) (v : ι → ℝ) :
    (∑ i : Fin 4, w i • M i) *ᵥ v = ∑ i : Fin 4, M i *ᵥ (w i • v) := by
  rw [Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.smul_mulVec, Matrix.mulVec_smul]

private lemma half_step_PF_eq (p : RDPParams) (k : ℝ) (A : Matrix ι ι ℝ) :
    p.evalNegMatrixPF ((k / 2) • A) =
      ∑ i : Fin 4, p.weight i • (1 + (p.b i / 2 * k) • A)⁻¹ := by
  have h := evalNegMatrixPF_half_eq p (k • A)
  rw [smul_smul, show (1 / 2 : ℝ) * k = k / 2 by ring] at h; rw [h]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]

private lemma pf_half_sum_mulVec (p : RDPParams) (A : Matrix ι ι ℝ) (k : ℝ) (u v : ι → ℝ) :
    p.evalNegMatrixPF ((k / 2) • A) *ᵥ u + rdpPtildePF p k A *ᵥ v =
      ∑ i : Fin 4, (1 + (p.b i / 2 * k) • A)⁻¹ *ᵥ (p.weight i • u - p.qCoeff k i • v) := by
  rw [half_step_PF_eq, rdpPtildePF_def, sum_smul_inv_mulVec, sum_smul_inv_mulVec,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.mulVec_sub, neg_smul, Matrix.mulVec_neg, sub_eq_add_neg]

/-- Operator-factorized form of `etdrk4rdpStageA`. -/
theorem etdrk4rdpStageA_eq_pf (p : RDPParams) (A : Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t : ℝ) (U : ι → ℝ) :
    etdrk4rdpStageA p A F k t U =
      p.evalNegMatrixPF ((k / 2) • A) *ᵥ U + rdpPtildePF p k A *ᵥ F U t :=
  (pf_half_sum_mulVec p A k U (F U t)).symm

/-- Operator-factorized form of `etdrk4rdpStageB`. -/
theorem etdrk4rdpStageB_eq_pf (p : RDPParams) (A : Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t : ℝ) (U : ι → ℝ) :
    etdrk4rdpStageB p A F k t U = p.evalNegMatrixPF ((k / 2) • A) *ᵥ U +
      rdpPtildePF p k A *ᵥ F (etdrk4rdpStageA p A F k t U) (t + k / 2) :=
  (pf_half_sum_mulVec p A k U (F (etdrk4rdpStageA p A F k t U) (t + k / 2))).symm

/-- Operator-factorized form of `etdrk4rdpStageC`. -/
theorem etdrk4rdpStageC_eq_pf (p : RDPParams) (A : Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t : ℝ) (U : ι → ℝ) :
    etdrk4rdpStageC p A F k t U =
      p.evalNegMatrixPF ((k / 2) • A) *ᵥ etdrk4rdpStageA p A F k t U +
        rdpPtildePF p k A *ᵥ ((2 : ℝ) • F (etdrk4rdpStageB p A F k t U) (t + k / 2) - F U t) :=
  (pf_half_sum_mulVec p A k (etdrk4rdpStageA p A F k t U)
    ((2 : ℝ) • F (etdrk4rdpStageB p A F k t U) (t + k / 2) - F U t)).symm

/-- Operator-factorized form of `etdrk4rdpStep`. -/
theorem etdrk4rdpStep_eq_pf (p : RDPParams) (A : Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t : ℝ) (U : ι → ℝ) :
    let a := etdrk4rdpStageA p A F k t U; let b := etdrk4rdpStageB p A F k t U
    let c := etdrk4rdpStageC p A F k t U
    etdrk4rdpStep p A F k t U = p.evalNegMatrixPF (k • A) *ᵥ U + rdpP1PF p k A *ᵥ F U t +
      ((2 : ℝ) • rdpP2PF p k A) *ᵥ (F a (t + k / 2) + F b (t + k / 2)) +
      rdpP3PF p k A *ᵥ F c (t + k) := by
  dsimp only
  rw [etdrk4rdpStep_def, RDPParams.evalNegMatrixPF_def, rdpP1PF_def, rdpP2PF_def, rdpP3PF_def,
    Matrix.smul_mulVec, sum_smul_inv_mulVec, sum_smul_inv_mulVec, sum_smul_inv_mulVec,
    sum_smul_inv_mulVec, Finset.smul_sum]
  simp_rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [etdrk4rdpTermY_def, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add]
    have h1 : (1 + p.b i • (k • A))⁻¹ = (1 + (p.b i * k) • A)⁻¹ := by rw [smul_smul]
    have h2 : (2 : ℝ) • ((1 + (p.b i * k) • A)⁻¹ *ᵥ
          (p.gCoeff k i • (F (etdrk4rdpStageA p A F k t U) (t + k / 2) +
            F (etdrk4rdpStageB p A F k t U) (t + k / 2)))) =
        (1 + (p.b i * k) • A)⁻¹ *ᵥ
          ((2 * p.gCoeff k i) • (F (etdrk4rdpStageA p A F k t U) (t + k / 2) +
            F (etdrk4rdpStageB p A F k t U) (t + k / 2))) := by rw [← Matrix.mulVec_smul, smul_smul]
    rw [h1, h2]

private lemma evalNegMatrix_half_mul_eq (p : RDPParams) (k : ℝ) (A : Matrix ι ι ℝ)
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hunit_half : ∀ i, IsUnit (1 + (p.b i / 2 * k) • A)) :
    p.evalNegMatrix ((k / 2) • A) = p.evalNegMatrixPF ((k / 2) • A) := by
  refine evalNegMatrix_eq_evalNegMatrixPF p hb0 hbinj fun i ↦ ?_
  rw [smul_smul, show p.b i * (k / 2) = p.b i / 2 * k by ring]; exact hunit_half i

/-- Direct RDP substitution of the first Cox–Matthews internal stage $a_n$, replacing
$\exp(-kA/2)$ by $R(-kA/2)$. -/
noncomputable def rdpSubstStageA (p : RDPParams) (A : Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t : ℝ) (U : ι → ℝ) : ι → ℝ :=
  p.evalNegMatrix ((k / 2) • A) *ᵥ U -
    (A⁻¹ * (p.evalNegMatrix ((k / 2) • A) - 1)) *ᵥ F U t

/-- Definitional unfolding of `rdpSubstStageA`. -/
lemma rdpSubstStageA_def (p : RDPParams) (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ))
    (k t : ℝ) (U : ι → ℝ) :
    rdpSubstStageA p A F k t U =
      p.evalNegMatrix ((k / 2) • A) *ᵥ U -
        (A⁻¹ * (p.evalNegMatrix ((k / 2) • A) - 1)) *ᵥ F U t := rfl

/-- Direct RDP substitution of the second Cox–Matthews internal stage $b_n$, referencing
`rdpSubstStageA`. -/
noncomputable def rdpSubstStageB (p : RDPParams) (A : Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t : ℝ) (U : ι → ℝ) : ι → ℝ :=
  p.evalNegMatrix ((k / 2) • A) *ᵥ U -
    (A⁻¹ * (p.evalNegMatrix ((k / 2) • A) - 1)) *ᵥ
      F (rdpSubstStageA p A F k t U) (t + k / 2)

/-- Definitional unfolding of `rdpSubstStageB`. -/
lemma rdpSubstStageB_def (p : RDPParams) (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ))
    (k t : ℝ) (U : ι → ℝ) :
    rdpSubstStageB p A F k t U =
      p.evalNegMatrix ((k / 2) • A) *ᵥ U -
        (A⁻¹ * (p.evalNegMatrix ((k / 2) • A) - 1)) *ᵥ
          F (rdpSubstStageA p A F k t U) (t + k / 2) := rfl

/-- Direct RDP substitution of the third Cox–Matthews internal stage $c_n$, referencing
`rdpSubstStageA` and `rdpSubstStageB`. -/
noncomputable def rdpSubstStageC (p : RDPParams) (A : Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t : ℝ) (U : ι → ℝ) : ι → ℝ :=
  p.evalNegMatrix ((k / 2) • A) *ᵥ rdpSubstStageA p A F k t U -
    (A⁻¹ * (p.evalNegMatrix ((k / 2) • A) - 1)) *ᵥ
      ((2 : ℝ) • F (rdpSubstStageB p A F k t U) (t + k / 2) - F U t)

/-- Definitional unfolding of `rdpSubstStageC`. -/
lemma rdpSubstStageC_def (p : RDPParams) (A : Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ → (ι → ℝ))
    (k t : ℝ) (U : ι → ℝ) :
    rdpSubstStageC p A F k t U =
      p.evalNegMatrix ((k / 2) • A) *ᵥ rdpSubstStageA p A F k t U -
        (A⁻¹ * (p.evalNegMatrix ((k / 2) • A) - 1)) *ᵥ
          ((2 : ℝ) • F (rdpSubstStageB p A F k t U) (t + k / 2) - F U t) := rfl

/-- Direct RDP substitution of the full Cox–Matthews single-step update $U_{n+1}$, replacing
$\exp(-kA/2)$ by $R(-kA/2)$ in the internal stages `rdpSubstStageA`–`rdpSubstStageC` and
$\exp(-kA)$ by $R(-kA)$ in the outer step. -/
noncomputable def rdpSubstCoxMatthewsStep (p : RDPParams) (A : Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t : ℝ) (U : ι → ℝ) : ι → ℝ :=
  let a := rdpSubstStageA p A F k t U
  let b := rdpSubstStageB p A F k t U
  let c := rdpSubstStageC p A F k t U
  p.evalNegMatrix (k • A) *ᵥ U +
    ((1 / k ^ 2) • ((-A) ^ 3)⁻¹ * ((-4 : ℝ) • 1 + k • A +
      p.evalNegMatrix (k • A) * ((4 : ℝ) • 1 + (3 * k) • A + k ^ 2 • A ^ 2))) *ᵥ F U t +
    ((2 / k ^ 2) • ((-A) ^ 3)⁻¹ *
      ((2 : ℝ) • 1 - k • A - p.evalNegMatrix (k • A) * ((2 : ℝ) • 1 + k • A))) *ᵥ
      (F a (t + k / 2) + F b (t + k / 2)) +
    ((1 / k ^ 2) • ((-A) ^ 3)⁻¹ * ((-4 : ℝ) • 1 + (3 * k) • A - k ^ 2 • A ^ 2 +
      p.evalNegMatrix (k • A) * ((4 : ℝ) • 1 + k • A))) *ᵥ F c (t + k)

/-- Definitional unfolding of `rdpSubstCoxMatthewsStep`. -/
lemma rdpSubstCoxMatthewsStep_def (p : RDPParams) (A : Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t : ℝ) (U : ι → ℝ) :
    rdpSubstCoxMatthewsStep p A F k t U =
      let a := rdpSubstStageA p A F k t U
      let b := rdpSubstStageB p A F k t U
      let c := rdpSubstStageC p A F k t U
      p.evalNegMatrix (k • A) *ᵥ U +
        ((1 / k ^ 2) • ((-A) ^ 3)⁻¹ * ((-4 : ℝ) • 1 + k • A +
          p.evalNegMatrix (k • A) * ((4 : ℝ) • 1 + (3 * k) • A + k ^ 2 • A ^ 2))) *ᵥ F U t +
        ((2 / k ^ 2) • ((-A) ^ 3)⁻¹ *
          ((2 : ℝ) • 1 - k • A - p.evalNegMatrix (k • A) * ((2 : ℝ) • 1 + k • A))) *ᵥ
          (F a (t + k / 2) + F b (t + k / 2)) +
        ((1 / k ^ 2) • ((-A) ^ 3)⁻¹ * ((-4 : ℝ) • 1 + (3 * k) • A - k ^ 2 • A ^ 2 +
          p.evalNegMatrix (k • A) * ((4 : ℝ) • 1 + k • A))) *ᵥ F c (t + k) := rfl

/-- Equivalence of `etdrk4rdpStageA` with the direct RDP substitution `rdpSubstStageA`. -/
theorem etdrk4rdpStageA_eq_substituted (p : RDPParams) {k : ℝ} {A : Matrix ι ι ℝ}
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b) (hA : IsUnit A)
    (hunit_half : ∀ i, IsUnit (1 + (p.b i / 2 * k) • A))
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (t : ℝ) (U : ι → ℝ) :
    etdrk4rdpStageA p A F k t U = rdpSubstStageA p A F k t U := by
  rw [rdpSubstStageA_def, etdrk4rdpStageA_eq_pf,
    ← evalNegMatrix_half_mul_eq p k A hb0 hbinj hunit_half,
    ← rdpPtilde_eq_pf p hb0 hbinj hA hunit_half, neg_mul, Matrix.neg_mulVec, ← sub_eq_add_neg]

/-- Equivalence of `etdrk4rdpStageB` with the direct RDP substitution `rdpSubstStageB`. -/
theorem etdrk4rdpStageB_eq_substituted (p : RDPParams) {k : ℝ} {A : Matrix ι ι ℝ}
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b) (hA : IsUnit A)
    (hunit_half : ∀ i, IsUnit (1 + (p.b i / 2 * k) • A))
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (t : ℝ) (U : ι → ℝ) :
    etdrk4rdpStageB p A F k t U = rdpSubstStageB p A F k t U := by
  rw [rdpSubstStageB_def, etdrk4rdpStageB_eq_pf,
    etdrk4rdpStageA_eq_substituted p hb0 hbinj hA hunit_half F t U,
    ← evalNegMatrix_half_mul_eq p k A hb0 hbinj hunit_half,
    ← rdpPtilde_eq_pf p hb0 hbinj hA hunit_half, neg_mul, Matrix.neg_mulVec, ← sub_eq_add_neg]

/-- Equivalence of `etdrk4rdpStageC` with the direct RDP substitution `rdpSubstStageC`. -/
theorem etdrk4rdpStageC_eq_substituted (p : RDPParams) {k : ℝ} {A : Matrix ι ι ℝ}
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b) (hA : IsUnit A)
    (hunit_half : ∀ i, IsUnit (1 + (p.b i / 2 * k) • A))
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (t : ℝ) (U : ι → ℝ) :
    etdrk4rdpStageC p A F k t U = rdpSubstStageC p A F k t U := by
  rw [rdpSubstStageC_def, etdrk4rdpStageC_eq_pf,
    etdrk4rdpStageA_eq_substituted p hb0 hbinj hA hunit_half F t U,
    etdrk4rdpStageB_eq_substituted p hb0 hbinj hA hunit_half F t U,
    ← evalNegMatrix_half_mul_eq p k A hb0 hbinj hunit_half,
    ← rdpPtilde_eq_pf p hb0 hbinj hA hunit_half, neg_mul, Matrix.neg_mulVec, ← sub_eq_add_neg]

/-- **Main Cox–Matthews Equivalence**: under fourth-order exponential accuracy, nonzero distinct
poles, invertible `A`, nonzero `k`, and invertible half- and full-step resolvents,
`etdrk4rdpStep` equals the fully RDP-substituted Cox–Matthews step `rdpSubstCoxMatthewsStep`
under $\exp(-kA/2) \mapsto R(-kA/2)$ and $\exp(-kA) \mapsto R(-kA)$ across all stages
$a_n, b_n, c_n$ and $U_{n+1}$. -/
theorem etdrk4rdpStep_eq_substituted_coxMatthews (p : RDPParams) {k : ℝ} {A : Matrix ι ι ℝ}
    (hord : Polynomial.IsExpRationalOrder p.numPoly p.denomPoly 4)
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hA : IsUnit A) (hk : k ≠ 0)
    (hunit_half : ∀ i, IsUnit (1 + (p.b i / 2 * k) • A))
    (hunit_full : ∀ i, IsUnit (1 + (p.b i * k) • A))
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (t : ℝ) (U : ι → ℝ) :
    etdrk4rdpStep p A F k t U = rdpSubstCoxMatthewsStep p A F k t U := by
  have hunit_full' : ∀ i, IsUnit (1 + p.b i • (k • A)) := fun i ↦ by
    rw [smul_smul]; exact hunit_full i
  have hR := evalNegMatrix_eq_evalNegMatrixPF p hb0 hbinj hunit_full'
  rw [rdpSubstCoxMatthewsStep_def]
  dsimp only
  rw [etdrk4rdpStep_eq_pf, ← hR,
    ← rdpP1_eq_pf_of_order_four p hord hb0 hbinj hA hk hunit_full,
    ← rdpP2_eq_pf_of_order_four p hord hb0 hbinj hA hk hunit_full,
    ← rdpP3_eq_pf_of_order_four p hord hb0 hbinj hA hk hunit_full,
    etdrk4rdpStageA_eq_substituted p hb0 hbinj hA hunit_half F t U,
    etdrk4rdpStageB_eq_substituted p hb0 hbinj hA hunit_half F t U,
    etdrk4rdpStageC_eq_substituted p hb0 hbinj hA hunit_half F t U]
  rw [show (2 : ℝ) • ((1 / k ^ 2) • ((-A) ^ 3)⁻¹ *
        ((2 : ℝ) • 1 - k • A - p.evalNegMatrix (k • A) * ((2 : ℝ) • 1 + k • A))) =
      (2 / k ^ 2) • ((-A) ^ 3)⁻¹ *
        ((2 : ℝ) • 1 - k • A - p.evalNegMatrix (k • A) * ((2 : ℝ) • 1 + k • A)) by
    rw [← smul_mul_assoc, smul_smul, mul_one_div]]

/-- Section 3.4 linear-system characterization of one ETDRK4RDP step (Steps 1–8, lines 410–422,
with index `q_i` fixed in Steps 3 and 5). -/
def IsETDRK4RDPLinearSolveStep (p : RDPParams) (A : Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t : ℝ) (U : ι → ℝ)
    (Ja Jb Jc Y : Fin 4 → ι → ℝ) (a b c U_next : ι → ℝ) : Prop :=
  (∀ i : Fin 4, (1 + (p.b i / 2 * k) • A) *ᵥ Ja i = p.weight i • U - p.qCoeff k i • F U t) ∧
    a = ∑ i : Fin 4, Ja i ∧
    (∀ i : Fin 4, (1 + (p.b i / 2 * k) • A) *ᵥ Jb i =
      p.weight i • U - p.qCoeff k i • F a (t + k / 2)) ∧ b = ∑ i : Fin 4, Jb i ∧
    (∀ i : Fin 4, (1 + (p.b i / 2 * k) • A) *ᵥ Jc i =
      p.weight i • a - p.qCoeff k i • ((2 : ℝ) • F b (t + k / 2) - F U t)) ∧
    c = ∑ i : Fin 4, Jc i ∧
    (∀ i : Fin 4, (1 + (p.b i * k) • A) *ᵥ Y i = p.weight i • U + p.rCoeff k i • F U t +
      (2 * p.gCoeff k i) • (F a (t + k / 2) + F b (t + k / 2)) + p.hCoeff k i • F c (t + k)) ∧
    U_next = ∑ i : Fin 4, Y i

lemma isETDRK4RDPLinearSolveStep_def (p : RDPParams) (A : Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t : ℝ) (U : ι → ℝ)
    (Ja Jb Jc Y : Fin 4 → ι → ℝ) (a b c U_next : ι → ℝ) :
    IsETDRK4RDPLinearSolveStep p A F k t U Ja Jb Jc Y a b c U_next =
      ((∀ i : Fin 4, (1 + (p.b i / 2 * k) • A) *ᵥ Ja i =
        p.weight i • U - p.qCoeff k i • F U t) ∧ a = ∑ i : Fin 4, Ja i ∧
      (∀ i : Fin 4, (1 + (p.b i / 2 * k) • A) *ᵥ Jb i =
        p.weight i • U - p.qCoeff k i • F a (t + k / 2)) ∧ b = ∑ i : Fin 4, Jb i ∧
      (∀ i : Fin 4, (1 + (p.b i / 2 * k) • A) *ᵥ Jc i =
        p.weight i • a - p.qCoeff k i • ((2 : ℝ) • F b (t + k / 2) - F U t)) ∧
      c = ∑ i : Fin 4, Jc i ∧
      (∀ i : Fin 4, (1 + (p.b i * k) • A) *ᵥ Y i = p.weight i • U + p.rCoeff k i • F U t +
        (2 * p.gCoeff k i) • (F a (t + k / 2) + F b (t + k / 2)) + p.hCoeff k i • F c (t + k)) ∧
      U_next = ∑ i : Fin 4, Y i) := rfl

/-- Characterization of `IsETDRK4RDPLinearSolveStep`. -/
@[simp, grind =]
theorem isETDRK4RDPLinearSolveStep_iff {p : RDPParams} {A : Matrix ι ι ℝ}
    {F : (ι → ℝ) → ℝ → (ι → ℝ)} {k t : ℝ} {U : ι → ℝ}
    {Ja Jb Jc Y : Fin 4 → ι → ℝ} {a b c U_next : ι → ℝ} :
    IsETDRK4RDPLinearSolveStep p A F k t U Ja Jb Jc Y a b c U_next ↔
      (∀ i : Fin 4, (1 + (p.b i / 2 * k) • A) *ᵥ Ja i =
        p.weight i • U - p.qCoeff k i • F U t) ∧ a = ∑ i : Fin 4, Ja i ∧
      (∀ i : Fin 4, (1 + (p.b i / 2 * k) • A) *ᵥ Jb i =
        p.weight i • U - p.qCoeff k i • F a (t + k / 2)) ∧ b = ∑ i : Fin 4, Jb i ∧
      (∀ i : Fin 4, (1 + (p.b i / 2 * k) • A) *ᵥ Jc i =
        p.weight i • a - p.qCoeff k i • ((2 : ℝ) • F b (t + k / 2) - F U t)) ∧
      c = ∑ i : Fin 4, Jc i ∧
      (∀ i : Fin 4, (1 + (p.b i * k) • A) *ᵥ Y i = p.weight i • U + p.rCoeff k i • F U t +
        (2 * p.gCoeff k i) • (F a (t + k / 2) + F b (t + k / 2)) + p.hCoeff k i • F c (t + k)) ∧
      U_next = ∑ i : Fin 4, Y i := Iff.rfl

private lemma mulVec_eq_iff_eq_inv_mulVec {M : Matrix ι ι ℝ} (hM : IsUnit M) (x rhs : ι → ℝ) :
    M *ᵥ x = rhs ↔ x = M⁻¹ *ᵥ rhs := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  constructor
  · intro h
    calc x = 1 *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (M⁻¹ * M) *ᵥ x := by rw [Matrix.nonsing_inv_mul M hdet]
      _ = M⁻¹ *ᵥ (M *ᵥ x) := (Matrix.mulVec_mulVec x M⁻¹ M).symm
      _ = M⁻¹ *ᵥ rhs := by rw [h]
  · intro h
    calc M *ᵥ x = M *ᵥ (M⁻¹ *ᵥ rhs) := by rw [h]
      _ = (M * M⁻¹) *ᵥ rhs := Matrix.mulVec_mulVec rhs M M⁻¹
      _ = 1 *ᵥ rhs := by rw [Matrix.mul_nonsing_inv M hdet]
      _ = rhs := Matrix.one_mulVec rhs

/-- Exact equivalence between the Section 3.4 linear-system formulation and the explicit
partial-fraction stages and step whenever the half- and full-step resolvents are invertible. -/
theorem etdrk4rdp_linear_solves_iff (p : RDPParams) {k : ℝ} {A : Matrix ι ι ℝ}
    (hunit_half : ∀ i, IsUnit (1 + (p.b i / 2 * k) • A))
    (hunit_full : ∀ i, IsUnit (1 + (p.b i * k) • A))
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (t : ℝ) (U : ι → ℝ)
    (Ja Jb Jc Y : Fin 4 → ι → ℝ) (a b c U_next : ι → ℝ) :
    IsETDRK4RDPLinearSolveStep p A F k t U Ja Jb Jc Y a b c U_next ↔
      Ja = etdrk4rdpTermA p A F k t U ∧ a = etdrk4rdpStageA p A F k t U ∧
        Jb = etdrk4rdpTermB p A F k t U ∧ b = etdrk4rdpStageB p A F k t U ∧
        Jc = etdrk4rdpTermC p A F k t U ∧ c = etdrk4rdpStageC p A F k t U ∧
        Y = etdrk4rdpTermY p A F k t U ∧ U_next = etdrk4rdpStep p A F k t U := by
  rw [isETDRK4RDPLinearSolveStep_iff]
  constructor
  · rintro ⟨hJa, ha, hJb, hb, hJc, hc, hY, hU⟩
    have hJa_eq : Ja = etdrk4rdpTermA p A F k t U := by
      ext i j; exact congrFun ((mulVec_eq_iff_eq_inv_mulVec (hunit_half i) _ _).mp (hJa i)) j
    have ha_eq : a = etdrk4rdpStageA p A F k t U := by rw [ha, hJa_eq, etdrk4rdpStageA_def]
    have hJb_eq : Jb = etdrk4rdpTermB p A F k t U := by
      ext i j; have hi := (mulVec_eq_iff_eq_inv_mulVec (hunit_half i) _ _).mp (hJb i)
      rw [ha_eq] at hi; exact congrFun hi j
    have hb_eq : b = etdrk4rdpStageB p A F k t U := by rw [hb, hJb_eq, etdrk4rdpStageB_def]
    have hJc_eq : Jc = etdrk4rdpTermC p A F k t U := by
      ext i j; have hi := (mulVec_eq_iff_eq_inv_mulVec (hunit_half i) _ _).mp (hJc i)
      rw [ha_eq, hb_eq] at hi; exact congrFun hi j
    have hc_eq : c = etdrk4rdpStageC p A F k t U := by rw [hc, hJc_eq, etdrk4rdpStageC_def]
    have hY_eq : Y = etdrk4rdpTermY p A F k t U := by
      ext i j; have hi := (mulVec_eq_iff_eq_inv_mulVec (hunit_full i) _ _).mp (hY i)
      rw [ha_eq, hb_eq, hc_eq] at hi; exact congrFun hi j
    exact ⟨hJa_eq, ha_eq, hJb_eq, hb_eq, hJc_eq, hc_eq, hY_eq,
      by rw [hU, hY_eq, etdrk4rdpStep_def]⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨fun i ↦ ?_, rfl, fun i ↦ ?_, rfl, fun i ↦ ?_, rfl, fun i ↦ ?_, rfl⟩
    · exact (mulVec_eq_iff_eq_inv_mulVec (hunit_half i) _ _).mpr (etdrk4rdpTermA_def _ _ _ _ _ _ _)
    · exact (mulVec_eq_iff_eq_inv_mulVec (hunit_half i) _ _).mpr (etdrk4rdpTermB_def _ _ _ _ _ _ _)
    · exact (mulVec_eq_iff_eq_inv_mulVec (hunit_half i) _ _).mpr (etdrk4rdpTermC_def _ _ _ _ _ _ _)
    · exact (mulVec_eq_iff_eq_inv_mulVec (hunit_full i) _ _).mpr (etdrk4rdpTermY_def _ _ _ _ _ _ _)

/-- Existence and uniqueness of the Section 3.4 parallel linear-system solution `(Ja, Jb, Jc, Y)`
and stages `(a, b, c, U_next)` whenever the half- and full-step resolvents are invertible. -/
theorem existsUnique_etdrk4rdp_linear_solves (p : RDPParams) {k : ℝ} {A : Matrix ι ι ℝ}
    (hunit_half : ∀ i, IsUnit (1 + (p.b i / 2 * k) • A))
    (hunit_full : ∀ i, IsUnit (1 + (p.b i * k) • A))
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (t : ℝ) (U : ι → ℝ) :
    ∃! sol : (Fin 4 → ι → ℝ) × (Fin 4 → ι → ℝ) × (Fin 4 → ι → ℝ) × (Fin 4 → ι → ℝ) ×
        (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ),
      IsETDRK4RDPLinearSolveStep p A F k t U sol.1 sol.2.1 sol.2.2.1 sol.2.2.2.1
        sol.2.2.2.2.1 sol.2.2.2.2.2.1 sol.2.2.2.2.2.2.1 sol.2.2.2.2.2.2.2 := by
  refine ⟨⟨etdrk4rdpTermA p A F k t U, etdrk4rdpTermB p A F k t U,
      etdrk4rdpTermC p A F k t U, etdrk4rdpTermY p A F k t U,
      etdrk4rdpStageA p A F k t U, etdrk4rdpStageB p A F k t U,
      etdrk4rdpStageC p A F k t U, etdrk4rdpStep p A F k t U⟩, ?_, ?_⟩
  · exact (etdrk4rdp_linear_solves_iff p hunit_half hunit_full F t U _ _ _ _ _ _ _ _).mpr
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨Ja, Jb, Jc, Y, a, b, c, U_next⟩ h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      (etdrk4rdp_linear_solves_iff p hunit_half hunit_full F t U Ja Jb Jc Y a b c U_next).mp h
    rfl

end ETDRK4RDPScheme

/-! ### End-to-End 2D Multi-Species Reaction-Diffusion Well-Posedness -/

section SpatialCoupling

/-- Unconditional existence and uniqueness of the 16 parallel linear solves per ETDRK4RDP step
for the 2D fourth-order multi-species Dirichlet diffusion matrix `D ⊗ (B_D ⊗ I + I ⊗ B_D)`
whenever `m ≥ 3`, `h ≠ 0`, `d_s > 0`, `k ≥ 0`, and `b_i > 0`. -/
theorem existsUnique_etdrk4rdp_linear_solves_dirichlet2D (p : RDPParams)
    (hb : ∀ i, 0 < p.b i) {s m : ℕ} (hm : 3 ≤ m) {h : ℝ} (hh : h ≠ 0)
    {d : Fin s → ℝ} (hd : ∀ i, 0 < d i) {k : ℝ} (hk : 0 ≤ k)
    (F : (Fin s × (Fin m × Fin m) → ℝ) → ℝ → (Fin s × (Fin m × Fin m) → ℝ))
    (t : ℝ) (U : Fin s × (Fin m × Fin m) → ℝ) :
    let A := speciesDiffusionMatrix d (laplacian2D (dirichletDiffMatrix1D m h))
    ∃! sol : (Fin 4 → Fin s × (Fin m × Fin m) → ℝ) ×
        (Fin 4 → Fin s × (Fin m × Fin m) → ℝ) ×
        (Fin 4 → Fin s × (Fin m × Fin m) → ℝ) ×
        (Fin 4 → Fin s × (Fin m × Fin m) → ℝ) ×
        (Fin s × (Fin m × Fin m) → ℝ) ×
        (Fin s × (Fin m × Fin m) → ℝ) ×
        (Fin s × (Fin m × Fin m) → ℝ) ×
        (Fin s × (Fin m × Fin m) → ℝ),
      IsETDRK4RDPLinearSolveStep p A F k t U sol.1 sol.2.1 sol.2.2.1 sol.2.2.2.1
        sol.2.2.2.2.1 sol.2.2.2.2.2.1 sol.2.2.2.2.2.2.1 sol.2.2.2.2.2.2.2 :=
  existsUnique_etdrk4rdp_linear_solves p
    (fun i ↦ isUnit_one_add_smul_speciesDiffusionMatrix_dirichlet2D hm hh hd
      (mul_nonneg (div_nonneg (hb i).le two_pos.le) hk))
    (fun i ↦ isUnit_one_add_smul_speciesDiffusionMatrix_dirichlet2D hm hh hd
      (mul_nonneg (hb i).le hk))
    F t U

/-- Unconditional existence and uniqueness of the 16 parallel linear solves per ETDRK4RDP step
for the 2D fourth-order multi-species homogeneous Neumann diffusion matrix
`D ⊗ (B_N ⊗ I + I ⊗ B_N)` whenever `m ≥ 3`, `h ≠ 0`, `d_s > 0`, `k ≥ 0`, and `b_i > 0`. -/
theorem existsUnique_etdrk4rdp_linear_solves_neumann2D (p : RDPParams)
    (hb : ∀ i, 0 < p.b i) {s m : ℕ} (hm : 3 ≤ m) {h : ℝ} (hh : h ≠ 0)
    {d : Fin s → ℝ} (hd : ∀ i, 0 < d i) {k : ℝ} (hk : 0 ≤ k)
    (F : (Fin s × (Fin (m + 2) × Fin (m + 2)) → ℝ) → ℝ →
      (Fin s × (Fin (m + 2) × Fin (m + 2)) → ℝ))
    (t : ℝ) (U : Fin s × (Fin (m + 2) × Fin (m + 2)) → ℝ) :
    let A := speciesDiffusionMatrix d (laplacian2D (neumannDiffMatrix1D m h))
    ∃! sol : (Fin 4 → Fin s × (Fin (m + 2) × Fin (m + 2)) → ℝ) ×
        (Fin 4 → Fin s × (Fin (m + 2) × Fin (m + 2)) → ℝ) ×
        (Fin 4 → Fin s × (Fin (m + 2) × Fin (m + 2)) → ℝ) ×
        (Fin 4 → Fin s × (Fin (m + 2) × Fin (m + 2)) → ℝ) ×
        (Fin s × (Fin (m + 2) × Fin (m + 2)) → ℝ) ×
        (Fin s × (Fin (m + 2) × Fin (m + 2)) → ℝ) ×
        (Fin s × (Fin (m + 2) × Fin (m + 2)) → ℝ) ×
        (Fin s × (Fin (m + 2) × Fin (m + 2)) → ℝ),
      IsETDRK4RDPLinearSolveStep p A F k t U sol.1 sol.2.1 sol.2.2.1 sol.2.2.2.1
        sol.2.2.2.2.1 sol.2.2.2.2.2.1 sol.2.2.2.2.2.2.1 sol.2.2.2.2.2.2.2 :=
  existsUnique_etdrk4rdp_linear_solves p
    (fun i ↦ isUnit_one_add_smul_speciesDiffusionMatrix_neumann2D hm hh hd
      (mul_nonneg (div_nonneg (hb i).le two_pos.le) hk))
    (fun i ↦ isUnit_one_add_smul_speciesDiffusionMatrix_neumann2D hm hh hd
      (mul_nonneg (hb i).le hk))
    F t U

/-- End-to-end equivalence of `etdrk4rdpStep` with the fully RDP-substituted Cox–Matthews scheme
`rdpSubstCoxMatthewsStep` on the invertible 2D fourth-order multi-species Dirichlet diffusion
matrix `D ⊗ (B_D ⊗ I + I ⊗ B_D)`. -/
theorem etdrk4rdpStep_eq_substituted_coxMatthews_dirichlet2D (p : RDPParams)
    (hord : Polynomial.IsExpRationalOrder p.numPoly p.denomPoly 4)
    (hb : ∀ i, 0 < p.b i) (hbinj : Function.Injective p.b)
    {s m : ℕ} (hm : 3 ≤ m) {h : ℝ} (hh : h ≠ 0)
    {d : Fin s → ℝ} (hd : ∀ i, 0 < d i) {k : ℝ} (hk : 0 < k)
    (F : (Fin s × (Fin m × Fin m) → ℝ) → ℝ → (Fin s × (Fin m × Fin m) → ℝ))
    (t : ℝ) (U : Fin s × (Fin m × Fin m) → ℝ) :
    let A := speciesDiffusionMatrix d (laplacian2D (dirichletDiffMatrix1D m h))
    etdrk4rdpStep p A F k t U = rdpSubstCoxMatthewsStep p A F k t U := by
  have hA : IsUnit (speciesDiffusionMatrix d (laplacian2D (dirichletDiffMatrix1D m h))) :=
    isUnit_speciesDiffusionMatrix (fun i ↦ (hd i).ne') (isUnit_laplacian2D_dirichlet hm hh)
  exact etdrk4rdpStep_eq_substituted_coxMatthews p hord (fun i ↦ (hb i).ne') hbinj hA hk.ne'
    (fun i ↦ isUnit_one_add_smul_speciesDiffusionMatrix_dirichlet2D hm hh hd
      (mul_nonneg (div_nonneg (hb i).le two_pos.le) hk.le))
    (fun i ↦ isUnit_one_add_smul_speciesDiffusionMatrix_dirichlet2D hm hh hd
      (mul_nonneg (hb i).le hk.le))
    F t U

end SpatialCoupling

/-! ### Structural Properties: Classical RK4 Limit at $A = 0$ and Steady-State Preservation -/

section StructuralProperties

/-- **Classical RK4 Limit at `A = 0`**: for any order-4 RDP parameter set with distinct nonzero
poles, `etdrk4rdpStep p 0 F k t U` reduces identically to classical 4-stage RK4. -/
theorem etdrk4rdpStep_zero_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : RDPParams) (hord : Polynomial.IsExpRationalOrder p.numPoly p.denomPoly 4)
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t : ℝ) (U : ι → ℝ) :
    let k1 := F U t; let k2 := F (U + (k / 2) • k1) (t + k / 2)
    let k3 := F (U + (k / 2) • k2) (t + k / 2); let k4 := F (U + k • k3) (t + k)
    etdrk4rdpStep p 0 F k t U = U + (k / 6) • (k1 + (2 : ℝ) • k2 + (2 : ℝ) • k3 + k4) := by
  dsimp only; obtain ⟨ha1, _, _, _⟩ := (isExpRationalOrder_four_iff p).mp hord
  have hw := sum_weight_eq_one p hb0 hbinj; have hq := sum_neg_qCoeff_eq p k ha1 hb0 hbinj
  have hr := sum_rCoeff_eq p k hord hb0 hbinj; have hg := sum_gCoeff_eq p k hord hb0 hbinj
  have hh := sum_hCoeff_eq p k hord hb0 hbinj
  have hPF_eval : ∀ (M : Matrix ι ι ℝ), M = 0 →
      p.evalNegMatrixPF M = (1 : Matrix ι ι ℝ) := fun M hM ↦ by
    rw [hM, RDPParams.evalNegMatrixPF_def]
    simp only [smul_zero, add_zero, inv_one, ← Finset.sum_smul, hw, one_smul]
  have hPtilde0 : rdpPtildePF p k (0 : Matrix ι ι ℝ) = (k / 2) • (1 : Matrix ι ι ℝ) := by
    rw [rdpPtildePF_def]; simp only [smul_zero, add_zero, inv_one, ← Finset.sum_smul, hq]
  have hP10 : rdpP1PF p k (0 : Matrix ι ι ℝ) = (k / 6) • (1 : Matrix ι ι ℝ) := by
    rw [rdpP1PF_def]; simp only [smul_zero, add_zero, inv_one, ← Finset.sum_smul, hr]
  have hP20 : rdpP2PF p k (0 : Matrix ι ι ℝ) = (k / 6) • (1 : Matrix ι ι ℝ) := by
    rw [rdpP2PF_def]; simp only [smul_zero, add_zero, inv_one, ← Finset.sum_smul, hg]
  have hP30 : rdpP3PF p k (0 : Matrix ι ι ℝ) = (k / 6) • (1 : Matrix ι ι ℝ) := by
    rw [rdpP3PF_def]; simp only [smul_zero, add_zero, inv_one, ← Finset.sum_smul, hh]
  have ha0 : etdrk4rdpStageA p (0 : Matrix ι ι ℝ) F k t U = U + (k / 2) • F U t := by
    rw [etdrk4rdpStageA_eq_pf, hPF_eval _ (smul_zero _), hPtilde0, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hb0_stage : etdrk4rdpStageB p (0 : Matrix ι ι ℝ) F k t U =
      U + (k / 2) • F (U + (k / 2) • F U t) (t + k / 2) := by
    rw [etdrk4rdpStageB_eq_pf, hPF_eval _ (smul_zero _), hPtilde0, ha0, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hc0 : etdrk4rdpStageC p (0 : Matrix ι ι ℝ) F k t U =
      U + k • F (U + (k / 2) • F (U + (k / 2) • F U t) (t + k / 2)) (t + k / 2) := by
    rw [etdrk4rdpStageC_eq_pf, hPF_eval _ (smul_zero _), hPtilde0, ha0, hb0_stage,
      Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; module
  rw [etdrk4rdpStep_eq_pf, hPF_eval _ (smul_zero _), hP10, hP20, hP30, ha0, hb0_stage, hc0,
    Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]; module

/-- **Canonical RK4 Bridge at `A = 0`**: for any order-4 RDP parameter set with distinct nonzero
poles, `etdrk4rdpStep p 0 F k t U` coincides identically with `NumericalAnalysis.rk4Step`. -/
theorem etdrk4rdpStep_zero_eq_rk4Step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : RDPParams) (hord : Polynomial.IsExpRationalOrder p.numPoly p.denomPoly 4)
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t : ℝ) (U : ι → ℝ) :
    etdrk4rdpStep p 0 F k t U = rk4Step (fun s u ↦ F u s) k t U := by
  rw [etdrk4rdpStep_zero_matrix p hord hb0 hbinj F k t U,
    rk4Step_eq_add_div_six_smul, rk4Stage4_apply, rk4Stage3_apply, rk4Stage2_apply,
    rk4Stage1_apply]

/-- **Cox–Matthews Bridge at `A = 0`**: for any order-4 RDP parameter set with distinct nonzero
poles, `etdrk4rdpStep p 0 F k t U` coincides identically with `coxMatthewsStep 0 F k t U`. -/
theorem etdrk4rdpStep_zero_eq_coxMatthewsStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : RDPParams) (hord : Polynomial.IsExpRationalOrder p.numPoly p.denomPoly 4)
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (k t : ℝ) (U : ι → ℝ) :
    etdrk4rdpStep p 0 F k t U = coxMatthewsStep 0 F k t U := by
  rw [etdrk4rdpStep_zero_eq_rk4Step p hord hb0 hbinj F k t U, coxMatthewsStep_eq_etdrk4Update,
    neg_zero, NumericalAnalysis.etdrk4Update_zero_linear]

section SteadyState

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma comm_inv_of_comm {M X : Matrix ι ι ℝ} (hX : IsUnit X) (hcomm : M * X = X * M) :
    M * X⁻¹ = X⁻¹ * M := by
  have hdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  calc M * X⁻¹ = X⁻¹ * (X * M) * X⁻¹ := by rw [Matrix.nonsing_inv_mul_cancel_left _ _ hdet]
    _ = X⁻¹ * (M * X) * X⁻¹ := by rw [hcomm]
    _ = X⁻¹ * M := by rw [mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hdet]

private lemma comm_rdpPsum (p : RDPParams) (k : ℝ) (A : Matrix ι ι ℝ)
    (hunit_full : ∀ i, IsUnit (1 + (p.b i * k) • A)) :
    (rdpP1PF p k A + (4 : ℝ) • rdpP2PF p k A + rdpP3PF p k A) * A =
      A * (rdpP1PF p k A + (4 : ℝ) • rdpP2PF p k A + rdpP3PF p k A) := by
  have hcomm_inv : ∀ i : Fin 4, A * (1 + (p.b i * k) • A)⁻¹ = (1 + (p.b i * k) • A)⁻¹ * A :=
    fun i ↦ comm_inv_of_comm (hunit_full i) <| by
      rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
  have hcomm_sum : ∀ c : Fin 4 → ℝ, A * (∑ i : Fin 4, c i • (1 + (p.b i * k) • A)⁻¹) =
      (∑ i : Fin 4, c i • (1 + (p.b i * k) • A)⁻¹) * A := fun c ↦ by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul_comm, smul_mul_assoc, hcomm_inv i]
  rw [add_mul, add_mul, smul_mul_assoc, mul_add, mul_add, mul_smul_comm,
    rdpP1PF_def, rdpP2PF_def, rdpP3PF_def, hcomm_sum, hcomm_sum, hcomm_sum]

private lemma comm_rdpPtildePF (p : RDPParams) (k : ℝ) (A : Matrix ι ι ℝ)
    (hunit_half : ∀ i, IsUnit (1 + (p.b i / 2 * k) • A)) :
    rdpPtildePF p k A * A = A * rdpPtildePF p k A := by
  rw [rdpPtildePF_def, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomm1 : A * (1 + (p.b i / 2 * k) • A) = (1 + (p.b i / 2 * k) • A) * A := by
    rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
  rw [smul_mul_assoc, mul_smul_comm, (comm_inv_of_comm (hunit_half i) hcomm1).symm]

/-- **Equilibrium Preservation (Stage $a_n$)**: for $F(U_*, t) = A U_*$,
`etdrk4rdpStageA p A F k t U_* = U_*` (without assuming `IsUnit A`). -/
theorem etdrk4rdpStageA_equilibrium (p : RDPParams) {k : ℝ} {A : Matrix ι ι ℝ}
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hunit_half : ∀ i, IsUnit (1 + (p.b i / 2 * k) • A))
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (t : ℝ) {U : ι → ℝ} (heq : F U t = A *ᵥ U) :
    etdrk4rdpStageA p A F k t U = U := by
  rw [etdrk4rdpStageA_eq_pf, heq, Matrix.mulVec_mulVec, comm_rdpPtildePF p k A hunit_half,
    mul_rdpPtildePF_eq p hb0 hbinj hunit_half, Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]

/-- **Equilibrium Preservation (Stage $b_n$)**: when $F(U_*, t) = A U_*$ and
$F(U_*, t + k/2) = A U_*$, `etdrk4rdpStageB p A F k t U_* = U_*`. -/
theorem etdrk4rdpStageB_equilibrium (p : RDPParams) {k : ℝ} {A : Matrix ι ι ℝ}
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hunit_half : ∀ i, IsUnit (1 + (p.b i / 2 * k) • A))
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (t : ℝ) {U : ι → ℝ}
    (heq0 : F U t = A *ᵥ U) (heq1 : F U (t + k / 2) = A *ᵥ U) :
    etdrk4rdpStageB p A F k t U = U := by
  rw [etdrk4rdpStageB_eq_pf, etdrk4rdpStageA_equilibrium p hb0 hbinj hunit_half F t heq0,
    heq1, Matrix.mulVec_mulVec, comm_rdpPtildePF p k A hunit_half,
    mul_rdpPtildePF_eq p hb0 hbinj hunit_half, Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]

/-- **Equilibrium Preservation (Stage $c_n$)**: when $F(U_*, t) = A U_*$ and
$F(U_*, t + k/2) = A U_*$, `etdrk4rdpStageC p A F k t U_* = U_*`. -/
theorem etdrk4rdpStageC_equilibrium (p : RDPParams) {k : ℝ} {A : Matrix ι ι ℝ}
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hunit_half : ∀ i, IsUnit (1 + (p.b i / 2 * k) • A))
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (t : ℝ) {U : ι → ℝ}
    (heq0 : F U t = A *ᵥ U) (heq1 : F U (t + k / 2) = A *ᵥ U) :
    etdrk4rdpStageC p A F k t U = U := by
  rw [etdrk4rdpStageC_eq_pf, etdrk4rdpStageA_equilibrium p hb0 hbinj hunit_half F t heq0,
    etdrk4rdpStageB_equilibrium p hb0 hbinj hunit_half F t heq0 heq1, heq0, heq1,
    two_smul, add_sub_cancel_right, Matrix.mulVec_mulVec, comm_rdpPtildePF p k A hunit_half,
    mul_rdpPtildePF_eq p hb0 hbinj hunit_half, Matrix.sub_mulVec, Matrix.one_mulVec,
    add_sub_cancel]

/-- **Equilibrium Preservation (Single Step)**: for any fourth-order RDP method and any equilibrium
$U_*$ satisfying $F(U_*, s) = A U_*$ at $s \in \{t, t + k/2, t + k\}$,
`etdrk4rdpStep p A F k t U_* = U_*`, even when $A$ is singular. -/
theorem etdrk4rdpStep_equilibrium (p : RDPParams) {k : ℝ} {A : Matrix ι ι ℝ}
    (hord : Polynomial.IsExpRationalOrder p.numPoly p.denomPoly 4)
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hunit_half : ∀ i, IsUnit (1 + (p.b i / 2 * k) • A))
    (hunit_full : ∀ i, IsUnit (1 + (p.b i * k) • A))
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (t : ℝ) {U : ι → ℝ}
    (heq0 : F U t = A *ᵥ U) (heq1 : F U (t + k / 2) = A *ᵥ U)
    (heq2 : F U (t + k) = A *ᵥ U) :
    etdrk4rdpStep p A F k t U = U := by
  obtain ⟨ha1, ha2, ha3, _⟩ := (isExpRationalOrder_four_iff p).mp hord
  rw [etdrk4rdpStep_eq_pf,
    etdrk4rdpStageA_equilibrium p hb0 hbinj hunit_half F t heq0,
    etdrk4rdpStageB_equilibrium p hb0 hbinj hunit_half F t heq0 heq1,
    etdrk4rdpStageC_equilibrium p hb0 hbinj hunit_half F t heq0 heq1, heq0, heq1, heq2]
  have h2 : ((2 : ℝ) • rdpP2PF p k A) *ᵥ (A *ᵥ U + A *ᵥ U) =
      ((4 : ℝ) • rdpP2PF p k A) *ᵥ (A *ᵥ U) := by
    rw [Matrix.smul_mulVec, ← two_smul ℝ (A *ᵥ U), Matrix.mulVec_smul, smul_smul,
      show (2 : ℝ) * 2 = 4 by norm_num, Matrix.smul_mulVec]
  rw [add_assoc, add_assoc, ← add_assoc (rdpP1PF p k A *ᵥ (A *ᵥ U)), h2,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec,
    ← Matrix.add_mulVec, ← add_mul, ← add_mul, comm_rdpPsum p k A hunit_full,
    mul_rdpP1_add_four_P2_add_P3_eq p ha1 ha2 ha3 hb0 hbinj hunit_full,
    Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]

/-- **Equilibrium Preservation (Discrete Trajectory)**: any steady state $U_*$ with
$F(U_*, t) = A U_*$ for all $t \in \mathbb{R}$ is fixed by `etdrk4rdpTrajectory`. -/
theorem etdrk4rdpTrajectory_equilibrium (p : RDPParams) {k : ℝ} {A : Matrix ι ι ℝ}
    (hord : Polynomial.IsExpRationalOrder p.numPoly p.denomPoly 4)
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hunit_half : ∀ i, IsUnit (1 + (p.b i / 2 * k) • A))
    (hunit_full : ∀ i, IsUnit (1 + (p.b i * k) • A))
    (F : (ι → ℝ) → ℝ → (ι → ℝ)) (t0 : ℝ) {U : ι → ℝ}
    (heq : ∀ t : ℝ, F U t = A *ᵥ U) (n : ℕ) :
    etdrk4rdpTrajectory p A F k t0 U n = U := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [etdrk4rdpTrajectory_succ, ih]
    exact etdrk4rdpStep_equilibrium p hord hb0 hbinj hunit_half hunit_full F _
      (heq _) (heq _) (heq _)

end SteadyState

end StructuralProperties

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section NonDegenerateWitnesses

/-- Non-degenerate joint-hypothesis witness for `existsUnique_etdrk4rdp_linear_solves_dirichlet2D`
with 2 species, 3×3 interior grid (18 components), `h = 1 / 4`, `d = ![1, 2]`, `k = 1 / 10`,
and nonzero state `U = fun _ ↦ 1`. -/
theorem existsUnique_etdrk4rdp_linear_solves_dirichlet2D_witness :
    let p := exactOrder4RDPParams
    let d : Fin 2 → ℝ := ![1, 2]
    let A := speciesDiffusionMatrix d (laplacian2D (dirichletDiffMatrix1D 3 (1 / 4)))
    let F : (Fin 2 × (Fin 3 × Fin 3) → ℝ) → ℝ → (Fin 2 × (Fin 3 × Fin 3) → ℝ) :=
      fun u _ ↦ -u
    let U : Fin 2 × (Fin 3 × Fin 3) → ℝ := fun _ ↦ 1
    U ≠ 0 ∧
      ∃! sol : (Fin 4 → Fin 2 × (Fin 3 × Fin 3) → ℝ) ×
          (Fin 4 → Fin 2 × (Fin 3 × Fin 3) → ℝ) ×
          (Fin 4 → Fin 2 × (Fin 3 × Fin 3) → ℝ) ×
          (Fin 4 → Fin 2 × (Fin 3 × Fin 3) → ℝ) ×
          (Fin 2 × (Fin 3 × Fin 3) → ℝ) ×
          (Fin 2 × (Fin 3 × Fin 3) → ℝ) ×
          (Fin 2 × (Fin 3 × Fin 3) → ℝ) ×
          (Fin 2 × (Fin 3 × Fin 3) → ℝ),
        IsETDRK4RDPLinearSolveStep p A F (1 / 10) 0 U sol.1 sol.2.1 sol.2.2.1 sol.2.2.2.1
          sol.2.2.2.2.1 sol.2.2.2.2.2.1 sol.2.2.2.2.2.2.1 sol.2.2.2.2.2.2.2 := by
  refine ⟨fun h0 ↦ one_ne_zero (congrFun h0 (0, (0, 0))),
    existsUnique_etdrk4rdp_linear_solves_dirichlet2D exactOrder4RDPParams
      exactOrder4RDPParams_poles_pos (by decide) (by norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) (by norm_num) (fun u _ ↦ -u) 0 (fun _ ↦ 1)⟩

/-- Non-degenerate joint-hypothesis witness for `existsUnique_etdrk4rdp_linear_solves_neumann2D`
with 2 species, 5×5 Neumann grid (50 components), `h = 1 / 4`, `d = ![1, 2]`, `k = 1 / 10`,
and nonzero state `U = fun _ ↦ 1`. -/
theorem existsUnique_etdrk4rdp_linear_solves_neumann2D_witness :
    let p := exactOrder4RDPParams
    let d : Fin 2 → ℝ := ![1, 2]
    let A := speciesDiffusionMatrix d (laplacian2D (neumannDiffMatrix1D 3 (1 / 4)))
    let F : (Fin 2 × (Fin 5 × Fin 5) → ℝ) → ℝ → (Fin 2 × (Fin 5 × Fin 5) → ℝ) :=
      fun _ _ ↦ 0
    let U : Fin 2 × (Fin 5 × Fin 5) → ℝ := fun _ ↦ 1
    U ≠ 0 ∧
      ∃! sol : (Fin 4 → Fin 2 × (Fin 5 × Fin 5) → ℝ) ×
          (Fin 4 → Fin 2 × (Fin 5 × Fin 5) → ℝ) ×
          (Fin 4 → Fin 2 × (Fin 5 × Fin 5) → ℝ) ×
          (Fin 4 → Fin 2 × (Fin 5 × Fin 5) → ℝ) ×
          (Fin 2 × (Fin 5 × Fin 5) → ℝ) ×
          (Fin 2 × (Fin 5 × Fin 5) → ℝ) ×
          (Fin 2 × (Fin 5 × Fin 5) → ℝ) ×
          (Fin 2 × (Fin 5 × Fin 5) → ℝ),
        IsETDRK4RDPLinearSolveStep p A F (1 / 10) 0 U sol.1 sol.2.1 sol.2.2.1 sol.2.2.2.1
          sol.2.2.2.2.1 sol.2.2.2.2.2.1 sol.2.2.2.2.2.2.1 sol.2.2.2.2.2.2.2 := by
  refine ⟨fun h0 ↦ one_ne_zero (congrFun h0 (0, (0, 0))),
    existsUnique_etdrk4rdp_linear_solves_neumann2D exactOrder4RDPParams
      exactOrder4RDPParams_poles_pos (by decide) (by norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) (by norm_num) (fun _ _ ↦ 0) 0 (fun _ ↦ 1)⟩

/-- Non-degenerate joint-hypothesis witness for
`etdrk4rdpStep_eq_substituted_coxMatthews_dirichlet2D` with 2 species, 3×3 interior grid
(18 components), `h = 1 / 4`, `d = ![1, 2]`, `k = 1 / 10`, and nonzero state `U = fun _ ↦ 1`. -/
theorem etdrk4rdpStep_eq_substituted_coxMatthews_dirichlet2D_witness :
    let p := exactOrder4RDPParams
    let d : Fin 2 → ℝ := ![1, 2]
    let A := speciesDiffusionMatrix d (laplacian2D (dirichletDiffMatrix1D 3 (1 / 4)))
    let F : (Fin 2 × (Fin 3 × Fin 3) → ℝ) → ℝ → (Fin 2 × (Fin 3 × Fin 3) → ℝ) :=
      fun u _ ↦ -u
    let U : Fin 2 × (Fin 3 × Fin 3) → ℝ := fun _ ↦ 1
    U ≠ 0 ∧ etdrk4rdpStep p A F (1 / 10) 0 U = rdpSubstCoxMatthewsStep p A F (1 / 10) 0 U := by
  refine ⟨fun h0 ↦ one_ne_zero (congrFun h0 (0, (0, 0))),
    etdrk4rdpStep_eq_substituted_coxMatthews_dirichlet2D exactOrder4RDPParams
      exactOrder4RDPParams_order_four exactOrder4RDPParams_poles_pos
      exactOrder4RDPParams_poles_injective (by decide) (by norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) (by norm_num) (fun u _ ↦ -u) 0 (fun _ ↦ 1)⟩

private lemma laplacian2D_mulVec_const {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ)
    (hB : B *ᵥ (fun _ ↦ (1 : ℝ)) = 0) :
    laplacian2D B *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext ⟨j1, j2⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [laplacian2D_apply, mul_one, Finset.sum_add_distrib, Pi.zero_apply]
  have hrow : ∀ x : Fin p, ∑ y : Fin p, B x y = 0 := fun x ↦ by
    have hx := congrFun hB x
    simpa only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] using hx
  have h1 : (∑ x : Fin p, ∑ x_1 : Fin p, if j2 = x_1 then B j1 x else 0) = 0 := by
    rw [Finset.sum_comm]
    have hin : ∀ y : Fin p,
        (∑ x : Fin p, if j2 = y then B j1 x else 0) =
        if j2 = y then ∑ x : Fin p, B j1 x else 0 := fun y ↦ by
      by_cases h : j2 = y
      · simp only [h, ite_true]
      · simp only [h, ite_false, Finset.sum_const_zero]
    simp_rw [hin]
    rw [Finset.sum_ite_eq Finset.univ j2 (fun _ ↦ ∑ x : Fin p, B j1 x),
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ j2) h]
    exact hrow j1
  have h2 : (∑ x : Fin p, ∑ x_1 : Fin p, if j1 = x then B j2 x_1 else 0) = 0 := by
    have hin : ∀ x : Fin p,
        (∑ x_1 : Fin p, if j1 = x then B j2 x_1 else 0) =
        if j1 = x then ∑ x_1 : Fin p, B j2 x_1 else 0 := fun x ↦ by
      by_cases h : j1 = x
      · simp only [h, ite_true]
      · simp only [h, ite_false, Finset.sum_const_zero]
    simp_rw [hin]
    rw [Finset.sum_ite_eq Finset.univ j1 (fun _ ↦ ∑ x_1 : Fin p, B j2 x_1),
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ j1) h]
    exact hrow j2
  rw [h1, h2, add_zero]

private lemma speciesDiffusionMatrix_mulVec_const_blocks {s : ℕ} {ι : Type*} [Fintype ι]
    (d : Fin s → ℝ) (A : Matrix ι ι ℝ) (c : Fin s → ℝ)
    (hA : A *ᵥ (fun _ ↦ (1 : ℝ)) = 0) :
    speciesDiffusionMatrix d A *ᵥ (fun q : Fin s × ι ↦ c q.1) = 0 := by
  ext ⟨i, j⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [speciesDiffusionMatrix_apply, ite_mul, zero_mul, Pi.zero_apply]
  have hinner : ∀ x : Fin s,
      (∑ x_1 : ι, if i = x then d i * A j x_1 * c x else 0) =
      if i = x then ∑ x_1 : ι, d i * A j x_1 * c x else 0 := fun x ↦ by
    by_cases h : i = x
    · simp only [h, ite_true]
    · simp only [h, ite_false, Finset.sum_const_zero]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq Finset.univ i (fun x ↦ ∑ x_1 : ι, d i * A j x_1 * c x),
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
  have hrow : ∑ l : ι, A j l = 0 := by
    have hj := congrFun hA j
    simpa only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] using hj
  calc ∑ l : ι, d i * A j l * c i = (d i * c i) * ∑ l : ι, A j l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = 0 := by rw [hrow, mul_zero]

/-- Non-degenerate joint-hypothesis witness for `etdrk4rdpTrajectory_equilibrium` on the
2D multi-species Neumann diffusion operator with the Section 4.4 Brusselator parameters
`d = ![2 / 1000, 2 / 1000]`, `A_Bruss = 1`, `B_Bruss = 34 / 10`, and nonzero spatially uniform
Brusselator steady state `U_* = (1, 34 / 10)`. -/
theorem etdrk4rdpTrajectory_equilibrium_neumann2D_witness :
    let p := exactOrder4RDPParams
    let d : Fin 2 → ℝ := ![2 / 1000, 2 / 1000]
    let A := speciesDiffusionMatrix d (laplacian2D (neumannDiffMatrix1D 3 (1 / 4)))
    let F : (Fin 2 × (Fin 5 × Fin 5) → ℝ) → ℝ → (Fin 2 × (Fin 5 × Fin 5) → ℝ) :=
      fun U _ q ↦ if q.1 = 0
        then 1 + (U (0, q.2)) ^ 2 * U (1, q.2) - (34 / 10 + 1) * U (0, q.2)
        else (34 / 10) * U (0, q.2) - (U (0, q.2)) ^ 2 * U (1, q.2)
    let Ustar : Fin 2 × (Fin 5 × Fin 5) → ℝ := fun q ↦ if q.1 = 0 then 1 else 34 / 10
    Ustar ≠ 0 ∧ ∀ n : ℕ, etdrk4rdpTrajectory p A F (1 / 10) 0 Ustar n = Ustar := by
  intro p d A F Ustar
  have hUstar_ne : Ustar ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 (0, (0, 0))
    simp only [Ustar, ite_true, Pi.zero_apply] at h00
    exact one_ne_zero h00
  have hd : ∀ i : Fin 2, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hunit_half : ∀ i : Fin 4, IsUnit (1 + (p.b i / 2 * (1 / 10 : ℝ)) • A) := fun i ↦
    isUnit_one_add_smul_speciesDiffusionMatrix_neumann2D (by decide) (by norm_num) hd
      (mul_nonneg (div_nonneg (exactOrder4RDPParams_poles_pos i).le two_pos.le) (by norm_num))
  have hunit_full : ∀ i : Fin 4, IsUnit (1 + (p.b i * (1 / 10 : ℝ)) • A) := fun i ↦
    isUnit_one_add_smul_speciesDiffusionMatrix_neumann2D (by decide) (by norm_num) hd
      (mul_nonneg (exactOrder4RDPParams_poles_pos i).le (by norm_num))
  have hF0 : ∀ t : ℝ, F Ustar t = 0 := fun t ↦ by
    ext ⟨i, j⟩
    fin_cases i <;> simp [F, Ustar]
    ring
  have hL0 : laplacian2D (neumannDiffMatrix1D 3 (1 / 4 : ℝ)) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 :=
    laplacian2D_mulVec_const (neumannDiffMatrix1D 3 (1 / 4 : ℝ))
      (neumannDiffMatrix1D_mulVec_const (by decide) (1 / 4) 1)
  have hA0 : A *ᵥ Ustar = 0 :=
    speciesDiffusionMatrix_mulVec_const_blocks d (laplacian2D (neumannDiffMatrix1D 3 (1 / 4 : ℝ)))
      (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 34 / 10) hL0
  have heq : ∀ t : ℝ, F Ustar t = A *ᵥ Ustar := fun t ↦ (hF0 t).trans hA0.symm
  refine ⟨hUstar_ne, fun n ↦ etdrk4rdpTrajectory_equilibrium p exactOrder4RDPParams_order_four
    (fun i ↦ (exactOrder4RDPParams_poles_pos i).ne') exactOrder4RDPParams_poles_injective
    hunit_half hunit_full F 0 heq n⟩

end NonDegenerateWitnesses

end Papers.arxiv_2507_01245
