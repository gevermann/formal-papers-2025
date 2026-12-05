module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Evren M. Turan, Stefano Moret, André Bardow, "ORACLE: A rigorous metric and method to explore all
near-optimal designs for energy systems", arXiv:2509.26452 (2025-11-19),
https://arxiv.org/abs/2509.26452. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Papers.arxiv_2509_26452.Defs

/-!
# Problem Formulations, Dual Objectives, and Step Transitions for ORACLE

Problem predicates, dual Lagrangians, parametric cost objectives, ORACLE step transition
relations, MGA weighting recurrences, and furthest-missed-design formulations together with
`@[simp]` / `_def` / `_iff` APIs.

## Main declarations

- **Bilevel and Big-$M$ predicates**:
  `Papers.«arxiv-2509.26452».lowerLevelFeasible`,
  `Papers.«arxiv-2509.26452».lowerLevelFeasibleWrong`,
  `Papers.«arxiv-2509.26452».IsRepairedComplementarityBigM`,
  `Papers.«arxiv-2509.26452».IsSourceBrokenComplementarityBigM`.
- **Closest-feasible LP, Lagrange dual, and parametric cost cut**:
  `Papers.«arxiv-2509.26452».closestFeasibleLPFeasible`,
  `Papers.«arxiv-2509.26452».IsClosestFeasibleDualFeasible`,
  `Papers.«arxiv-2509.26452».closestFeasibleLagrangianTerm`,
  `Papers.«arxiv-2509.26452».closestFeasibleDualObjEReal`,
  `Papers.«arxiv-2509.26452».paramCostEReal`,
  `Papers.«arxiv-2509.26452».paramCostDualFeasible`.
- **ORACLE algorithm step, MGA schemes, and missed-design problem**:
  `Papers.«arxiv-2509.26452».IsOracleStep`,
  `Papers.«arxiv-2509.26452».hsjIndicator`,
  `Papers.«arxiv-2509.26452».hsjWeights`,
  `Papers.«arxiv-2509.26452».hsjRelWeights`,
  `Papers.«arxiv-2509.26452».MostDistantFeasible`,
  `Papers.«arxiv-2509.26452».mostDistantValue`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.26452`, 2025-11-19):
- Section 3.2.3 & Section 3.2.4 (`\label{eq: closest-feasible-inf}`): `closestFeasibleLPFeasible`,
  `IsOracleStep`.
- Section 4.3 (`\label{eq: most-distant-design}`): `MostDistantFeasible`, `mostDistantValue`.
- Appendix B.1 (`\label{eq: elem-wise-indicator}`): `hsjIndicator`, `hsjWeights`, `hsjRelWeights`.
- Appendix B.2 (`\label{eq: bi-level-pinfty}`): `lowerLevelFeasible`, `lowerLevelFeasibleWrong`,
  `IsRepairedComplementarityBigM`, `IsSourceBrokenComplementarityBigM`.
- Appendix B.4 (`\label{eq: closest-feasible-inf-DUAL}`, `\label{eq: total-cost-cut-prob}`):
  `IsClosestFeasibleDualFeasible`, `closestFeasibleLagrangianTerm`,
  `closestFeasibleDualObjEReal`, `paramCostEReal`, `paramCostDualFeasible`.

## Formalization notes

Documents the two Appendix B.2 sign discrepancies (`lowerLevelFeasibleWrong` omitting the minus
sign in $-t \le z_{\mathcal{O}} - z_{\mathcal{I}} \le t$, and
`IsSourceBrokenComplementarityBigM` omitting the negation on the slack in the Big-$M$ bound);
see `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix ENNReal

namespace Papers.arxiv_2509_26452

/-! ### 1. Bilevel $\ell_\infty$ Feasibility and Big-M Complementarity -/

section BilevelAndBigM

/-- Lower-level $\ell_\infty$-distance LP feasibility for fixed outer point $z_{\mathcal{O}}$,
using the corrected norm constraint $-t \le (z_{\mathcal{O}})_j - (z_{\mathcal{I}})_j \le t$. -/
def lowerLevelFeasible {m n_z : ℕ} (pts : Fin m → (Fin n_z → ℝ)) (zO : Fin n_z → ℝ)
    (t : ℝ) (zI : Fin n_z → ℝ) (lam : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • pts i = zI ∧
    ∀ j, -t ≤ zO j - zI j ∧ zO j - zI j ≤ t

lemma lowerLevelFeasible_def {m n_z : ℕ} (pts : Fin m → (Fin n_z → ℝ)) (zO : Fin n_z → ℝ)
    (t : ℝ) (zI : Fin n_z → ℝ) (lam : Fin m → ℝ) :
    lowerLevelFeasible pts zO t zI lam =
      ((∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • pts i = zI ∧
        ∀ j, -t ≤ zO j - zI j ∧ zO j - zI j ≤ t) :=
  rfl

@[simp, grind =]
lemma lowerLevelFeasible_iff {m n_z : ℕ} {pts : Fin m → (Fin n_z → ℝ)} {zO : Fin n_z → ℝ}
    {t : ℝ} {zI : Fin n_z → ℝ} {lam : Fin m → ℝ} :
    lowerLevelFeasible pts zO t zI lam ↔
      (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • pts i = zI ∧
        ∀ j, -t ≤ zO j - zI j ∧ zO j - zI j ≤ t :=
  Iff.rfl

/-- Lower-level constraint written literally in source Appendix B.2 as
$t \le z_{\mathcal{O}} - z_{\mathcal{I}} \le t$ (omitting the leading minus sign). -/
def lowerLevelFeasibleWrong {m n_z : ℕ} (pts : Fin m → (Fin n_z → ℝ)) (zO : Fin n_z → ℝ)
    (t : ℝ) (zI : Fin n_z → ℝ) (lam : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • pts i = zI ∧
    ∀ j, t ≤ zO j - zI j ∧ zO j - zI j ≤ t

lemma lowerLevelFeasibleWrong_def {m n_z : ℕ} (pts : Fin m → (Fin n_z → ℝ)) (zO : Fin n_z → ℝ)
    (t : ℝ) (zI : Fin n_z → ℝ) (lam : Fin m → ℝ) :
    lowerLevelFeasibleWrong pts zO t zI lam =
      ((∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • pts i = zI ∧
        ∀ j, t ≤ zO j - zI j ∧ zO j - zI j ≤ t) :=
  rfl

@[simp, grind =]
lemma lowerLevelFeasibleWrong_iff {m n_z : ℕ} {pts : Fin m → (Fin n_z → ℝ)} {zO : Fin n_z → ℝ}
    {t : ℝ} {zI : Fin n_z → ℝ} {lam : Fin m → ℝ} :
    lowerLevelFeasibleWrong pts zO t zI lam ↔
      (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • pts i = zI ∧
        ∀ j, t ≤ zO j - zI j ∧ zO j - zI j ≤ t :=
  Iff.rfl

/-- Repaired Fortuny-Amat–McCarl Big-$M$ complementarity system for nonnegative slack vector
`slack` and dual multipliers `lam`: $\lambda_i \le u_i M_D$, $\mathrm{slack}_i \le M_P (1 - u_i)$,
with binary $u_i \in \{0, 1\}$. -/
def IsRepairedComplementarityBigM {n_IL : ℕ} (slack lam u : Fin n_IL → ℝ) (M_D M_P : ℝ) :
    Prop :=
  (∀ i, Optimization.IsBinary (u i)) ∧
    (∀ i, 0 ≤ lam i ∧ 0 ≤ slack i) ∧
    (∀ i, lam i ≤ u i * M_D) ∧
    (∀ i, slack i ≤ M_P * (1 - u i))

lemma isRepairedComplementarityBigM_def {n_IL : ℕ} (slack lam u : Fin n_IL → ℝ) (M_D M_P : ℝ) :
    IsRepairedComplementarityBigM slack lam u M_D M_P =
      ((∀ i, Optimization.IsBinary (u i)) ∧
        (∀ i, 0 ≤ lam i ∧ 0 ≤ slack i) ∧
        (∀ i, lam i ≤ u i * M_D) ∧
        (∀ i, slack i ≤ M_P * (1 - u i))) :=
  rfl

@[simp, grind =]
lemma isRepairedComplementarityBigM_iff {n_IL : ℕ} {slack lam u : Fin n_IL → ℝ} {M_D M_P : ℝ} :
    IsRepairedComplementarityBigM slack lam u M_D M_P ↔
      (∀ i, Optimization.IsBinary (u i)) ∧
        (∀ i, 0 ≤ lam i ∧ 0 ≤ slack i) ∧
        (∀ i, lam i ≤ u i * M_D) ∧
        (∀ i, slack i ≤ M_P * (1 - u i)) :=
  Iff.rfl

/-- Big-$M$ complementarity condition as literally written in source Appendix B.2, where
`negSlack i = (B_L y_L + C_L x_U - d_L) i ≤ 0` and the second Big-$M$ bound is written
`negSlack i ≤ M_P * (1 - u i)` without negating `negSlack`. -/
def IsSourceBrokenComplementarityBigM {n_IL : ℕ} (negSlack lam u : Fin n_IL → ℝ)
    (M_D M_P : ℝ) : Prop :=
  (∀ i, Optimization.IsBinary (u i)) ∧
    (∀ i, 0 ≤ lam i ∧ negSlack i ≤ 0) ∧
    (∀ i, lam i ≤ u i * M_D) ∧
    (∀ i, negSlack i ≤ M_P * (1 - u i))

lemma isSourceBrokenComplementarityBigM_def {n_IL : ℕ} (negSlack lam u : Fin n_IL → ℝ)
    (M_D M_P : ℝ) :
    IsSourceBrokenComplementarityBigM negSlack lam u M_D M_P =
      ((∀ i, Optimization.IsBinary (u i)) ∧
        (∀ i, 0 ≤ lam i ∧ negSlack i ≤ 0) ∧
        (∀ i, lam i ≤ u i * M_D) ∧
        (∀ i, negSlack i ≤ M_P * (1 - u i))) :=
  rfl

@[simp, grind =]
lemma isSourceBrokenComplementarityBigM_iff {n_IL : ℕ} {negSlack lam u : Fin n_IL → ℝ}
    {M_D M_P : ℝ} :
    IsSourceBrokenComplementarityBigM negSlack lam u M_D M_P ↔
      (∀ i, Optimization.IsBinary (u i)) ∧
        (∀ i, 0 ≤ lam i ∧ negSlack i ≤ 0) ∧
        (∀ i, lam i ≤ u i * M_D) ∧
        (∀ i, negSlack i ≤ M_P * (1 - u i)) :=
  Iff.rfl

end BilevelAndBigM

/-! ### 2. Closest Feasible Point LP, Lagrange Dual, and Parametric Cost Cut -/

section DualityAndCostCut

/-- Feasibility predicate for the closest near-optimal point LP in $\ell_\infty$ norm (`Step 3`):
$\|z_{\mathcal{O}}^* - z_f\|_\infty \le t$, $S x = z_f$, $A x \le b$, $F x = d$, and
$c^\top x \le v^*(1 + \varepsilon)$. -/
def closestFeasibleLPFeasible {n_x n_i n_e n_z : ℕ} (P : LinearProgram n_x n_i n_e)
    (S : Matrix (Fin n_z) (Fin n_x) ℝ) (vStar ε : ℝ) (zO_star : Fin n_z → ℝ)
    (t : ℝ) (zF : Fin n_z → ℝ) (x : Fin n_x → ℝ) : Prop :=
  (∀ j, -t ≤ zO_star j - zF j ∧ zO_star j - zF j ≤ t) ∧
    S *ᵥ x = zF ∧ x ∈ P.nearOptimalSet vStar ε

lemma closestFeasibleLPFeasible_def {n_x n_i n_e n_z : ℕ} (P : LinearProgram n_x n_i n_e)
    (S : Matrix (Fin n_z) (Fin n_x) ℝ) (vStar ε : ℝ) (zO_star : Fin n_z → ℝ)
    (t : ℝ) (zF : Fin n_z → ℝ) (x : Fin n_x → ℝ) :
    closestFeasibleLPFeasible P S vStar ε zO_star t zF x =
      ((∀ j, -t ≤ zO_star j - zF j ∧ zO_star j - zF j ≤ t) ∧
        S *ᵥ x = zF ∧ x ∈ P.nearOptimalSet vStar ε) :=
  rfl

@[simp, grind =]
lemma closestFeasibleLPFeasible_iff {n_x n_i n_e n_z : ℕ} {P : LinearProgram n_x n_i n_e}
    {S : Matrix (Fin n_z) (Fin n_x) ℝ} {vStar ε : ℝ} {zO_star : Fin n_z → ℝ}
    {t : ℝ} {zF : Fin n_z → ℝ} {x : Fin n_x → ℝ} :
    closestFeasibleLPFeasible P S vStar ε zO_star t zF x ↔
      (∀ j, -t ≤ zO_star j - zF j ∧ zO_star j - zF j ≤ t) ∧
        S *ᵥ x = zF ∧ x ∈ P.nearOptimalSet vStar ε :=
  Iff.rfl

/-- Dual feasibility constraints $\lambda_A \ge 0$, $\lambda_v \ge 0$, $\|\mu\|_{p^*} \le 1$ for
the Lagrange dual of the closest-feasible-point problem. -/
def IsClosestFeasibleDualFeasible {n_z n_i : ℕ} (q : ℝ≥0∞)
    (mu : PiLp q (fun _ : Fin n_z ↦ ℝ)) (lamA : Fin n_i → ℝ) (lamV : ℝ) : Prop :=
  (∀ i, 0 ≤ lamA i) ∧ 0 ≤ lamV ∧ ‖mu‖ ≤ 1

lemma isClosestFeasibleDualFeasible_def {n_z n_i : ℕ} (q : ℝ≥0∞)
    (mu : PiLp q (fun _ : Fin n_z ↦ ℝ)) (lamA : Fin n_i → ℝ) (lamV : ℝ) :
    IsClosestFeasibleDualFeasible q mu lamA lamV =
      ((∀ i, 0 ≤ lamA i) ∧ 0 ≤ lamV ∧ ‖mu‖ ≤ 1) :=
  rfl

@[simp, grind =]
lemma isClosestFeasibleDualFeasible_iff {n_z n_i : ℕ} {q : ℝ≥0∞}
    {mu : PiLp q (fun _ : Fin n_z ↦ ℝ)} {lamA : Fin n_i → ℝ} {lamV : ℝ} :
    IsClosestFeasibleDualFeasible q mu lamA lamV ↔
      (∀ i, 0 ≤ lamA i) ∧ 0 ≤ lamV ∧ ‖mu‖ ≤ 1 :=
  Iff.rfl

/-- Primal Lagrangian inner term inside the infimum of the closest-feasible-point Lagrange dual:
$\lambda_A^\top (A x - b) + \eta_S^\top (S x - z_f) + \eta_F^\top (F x - d) +
\lambda_v (c^\top x - v^*(1 + \varepsilon)) - \mu^\top z_f$. -/
def closestFeasibleLagrangianTerm {n_x n_i n_e n_z : ℕ} (P : LinearProgram n_x n_i n_e)
    (S : Matrix (Fin n_z) (Fin n_x) ℝ) (vStar ε : ℝ) (mu : Fin n_z → ℝ)
    (lamA : Fin n_i → ℝ) (etaS : Fin n_z → ℝ) (etaF : Fin n_e → ℝ) (lamV : ℝ)
    (x : Fin n_x → ℝ) (zF : Fin n_z → ℝ) : ℝ :=
  lamA ⬝ᵥ (P.ineqMat *ᵥ x - P.ineqRhs) + etaS ⬝ᵥ (S *ᵥ x - zF) +
    etaF ⬝ᵥ (P.eqMat *ᵥ x - P.eqRhs) + lamV * (P.cost ⬝ᵥ x - vStar * (1 + ε)) - mu ⬝ᵥ zF

lemma closestFeasibleLagrangianTerm_def {n_x n_i n_e n_z : ℕ} (P : LinearProgram n_x n_i n_e)
    (S : Matrix (Fin n_z) (Fin n_x) ℝ) (vStar ε : ℝ) (mu : Fin n_z → ℝ)
    (lamA : Fin n_i → ℝ) (etaS : Fin n_z → ℝ) (etaF : Fin n_e → ℝ) (lamV : ℝ)
    (x : Fin n_x → ℝ) (zF : Fin n_z → ℝ) :
    closestFeasibleLagrangianTerm P S vStar ε mu lamA etaS etaF lamV x zF =
      lamA ⬝ᵥ (P.ineqMat *ᵥ x - P.ineqRhs) + etaS ⬝ᵥ (S *ᵥ x - zF) +
        etaF ⬝ᵥ (P.eqMat *ᵥ x - P.eqRhs) + lamV * (P.cost ⬝ᵥ x - vStar * (1 + ε)) - mu ⬝ᵥ zF :=
  rfl

/-- Extended-real dual objective of the closest-feasible-point Lagrange dual:
$\mu^\top z_{\mathcal{O}}^* + \inf_{x, z_f} L(x, z_f; \mu, \lambda_A, \eta_S, \eta_F, \lambda_v)$.
Using `EReal` faithfully records `⊥` whenever the inner infimum is unbounded below. -/
noncomputable def closestFeasibleDualObjEReal {n_x n_i n_e n_z : ℕ}
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    (vStar ε : ℝ) (zO_star mu : Fin n_z → ℝ) (lamA : Fin n_i → ℝ) (etaS : Fin n_z → ℝ)
    (etaF : Fin n_e → ℝ) (lamV : ℝ) : EReal :=
  (mu ⬝ᵥ zO_star : ℝ) +
    sInf ((fun p : (Fin n_x → ℝ) × (Fin n_z → ℝ) ↦
      (closestFeasibleLagrangianTerm P S vStar ε mu lamA etaS etaF lamV p.1 p.2 : EReal)) ''
        Set.univ)

lemma closestFeasibleDualObjEReal_def {n_x n_i n_e n_z : ℕ}
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    (vStar ε : ℝ) (zO_star mu : Fin n_z → ℝ) (lamA : Fin n_i → ℝ) (etaS : Fin n_z → ℝ)
    (etaF : Fin n_e → ℝ) (lamV : ℝ) :
    closestFeasibleDualObjEReal P S vStar ε zO_star mu lamA etaS etaF lamV =
      (mu ⬝ᵥ zO_star : ℝ) +
        sInf ((fun p : (Fin n_x → ℝ) × (Fin n_z → ℝ) ↦
          (closestFeasibleLagrangianTerm P S vStar ε mu lamA etaS etaF lamV p.1 p.2 : EReal)) ''
            Set.univ) :=
  rfl

/-- Parametric optimal cost function $v_f^*(z) = \inf \{c^\top x \mid S x = z,\; A x \le b,\;
F x = d\}$ valued in `EReal` (`⊤` when infeasible at $z$, `⊥` if unbounded below). -/
noncomputable def paramCostEReal {n_x n_i n_e n_z : ℕ} (P : LinearProgram n_x n_i n_e)
    (S : Matrix (Fin n_z) (Fin n_x) ℝ) (z : Fin n_z → ℝ) : EReal :=
  sInf ((fun x : Fin n_x → ℝ ↦ ((P.cost ⬝ᵥ x : ℝ) : EReal)) ''
    {x | S *ᵥ x = z ∧ P.IsFeasible x})

lemma paramCostEReal_def {n_x n_i n_e n_z : ℕ} (P : LinearProgram n_x n_i n_e)
    (S : Matrix (Fin n_z) (Fin n_x) ℝ) (z : Fin n_z → ℝ) :
    paramCostEReal P S z =
      sInf ((fun x : Fin n_x → ℝ ↦ ((P.cost ⬝ᵥ x : ℝ) : EReal)) ''
        {x | S *ᵥ x = z ∧ P.IsFeasible x}) :=
  rfl

/-- Dual feasibility for the parametric cost LP $v_f^*(z)$: $\lambda_A \ge 0$ and
$c - S^\top \lambda_S + A^\top \lambda_A + F^\top \eta_F = 0$, matching the Lagrangian
$c^\top x + \lambda_S^\top (z - S x) + \lambda_A^\top (A x - b) + \eta_F^\top (F x - d)$. -/
def paramCostDualFeasible {n_x n_i n_e n_z : ℕ} (P : LinearProgram n_x n_i n_e)
    (S : Matrix (Fin n_z) (Fin n_x) ℝ) (lamS : Fin n_z → ℝ)
    (lamA : Fin n_i → ℝ) (etaF : Fin n_e → ℝ) : Prop :=
  (∀ i, 0 ≤ lamA i) ∧
    P.cost - Sᵀ *ᵥ lamS + P.ineqMatᵀ *ᵥ lamA + P.eqMatᵀ *ᵥ etaF = 0

lemma paramCostDualFeasible_def {n_x n_i n_e n_z : ℕ} (P : LinearProgram n_x n_i n_e)
    (S : Matrix (Fin n_z) (Fin n_x) ℝ) (lamS : Fin n_z → ℝ)
    (lamA : Fin n_i → ℝ) (etaF : Fin n_e → ℝ) :
    paramCostDualFeasible P S lamS lamA etaF =
      ((∀ i, 0 ≤ lamA i) ∧
        P.cost - Sᵀ *ᵥ lamS + P.ineqMatᵀ *ᵥ lamA + P.eqMatᵀ *ᵥ etaF = 0) :=
  rfl

@[simp, grind =]
lemma paramCostDualFeasible_iff {n_x n_i n_e n_z : ℕ} {P : LinearProgram n_x n_i n_e}
    {S : Matrix (Fin n_z) (Fin n_x) ℝ} {lamS : Fin n_z → ℝ}
    {lamA : Fin n_i → ℝ} {etaF : Fin n_e → ℝ} :
    paramCostDualFeasible P S lamS lamA etaF ↔
      (∀ i, 0 ≤ lamA i) ∧
        P.cost - Sᵀ *ᵥ lamS + P.ineqMatᵀ *ᵥ lamA + P.eqMatᵀ *ᵥ etaF = 0 :=
  Iff.rfl

end DualityAndCostCut

/-! ### 3. ORACLE Step Transition, MGA Weighting Schemes, and Missed-Design Problem -/

section OracleAlgorithm

/-- One refinement iteration of the ORACLE algorithm on target region `Z` in `PiLp p`:
1. `zO` maximizes $\mathrm{dist}(\cdot, \mathcal{I})$ over `st.outerSet` with `tol < st.gap`;
2. `zF` is a closest feasible point in `Z` to `zO`;
3. `st'.innerPts = insert zF st.innerPts`;
4. `Z ⊆ st'.outerSet ⊆ st.outerSet`, and when `zO ∉ Z`, `st'.outerSet` satisfies the dual
   norm-bounded separating cut $\mu^\top (z - z_F) \le 0$ with $\|\mu\|_q \le 1$ and
   $\mu^\top (z_{\mathcal{O}} - z_F) = \mathrm{dist}(z_{\mathcal{O}}, z_F)$. -/
def IsOracleStep {n_z : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (Z : Set (PiLp p (fun _ : Fin n_z ↦ ℝ))) (tol : ℝ)
    (st st' : OracleIterate (n_z := n_z) p)
    (zO zF : PiLp p (fun _ : Fin n_z ↦ ℝ)) : Prop :=
  tol < st.gap ∧
    zO ∈ st.outerSet ∧
    Metric.infDist zO st.innerSet = st.gap ∧
    zF ∈ Z ∧
    (∀ z ∈ Z, dist zO zF ≤ dist zO z) ∧
    st'.innerPts = insert zF st.innerPts ∧
    Z ⊆ st'.outerSet ∧
    st'.outerSet ⊆ st.outerSet ∧
    (zO ∈ Z → st'.outerSet = st.outerSet) ∧
    (zO ∉ Z → ∃ mu : PiLp q (fun _ : Fin n_z ↦ ℝ),
      ‖mu‖ ≤ 1 ∧
      (∀ z ∈ Z, ∑ j, mu j * z j ≤ ∑ j, mu j * zF j) ∧
      ∑ j, mu j * (zO j - zF j) = dist zO zF ∧
      st'.outerSet ⊆ st.outerSet ∩ {z | ∑ j, mu j * (z j - zF j) ≤ 0})

lemma isOracleStep_def {n_z : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (Z : Set (PiLp p (fun _ : Fin n_z ↦ ℝ))) (tol : ℝ)
    (st st' : OracleIterate (n_z := n_z) p) (zO zF : PiLp p (fun _ : Fin n_z ↦ ℝ)) :
    IsOracleStep (q := q) Z tol st st' zO zF =
      (tol < st.gap ∧
        zO ∈ st.outerSet ∧
        Metric.infDist zO st.innerSet = st.gap ∧
        zF ∈ Z ∧
        (∀ z ∈ Z, dist zO zF ≤ dist zO z) ∧
        st'.innerPts = insert zF st.innerPts ∧
        Z ⊆ st'.outerSet ∧
        st'.outerSet ⊆ st.outerSet ∧
        (zO ∈ Z → st'.outerSet = st.outerSet) ∧
        (zO ∉ Z → ∃ mu : PiLp q (fun _ : Fin n_z ↦ ℝ),
          ‖mu‖ ≤ 1 ∧
          (∀ z ∈ Z, ∑ j, mu j * z j ≤ ∑ j, mu j * zF j) ∧
          ∑ j, mu j * (zO j - zF j) = dist zO zF ∧
          st'.outerSet ⊆ st.outerSet ∩ {z | ∑ j, mu j * (z j - zF j) ≤ 0})) :=
  rfl

@[simp, grind =]
lemma isOracleStep_iff {n_z : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    {Z : Set (PiLp p (fun _ : Fin n_z ↦ ℝ))} {tol : ℝ}
    {st st' : OracleIterate (n_z := n_z) p} {zO zF : PiLp p (fun _ : Fin n_z ↦ ℝ)} :
    IsOracleStep (q := q) Z tol st st' zO zF ↔
      tol < st.gap ∧
        zO ∈ st.outerSet ∧
        Metric.infDist zO st.innerSet = st.gap ∧
        zF ∈ Z ∧
        (∀ z ∈ Z, dist zO zF ≤ dist zO z) ∧
        st'.innerPts = insert zF st.innerPts ∧
        Z ⊆ st'.outerSet ∧
        st'.outerSet ⊆ st.outerSet ∧
        (zO ∈ Z → st'.outerSet = st.outerSet) ∧
        (zO ∉ Z → ∃ mu : PiLp q (fun _ : Fin n_z ↦ ℝ),
          ‖mu‖ ≤ 1 ∧
          (∀ z ∈ Z, ∑ j, mu j * z j ≤ ∑ j, mu j * zF j) ∧
          ∑ j, mu j * (zO j - zF j) = dist zO zF ∧
          st'.outerSet ⊆ st.outerSet ∩ {z | ∑ j, mu j * (z j - zF j) ≤ 0}) :=
  Iff.rfl

namespace IsOracleStep

variable {n_z : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
  {Z : Set (PiLp p (fun _ : Fin n_z ↦ ℝ))} {tol : ℝ}
  {st st' : OracleIterate (n_z := n_z) p} {zO zF : PiLp p (fun _ : Fin n_z ↦ ℝ)}

theorem tol_lt (h : IsOracleStep (q := q) Z tol st st' zO zF) : tol < st.gap := h.1
theorem zO_mem (h : IsOracleStep (q := q) Z tol st st' zO zF) : zO ∈ st.outerSet := h.2.1
theorem infDist_eq (h : IsOracleStep (q := q) Z tol st st' zO zF) :
    Metric.infDist zO st.innerSet = st.gap := h.2.2.1
theorem zF_mem (h : IsOracleStep (q := q) Z tol st st' zO zF) : zF ∈ Z := h.2.2.2.1
theorem dist_le (h : IsOracleStep (q := q) Z tol st st' zO zF) {z : PiLp p (fun _ : Fin n_z ↦ ℝ)}
    (hz : z ∈ Z) : dist zO zF ≤ dist zO z := h.2.2.2.2.1 z hz
theorem innerPts_eq (h : IsOracleStep (q := q) Z tol st st' zO zF) :
    st'.innerPts = insert zF st.innerPts := h.2.2.2.2.2.1
theorem target_subset (h : IsOracleStep (q := q) Z tol st st' zO zF) :
    Z ⊆ st'.outerSet := h.2.2.2.2.2.2.1
theorem outerSet_subset (h : IsOracleStep (q := q) Z tol st st' zO zF) :
    st'.outerSet ⊆ st.outerSet := h.2.2.2.2.2.2.2.1
theorem outerSet_eq_of_mem (h : IsOracleStep (q := q) Z tol st st' zO zF) (hzO : zO ∈ Z) :
    st'.outerSet = st.outerSet := h.2.2.2.2.2.2.2.2.1 hzO
theorem exists_dualCut_of_notMem (h : IsOracleStep (q := q) Z tol st st' zO zF) (hzO : zO ∉ Z) :
    ∃ mu : PiLp q (fun _ : Fin n_z ↦ ℝ),
      ‖mu‖ ≤ 1 ∧
      (∀ z ∈ Z, ∑ j, mu j * z j ≤ ∑ j, mu j * zF j) ∧
      ∑ j, mu j * (zO j - zF j) = dist zO zF ∧
      st'.outerSet ⊆ st.outerSet ∩ {z | ∑ j, mu j * (z j - zF j) ≤ 0} :=
  h.2.2.2.2.2.2.2.2.2 hzO

end IsOracleStep

/-- Element-wise nonzero indicator vector $\mathbf{1}_e(z)$ used in Hop-Skip-Jump (HSJ). -/
noncomputable def hsjIndicator {n_z : ℕ} (z : Fin n_z → ℝ) : Fin n_z → ℝ :=
  fun j ↦ @ite ℝ (z j ≠ 0) (Classical.propDecidable _) 1 0

lemma hsjIndicator_def {n_z : ℕ} (z : Fin n_z → ℝ) :
    hsjIndicator z = fun j ↦ @ite ℝ (z j ≠ 0) (Classical.propDecidable _) 1 0 :=
  rfl

@[simp, grind =]
lemma hsjIndicator_apply {n_z : ℕ} (z : Fin n_z → ℝ) (j : Fin n_z) :
    hsjIndicator z j = @ite ℝ (z j ≠ 0) (Classical.propDecidable _) 1 0 :=
  rfl

/-- Sequential HSJ weight vector at step $k$: $w_0 = \mathbf{1}_e(z_0)$ and
$w_{k+1} = w_k + \mathbf{1}_e(z_{k+1})$. -/
noncomputable def hsjWeights {n_z : ℕ} (zSeq : ℕ → Fin n_z → ℝ) : ℕ → Fin n_z → ℝ
  | 0 => hsjIndicator (zSeq 0)
  | k + 1 => hsjWeights zSeq k + hsjIndicator (zSeq (k + 1))

@[simp]
lemma hsjWeights_zero {n_z : ℕ} (zSeq : ℕ → Fin n_z → ℝ) :
    hsjWeights zSeq 0 = hsjIndicator (zSeq 0) :=
  rfl

@[simp]
lemma hsjWeights_succ {n_z : ℕ} (zSeq : ℕ → Fin n_z → ℝ) (k : ℕ) :
    hsjWeights zSeq (k + 1) = hsjWeights zSeq k + hsjIndicator (zSeq (k + 1)) :=
  rfl

/-- Sequential HSJ-rel weight vector normalized coordinatewise by `zMax`:
$w_0 = z_0 / z^{\max}$ and $w_{k+1} = w_k + z_{k+1} / z^{\max}$. -/
noncomputable def hsjRelWeights {n_z : ℕ} (zMax : Fin n_z → ℝ) (zSeq : ℕ → Fin n_z → ℝ) :
    ℕ → Fin n_z → ℝ
  | 0 => fun j ↦ zSeq 0 j / zMax j
  | k + 1 => hsjRelWeights zMax zSeq k + fun j ↦ zSeq (k + 1) j / zMax j

@[simp]
lemma hsjRelWeights_zero {n_z : ℕ} (zMax : Fin n_z → ℝ) (zSeq : ℕ → Fin n_z → ℝ) :
    hsjRelWeights zMax zSeq 0 = fun j ↦ zSeq 0 j / zMax j :=
  rfl

@[simp]
lemma hsjRelWeights_succ {n_z : ℕ} (zMax : Fin n_z → ℝ) (zSeq : ℕ → Fin n_z → ℝ) (k : ℕ) :
    hsjRelWeights zMax zSeq (k + 1) =
      hsjRelWeights zMax zSeq k + fun j ↦ zSeq (k + 1) j / zMax j :=
  rfl

/-- Feasibility predicate for the furthest missed design optimization problem:
$\delta \le d(z_{\mathcal{O}} - z_{\mathrm{MGA}, i})$ for all $i$, with $z_{\mathcal{O}} \in
\mathcal{O}$. -/
def MostDistantFeasible {n_z m : ℕ} (d : (Fin n_z → ℝ) → ℝ) (zMGA : Fin m → (Fin n_z → ℝ))
    (O : Set (Fin n_z → ℝ)) (zO : Fin n_z → ℝ) (δ : ℝ) : Prop :=
  zO ∈ O ∧ ∀ i, δ ≤ d (zO - zMGA i)

lemma mostDistantFeasible_def {n_z m : ℕ} (d : (Fin n_z → ℝ) → ℝ) (zMGA : Fin m → (Fin n_z → ℝ))
    (O : Set (Fin n_z → ℝ)) (zO : Fin n_z → ℝ) (δ : ℝ) :
    MostDistantFeasible d zMGA O zO δ = (zO ∈ O ∧ ∀ i, δ ≤ d (zO - zMGA i)) :=
  rfl

@[simp, grind =]
lemma mostDistantFeasible_iff {n_z m : ℕ} {d : (Fin n_z → ℝ) → ℝ}
    {zMGA : Fin m → (Fin n_z → ℝ)} {O : Set (Fin n_z → ℝ)} {zO : Fin n_z → ℝ} {δ : ℝ} :
    MostDistantFeasible d zMGA O zO δ ↔ zO ∈ O ∧ ∀ i, δ ≤ d (zO - zMGA i) :=
  Iff.rfl

/-- Pointwise minimum distance from `zO` to a finite point cloud `zMGA`. -/
noncomputable def mostDistantValue {n_z m : ℕ} (d : (Fin n_z → ℝ) → ℝ)
    (zMGA : Fin m → (Fin n_z → ℝ)) (zO : Fin n_z → ℝ) : ℝ :=
  sInf (Set.range fun i ↦ d (zO - zMGA i))

lemma mostDistantValue_def {n_z m : ℕ} (d : (Fin n_z → ℝ) → ℝ)
    (zMGA : Fin m → (Fin n_z → ℝ)) (zO : Fin n_z → ℝ) :
    mostDistantValue d zMGA zO = sInf (Set.range fun i ↦ d (zO - zMGA i)) :=
  rfl

end OracleAlgorithm

end Papers.arxiv_2509_26452
