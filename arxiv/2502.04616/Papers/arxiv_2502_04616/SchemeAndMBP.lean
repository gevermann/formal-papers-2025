module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hongfei Fu, Rihui Lan,
   Shusen Xie, "Energy Dissipation Law and Maximum Bound Principle-Preserving Linear BDF2
   Schemes with Variable Steps for the Allen–Cahn Equation", arXiv:2502.04616,
   https://arxiv.org/abs/2502.04616, DOI: https://doi.org/10.1007/s10915-025-03077-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04616.DiscreteOperators
public import Papers.arxiv_2502_04616.AuxCutoff

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Variable-Step BDF2-sESAV Schemes and Discrete Maximum Bound Principle

This module formalizes the exponential scalar auxiliary variable factor $g_h$, the BDF1 predictor
\eqref{sch:2_3}, the BDF2-sESAV-I, BDF2-sESAV-II, and BDF2-sESAV-III schemes (\eqref{sch:2_1},
Remark \ref{def:other_S}), unique solvability via \eqref{sch:2_4}, the discrete MBP for the BDF1
predictor (Lemma \ref{lem:MBP_BDF1}), the discrete MBP for BDF2-sESAV-I (Theorem \ref{thm:MBP_2}),
the penalty bound (Remark \ref{rem:MBP}), and MBP extensions to BDF2-sESAV-II/III (Remark
\ref{rem:MBP0}) and general 2D/3D Neumann operators (Remark \ref{rem:Neumann_3D} and Section 3.1).

## Main declarations

- `discretePotentialEnergy`, `gDiscrete`.
- `IsBDF1PredictorStep`, `existsUnique_bdf1PredictorStep`, `bdf1_predictor_mbp`
  (\label{lem:MBP_BDF1}).
- `bdf2sESAV1Op`, `IsBDF2sESAV1AtStep`, `IsBDF2sESAV1Solution`, `bdf2sESAV1_linear_eq`,
  `existsUnique_bdf2sESAV1Step`.
- `IsBDF2sESAV2AtStep`, `IsBDF2sESAV2Solution`, `IsBDF2sESAV3AtStep`, `IsBDF2sESAV3Solution`,
  `existsUnique_bdf2sESAV2Step`, `existsUnique_bdf2sESAV3Step` (\label{def:other_S}).
- `bdf2_sESAV1_recombined_phi_eq`, `bdf2_sESAV1_recombined_psi_eq`, `bdf2_sESAV1_mbp`
  (\label{thm:MBP_2}), `mbpPenaltyTerm`, `bdf2_sESAV1_penalty_bound` (\label{rem:MBP}).
- `bdf2_sESAV2_mbp`, `bdf2_sESAV3_mbp` (\label{rem:MBP0}), `abstract_bdf2_mbp_step`.

## Source correspondence

- `Linear_BDF2_sESAV.AllenCahn.tex:313-394, 531-697`.
-/

public section

namespace Papers.arxiv_2502_04616

open scoped BigOperators Matrix

/-! ### 1. Discrete Potential Energy and Exponential SAV Factor $g_h$ -/

section SAVHelpers

/-- Discrete nonlinear potential energy $E_{1h}[v] = \langle F(v), 1 \rangle$. -/
noncomputable def discretePotentialEnergy (h : ℝ) {M : ℕ} [NeZero M] (F : ℝ → ℝ)
    (v : GridFunc M) : ℝ :=
  discreteInner h (F ∘ v) (fun _ ↦ 1)

theorem discretePotentialEnergy_def (h : ℝ) {M : ℕ} [NeZero M] (F : ℝ → ℝ) (v : GridFunc M) :
    discretePotentialEnergy h F v = discreteInner h (F ∘ v) (fun _ ↦ 1) := by rfl

@[simp]
theorem discretePotentialEnergy_apply (h : ℝ) {M : ℕ} [NeZero M] (F : ℝ → ℝ) (v : GridFunc M) :
    discretePotentialEnergy h F v = h ^ 2 * ∑ p : ZMod M × ZMod M, F (v p) := by
  simp only [discretePotentialEnergy_def, discreteInner_def, Function.comp_apply, mul_one]

/-- Exponential scalar auxiliary variable ratio
$g_h(v, w) = \exp(w) / \exp(E_{1h}[v])$. -/
noncomputable def gDiscrete (h : ℝ) {M : ℕ} [NeZero M] (F : ℝ → ℝ) (v : GridFunc M)
    (r : ℝ) : ℝ :=
  Real.exp r / Real.exp (discretePotentialEnergy h F v)

theorem gDiscrete_def (h : ℝ) {M : ℕ} [NeZero M] (F : ℝ → ℝ) (v : GridFunc M) (r : ℝ) :
    gDiscrete h F v r = Real.exp r / Real.exp (discretePotentialEnergy h F v) := by rfl

theorem gDiscrete_pos (h : ℝ) {M : ℕ} [NeZero M] (F : ℝ → ℝ) (v : GridFunc M) (r : ℝ) :
    0 < gDiscrete h F v r := by
  rw [gDiscrete_def]; exact div_pos (Real.exp_pos _) (Real.exp_pos _)

theorem gDiscrete_eq_one_of_eq (h : ℝ) {M : ℕ} [NeZero M] (F : ℝ → ℝ) (v : GridFunc M) :
    gDiscrete h F v (discretePotentialEnergy h F v) = 1 := by
  rw [gDiscrete_def, div_self (Real.exp_pos _).ne']

end SAVHelpers

/-! ### 2. Numerical Scheme Definitions and Unique Solvability -/

section SchemeDefs

/-- First-order stabilized BDF1 predictor step \eqref{sch:2_3}:
$\frac{\hat{\phi}^n - \phi^{n-1}}{\tau_n} =
\varepsilon^2 \Delta_h \hat{\phi}^n + f(\phi^{n-1}) - \kappa (\hat{\phi}^n - \phi^{n-1})$. -/
def IsBDF1PredictorStep (M : ℕ) [NeZero M] (h ε κ : ℝ) (f : ℝ → ℝ) (τn : ℝ)
    (ϕPrev ϕHat : GridFunc M) : Prop :=
  (1 / τn) • (ϕHat - ϕPrev) =
    ε ^ 2 • (discreteLaplacian2D M h *ᵥ ϕHat) + (f ∘ ϕPrev) - κ • (ϕHat - ϕPrev)

theorem isBDF1PredictorStep_def (M : ℕ) [NeZero M] (h ε κ : ℝ) (f : ℝ → ℝ) (τn : ℝ)
    (ϕPrev ϕHat : GridFunc M) :
    IsBDF1PredictorStep M h ε κ f τn ϕPrev ϕHat =
      ((1 / τn) • (ϕHat - ϕPrev) =
        ε ^ 2 • (discreteLaplacian2D M h *ᵥ ϕHat) + (f ∘ ϕPrev) - κ • (ϕHat - ϕPrev)) := by rfl

theorem bdf1PredictorStep_linear_iff (M : ℕ) [NeZero M] (h ε κ : ℝ) (f : ℝ → ℝ) (τn : ℝ)
    (ϕPrev ϕHat : GridFunc M) :
    IsBDF1PredictorStep M h ε κ f τn ϕPrev ϕHat ↔
      ((1 / τn + κ) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
        ε ^ 2 • discreteLaplacian2D M h) *ᵥ ϕHat =
          (1 / τn) • ϕPrev + (f ∘ ϕPrev + κ • ϕPrev) := by
  rw [isBDF1PredictorStep_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  constructor <;> intro heq <;> ext p <;> have hp := congrFun heq p <;>
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply] at hp ⊢ <;>
    linarith

/-- Unique solvability of the linear BDF1 predictor step \eqref{sch:2_3}. -/
theorem existsUnique_bdf1PredictorStep (M : ℕ) [NeZero M] (h ε : ℝ) {κ τn : ℝ}
    (hκ : 0 ≤ κ) (hτn : 0 < τn) (f : ℝ → ℝ) (ϕPrev : GridFunc M) :
    ∃! ϕHat : GridFunc M, IsBDF1PredictorStep M h ε κ f τn ϕPrev ϕHat := by
  simp_rw [bdf1PredictorStep_linear_iff]
  exact existsUnique_sub_laplacian_mulVec M (by positivity) ε h _

/-- Linear operator matrix $\mathcal{G}_h^n = (b^{(n)}_0 + \kappa) I - \varepsilon^2 \Delta_h$
appearing in \eqref{sch:2_4} and \eqref{MBP:f1}--\eqref{MBP:f2}. -/
noncomputable def bdf2sESAV1Op (P : TemporalPartition) (ε h κ : ℝ) (M : ℕ) [NeZero M]
    (n : ℕ) : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ :=
  (P.bdf2Kernel n 0 + κ) • 1 - ε ^ 2 • discreteLaplacian2D M h

theorem bdf2sESAV1Op_def (P : TemporalPartition) (ε h κ : ℝ) (M : ℕ) [NeZero M] (n : ℕ) :
    bdf2sESAV1Op P ε h κ M n =
      (P.bdf2Kernel n 0 + κ) • 1 - ε ^ 2 • discreteLaplacian2D M h := by rfl

@[simp]
theorem bdf2sESAV1Op_apply (P : TemporalPartition) (ε h κ : ℝ) (M : ℕ) [NeZero M]
    (n : ℕ) (p q : ZMod M × ZMod M) :
    bdf2sESAV1Op P ε h κ M n p q =
      (if p = q then P.bdf2Kernel n 0 + κ else 0) -
        ε ^ 2 * discreteLaplacian2D M h p q := by
  simp [bdf2sESAV1Op_def, Matrix.one_apply]

theorem bdf2sESAV1Op_eq_recombined (P : TemporalPartition) (ε h κ η : ℝ) (M : ℕ) [NeZero M]
    (n : ℕ) :
    bdf2sESAV1Op P ε h κ M n =
      (P.recombinedKernel η n 0 + κ) • 1 - ε ^ 2 • discreteLaplacian2D M h := by
  rw [bdf2sESAV1Op_def, P.recombinedKernel_zero]

/-- Positive definiteness of $\mathcal{G}_h^n$ for $n \ge 1$ and $\kappa \ge 0$. -/
theorem bdf2sESAV1Op_posDef (P : TemporalPartition) (ε h : ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (M : ℕ) [NeZero M] {n : ℕ} (hn : 1 ≤ n) :
    (bdf2sESAV1Op P ε h κ M n).PosDef := by
  rw [bdf2sESAV1Op_def]
  exact posDef_sub_laplacian M (add_pos_of_pos_of_nonneg (P.bdf2Kernel_zero_pos hn) hκ) ε h

/-- Single-step predicate at time level $n$ for the variable-step BDF2-sESAV-I scheme
\eqref{sch:2_1} together with its BDF1 predictor \eqref{sch:2_3}. -/
def IsBDF2sESAV1AtStep (P : TemporalPartition) (ε h κ : ℝ) (F f V : ℝ → ℝ)
    {M : ℕ} [NeZero M] (n : ℕ) (ϕ ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ) : Prop :=
  IsBDF1PredictorStep M h ε κ f (P.τ n) (ϕ (n - 1)) (ϕHat n) ∧
  bdf2Diff P ϕ n =
    ε ^ 2 • (discreteLaplacian2D M h *ᵥ ϕ n) +
      V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n) -
      κ • (ϕ n - V (gDiscrete h F (ϕHat n) (R (n - 1))) • ϕHat n) ∧
  (R n - R (n - 1)) / P.τ n =
    -discreteInner h
      (V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n) -
        κ • (ϕ n - V (gDiscrete h F (ϕHat n) (R (n - 1))) • ϕHat n))
      ((1 / P.τ n) • (ϕ n - ϕ (n - 1)))

theorem isBDF2sESAV1AtStep_def (P : TemporalPartition) (ε h κ : ℝ) (F f V : ℝ → ℝ)
    {M : ℕ} [NeZero M] (n : ℕ) (ϕ ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ) :
    IsBDF2sESAV1AtStep P ε h κ F f V n ϕ ϕHat R =
      (IsBDF1PredictorStep M h ε κ f (P.τ n) (ϕ (n - 1)) (ϕHat n) ∧
      bdf2Diff P ϕ n =
        ε ^ 2 • (discreteLaplacian2D M h *ᵥ ϕ n) +
          V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n) -
          κ • (ϕ n - V (gDiscrete h F (ϕHat n) (R (n - 1))) • ϕHat n) ∧
      (R n - R (n - 1)) / P.τ n =
        -discreteInner h
          (V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n) -
            κ • (ϕ n - V (gDiscrete h F (ϕHat n) (R (n - 1))) • ϕHat n))
          ((1 / P.τ n) • (ϕ n - ϕ (n - 1)))) := by rfl

/-- Trajectory solution predicate for the BDF2-sESAV-I scheme \eqref{sch:2_1} on $1 \le n \le N$
with initial condition $R^0 = E_{1h}[\phi^0]$. -/
def IsBDF2sESAV1Solution (P : TemporalPartition) (ε h κ : ℝ) (F f V : ℝ → ℝ)
    {M : ℕ} [NeZero M] (N : ℕ) (ϕ ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ) : Prop :=
  R 0 = discretePotentialEnergy h F (ϕ 0) ∧
  ∀ n, 1 ≤ n → n ≤ N → IsBDF2sESAV1AtStep P ε h κ F f V n ϕ ϕHat R

theorem isBDF2sESAV1Solution_def (P : TemporalPartition) (ε h κ : ℝ) (F f V : ℝ → ℝ)
    {M : ℕ} [NeZero M] (N : ℕ) (ϕ ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ) :
    IsBDF2sESAV1Solution P ε h κ F f V N ϕ ϕHat R =
      (R 0 = discretePotentialEnergy h F (ϕ 0) ∧
      ∀ n, 1 ≤ n → n ≤ N → IsBDF2sESAV1AtStep P ε h κ F f V n ϕ ϕHat R) := by rfl

private lemma bdf2Diff_split_curr {M : ℕ} (P : TemporalPartition) (w : ℕ → GridFunc M)
    {n : ℕ} (hn : 1 ≤ n) :
    bdf2Diff P w n =
      P.bdf2Kernel n 0 • w n - P.bdf2Kernel n 0 • w (n - 1) +
        ∑ k ∈ Finset.Icc 1 (n - 1), P.bdf2Kernel n (n - k) • nablaTau w k := by
  rw [bdf2Diff_def]
  have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp; omega), Nat.sub_self, nablaTau_apply, smul_sub,
    add_comm]

/-- Equivalent linear matrix formulation \eqref{sch:2_4} of the BDF2-sESAV-I $\phi^n$-equation. -/
theorem bdf2sESAV1_linear_eq {P : TemporalPartition} {ε h κ : ℝ} {F f V : ℝ → ℝ}
    {M : ℕ} [NeZero M] {n : ℕ} (hn : 1 ≤ n) {ϕ ϕHat : ℕ → GridFunc M} {R : ℕ → ℝ}
    (hstep : bdf2Diff P ϕ n =
      ε ^ 2 • (discreteLaplacian2D M h *ᵥ ϕ n) +
        V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n) -
        κ • (ϕ n - V (gDiscrete h F (ϕHat n) (R (n - 1))) • ϕHat n)) :
    bdf2sESAV1Op P ε h κ M n *ᵥ ϕ n =
      P.bdf2Kernel n 0 • ϕ (n - 1) -
        (∑ k ∈ Finset.Icc 1 (n - 1), P.bdf2Kernel n (n - k) • nablaTau ϕ k) +
        V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n + κ • ϕHat n) := by
  rw [bdf2sESAV1Op_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  rw [bdf2Diff_split_curr P ϕ hn] at hstep
  ext p
  have hp := congrFun hstep p
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hp ⊢
  linarith

private lemma bdf2sESAV1_linear_iff {P : TemporalPartition} {ε h κ : ℝ} {F f V : ℝ → ℝ}
    {M : ℕ} [NeZero M] {n : ℕ} (hn : 1 ≤ n) (ϕ ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ) :
    bdf2Diff P ϕ n =
        ε ^ 2 • (discreteLaplacian2D M h *ᵥ ϕ n) +
          V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n) -
          κ • (ϕ n - V (gDiscrete h F (ϕHat n) (R (n - 1))) • ϕHat n) ↔
      bdf2sESAV1Op P ε h κ M n *ᵥ ϕ n =
        P.bdf2Kernel n 0 • ϕ (n - 1) -
          (∑ k ∈ Finset.Icc 1 (n - 1), P.bdf2Kernel n (n - k) • nablaTau ϕ k) +
          V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n + κ • ϕHat n) := by
  constructor
  · exact bdf2sESAV1_linear_eq hn
  · intro heq
    rw [bdf2sESAV1Op_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec] at heq
    rw [bdf2Diff_split_curr P ϕ hn]
    ext p
    have hp := congrFun heq p
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hp ⊢
    linarith

/-- Unique solvability of the linear step $(\hat{\phi}^n, \phi^n, R^n)$ in BDF2-sESAV-I
\eqref{sch:2_1} given previous steps $\phi^k$ ($k < n$) and $R^{n-1}$. -/
theorem existsUnique_bdf2sESAV1Step (P : TemporalPartition) (ε h : ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (F f V : ℝ → ℝ) {M : ℕ} [NeZero M] {n : ℕ} (hn : 1 ≤ n)
    (ϕPrev : ℕ → GridFunc M) (rPrev : ℝ) :
    ∃! sol : GridFunc M × GridFunc M × ℝ,
      let ϕ := Function.update ϕPrev n sol.2.1
      let ϕHat : ℕ → GridFunc M := fun k ↦ if k = n then sol.1 else 0
      let R : ℕ → ℝ := Function.update (fun _ ↦ rPrev) n sol.2.2
      IsBDF1PredictorStep M h ε κ f (P.τ n) (ϕPrev (n - 1)) sol.1 ∧
      bdf2sESAV1Op P ε h κ M n *ᵥ sol.2.1 =
        P.bdf2Kernel n 0 • ϕPrev (n - 1) -
          (∑ k ∈ Finset.Icc 1 (n - 1), P.bdf2Kernel n (n - k) • nablaTau ϕPrev k) +
          V (gDiscrete h F sol.1 rPrev) • (f ∘ sol.1 + κ • sol.1) ∧
      (sol.2.2 - rPrev) / P.τ n =
        -discreteInner h
          (V (gDiscrete h F sol.1 rPrev) • (f ∘ sol.1) -
            κ • (sol.2.1 - V (gDiscrete h F sol.1 rPrev) • sol.1))
          ((1 / P.τ n) • (sol.2.1 - ϕPrev (n - 1))) ∧
      IsBDF2sESAV1AtStep P ε h κ F f V n ϕ ϕHat R := by
  obtain ⟨ϕHatN, hpred, hpred_uniq⟩ :=
    existsUnique_bdf1PredictorStep M h ε hκ (P.τ_pos n hn) f (ϕPrev (n - 1))
  let rhs : GridFunc M :=
    P.bdf2Kernel n 0 • ϕPrev (n - 1) -
      (∑ k ∈ Finset.Icc 1 (n - 1), P.bdf2Kernel n (n - k) • nablaTau ϕPrev k) +
      V (gDiscrete h F ϕHatN rPrev) • (f ∘ ϕHatN + κ • ϕHatN)
  obtain ⟨ϕN, hlin, hlin_uniq⟩ :=
    existsUnique_sub_laplacian_mulVec M (add_pos_of_pos_of_nonneg (P.bdf2Kernel_zero_pos hn) hκ)
      ε h rhs
  let rhsR : ℝ :=
    -discreteInner h
      (V (gDiscrete h F ϕHatN rPrev) • (f ∘ ϕHatN) -
        κ • (ϕN - V (gDiscrete h F ϕHatN rPrev) • ϕHatN))
      ((1 / P.τ n) • (ϕN - ϕPrev (n - 1)))
  let rN : ℝ := rPrev + P.τ n * rhsR
  have hτn : P.τ n ≠ 0 := (P.τ_pos n hn).ne'
  have hne : n - 1 ≠ n := by omega
  have hupdate_prev : Function.update ϕPrev n ϕN (n - 1) = ϕPrev (n - 1) :=
    Function.update_of_ne hne ϕN ϕPrev
  have hupdate_sum :
      ∑ k ∈ Finset.Icc 1 (n - 1), P.bdf2Kernel n (n - k) • nablaTau (Function.update ϕPrev n ϕN) k =
        ∑ k ∈ Finset.Icc 1 (n - 1), P.bdf2Kernel n (n - k) • nablaTau ϕPrev k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
    have hkne1 : k ≠ n := by omega
    have hkne2 : k - 1 ≠ n := by omega
    have h1 : Function.update ϕPrev n ϕN k = ϕPrev k := Function.update_of_ne hkne1 ϕN ϕPrev
    have h2 : Function.update ϕPrev n ϕN (k - 1) = ϕPrev (k - 1) :=
      Function.update_of_ne hkne2 ϕN ϕPrev
    rw [nablaTau_apply, h1, h2, nablaTau_apply]
  have hr_prev : Function.update (fun _ : ℕ ↦ rPrev) n rN (n - 1) = rPrev := by
    simp [hne]
  have hr_eq : (rN - rPrev) / P.τ n = rhsR := by dsimp [rN]; field_simp [hτn]; ring
  refine ⟨⟨ϕHatN, ϕN, rN⟩, ?_, ?_⟩
  · refine ⟨hpred, hlin, hr_eq, ?_⟩
    rw [isBDF2sESAV1AtStep_def]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Function.update_self, hupdate_prev, ↓reduceIte] using hpred
    · refine (bdf2sESAV1_linear_iff hn (Function.update ϕPrev n ϕN)
        (fun k ↦ if k = n then ϕHatN else 0) (Function.update (fun _ ↦ rPrev) n rN)).mpr ?_
      rw [bdf2sESAV1Op_def]
      simpa only [Function.update_self, hupdate_prev, hupdate_sum, hr_prev, ↓reduceIte] using hlin
    · simpa only [Function.update_self, hupdate_prev, hr_prev, ↓reduceIte] using hr_eq
  · rintro ⟨ϕHat', ϕ', r'⟩ ⟨hpred', hlin', hr', _⟩
    have h1 : ϕHat' = ϕHatN := hpred_uniq ϕHat' hpred'
    subst h1
    have h2 : ϕ' = ϕN := hlin_uniq ϕ' hlin'
    subst h2
    have h3 : r' = rN := by
      dsimp [rN, rhsR]
      rw [← hr']
      field_simp [hτn]
      ring
    subst h3
    rfl

/-- Single-step predicate at time level $n$ for the BDF2-sESAV-II scheme \eqref{sch:2_2_1}
with balanced stabilization $\kappa(\phi^n - \hat{\phi}^n)$ (Remark \ref{def:other_S}). -/
def IsBDF2sESAV2AtStep (P : TemporalPartition) (ε h κ : ℝ) (F f V : ℝ → ℝ)
    {M : ℕ} [NeZero M] (n : ℕ) (ϕ ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ) : Prop :=
  IsBDF1PredictorStep M h ε κ f (P.τ n) (ϕ (n - 1)) (ϕHat n) ∧
  bdf2Diff P ϕ n =
    ε ^ 2 • (discreteLaplacian2D M h *ᵥ ϕ n) +
      V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n) -
      κ • (ϕ n - ϕHat n) ∧
  (R n - R (n - 1)) / P.τ n =
    -discreteInner h
      (V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n) - κ • (ϕ n - ϕHat n))
      ((1 / P.τ n) • (ϕ n - ϕ (n - 1)))

theorem isBDF2sESAV2AtStep_def (P : TemporalPartition) (ε h κ : ℝ) (F f V : ℝ → ℝ)
    {M : ℕ} [NeZero M] (n : ℕ) (ϕ ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ) :
    IsBDF2sESAV2AtStep P ε h κ F f V n ϕ ϕHat R =
      (IsBDF1PredictorStep M h ε κ f (P.τ n) (ϕ (n - 1)) (ϕHat n) ∧
      bdf2Diff P ϕ n =
        ε ^ 2 • (discreteLaplacian2D M h *ᵥ ϕ n) +
          V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n) -
          κ • (ϕ n - ϕHat n) ∧
      (R n - R (n - 1)) / P.τ n =
        -discreteInner h
          (V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n) - κ • (ϕ n - ϕHat n))
          ((1 / P.τ n) • (ϕ n - ϕ (n - 1)))) := by rfl

/-- Trajectory solution predicate for the BDF2-sESAV-II scheme \eqref{sch:2_2_1}. -/
def IsBDF2sESAV2Solution (P : TemporalPartition) (ε h κ : ℝ) (F f V : ℝ → ℝ)
    {M : ℕ} [NeZero M] (N : ℕ) (ϕ ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ) : Prop :=
  R 0 = discretePotentialEnergy h F (ϕ 0) ∧
  ∀ n, 1 ≤ n → n ≤ N → IsBDF2sESAV2AtStep P ε h κ F f V n ϕ ϕHat R

theorem isBDF2sESAV2Solution_def (P : TemporalPartition) (ε h κ : ℝ) (F f V : ℝ → ℝ)
    {M : ℕ} [NeZero M] (N : ℕ) (ϕ ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ) :
    IsBDF2sESAV2Solution P ε h κ F f V N ϕ ϕHat R =
      (R 0 = discretePotentialEnergy h F (ϕ 0) ∧
      ∀ n, 1 ≤ n → n ≤ N → IsBDF2sESAV2AtStep P ε h κ F f V n ϕ ϕHat R) := by rfl

/-- Single-step predicate at time level $n$ for the BDF2-sESAV-III scheme \eqref{sch:2_3_1}
with stabilization $\kappa V(g_h(\hat{\phi}^n, R^{n-1})) (\phi^n - \hat{\phi}^n)$
(Remark \ref{def:other_S}). -/
def IsBDF2sESAV3AtStep (P : TemporalPartition) (ε h κ : ℝ) (F f V : ℝ → ℝ)
    {M : ℕ} [NeZero M] (n : ℕ) (ϕ ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ) : Prop :=
  IsBDF1PredictorStep M h ε κ f (P.τ n) (ϕ (n - 1)) (ϕHat n) ∧
  bdf2Diff P ϕ n =
    ε ^ 2 • (discreteLaplacian2D M h *ᵥ ϕ n) +
      V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n) -
      (κ * V (gDiscrete h F (ϕHat n) (R (n - 1)))) • (ϕ n - ϕHat n) ∧
  (R n - R (n - 1)) / P.τ n =
    -V (gDiscrete h F (ϕHat n) (R (n - 1))) *
      discreteInner h (f ∘ ϕHat n - κ • (ϕ n - ϕHat n))
        ((1 / P.τ n) • (ϕ n - ϕ (n - 1)))

theorem isBDF2sESAV3AtStep_def (P : TemporalPartition) (ε h κ : ℝ) (F f V : ℝ → ℝ)
    {M : ℕ} [NeZero M] (n : ℕ) (ϕ ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ) :
    IsBDF2sESAV3AtStep P ε h κ F f V n ϕ ϕHat R =
      (IsBDF1PredictorStep M h ε κ f (P.τ n) (ϕ (n - 1)) (ϕHat n) ∧
      bdf2Diff P ϕ n =
        ε ^ 2 • (discreteLaplacian2D M h *ᵥ ϕ n) +
          V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n) -
          (κ * V (gDiscrete h F (ϕHat n) (R (n - 1)))) • (ϕ n - ϕHat n) ∧
      (R n - R (n - 1)) / P.τ n =
        -V (gDiscrete h F (ϕHat n) (R (n - 1))) *
          discreteInner h (f ∘ ϕHat n - κ • (ϕ n - ϕHat n))
            ((1 / P.τ n) • (ϕ n - ϕ (n - 1)))) := by rfl

/-- Trajectory solution predicate for the BDF2-sESAV-III scheme \eqref{sch:2_3_1}. -/
def IsBDF2sESAV3Solution (P : TemporalPartition) (ε h κ : ℝ) (F f V : ℝ → ℝ)
    {M : ℕ} [NeZero M] (N : ℕ) (ϕ ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ) : Prop :=
  R 0 = discretePotentialEnergy h F (ϕ 0) ∧
  ∀ n, 1 ≤ n → n ≤ N → IsBDF2sESAV3AtStep P ε h κ F f V n ϕ ϕHat R

theorem isBDF2sESAV3Solution_def (P : TemporalPartition) (ε h κ : ℝ) (F f V : ℝ → ℝ)
    {M : ℕ} [NeZero M] (N : ℕ) (ϕ ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ) :
    IsBDF2sESAV3Solution P ε h κ F f V N ϕ ϕHat R =
      (R 0 = discretePotentialEnergy h F (ϕ 0) ∧
      ∀ n, 1 ≤ n → n ≤ N → IsBDF2sESAV3AtStep P ε h κ F f V n ϕ ϕHat R) := by rfl

/-- Unique solvability of a BDF2-sESAV-II step (Remark \ref{def:other_S}). -/
theorem existsUnique_bdf2sESAV2Step (P : TemporalPartition) (ε h : ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (F f V : ℝ → ℝ) {M : ℕ} [NeZero M] {n : ℕ} (hn : 1 ≤ n)
    (ϕPrev : ℕ → GridFunc M) (rPrev : ℝ) :
    ∃! sol : GridFunc M × GridFunc M × ℝ,
      IsBDF1PredictorStep M h ε κ f (P.τ n) (ϕPrev (n - 1)) sol.1 ∧
      bdf2sESAV1Op P ε h κ M n *ᵥ sol.2.1 =
        P.bdf2Kernel n 0 • ϕPrev (n - 1) -
          (∑ k ∈ Finset.Icc 1 (n - 1), P.bdf2Kernel n (n - k) • nablaTau ϕPrev k) +
          (V (gDiscrete h F sol.1 rPrev) • (f ∘ sol.1) + κ • sol.1) ∧
      (sol.2.2 - rPrev) / P.τ n =
        -discreteInner h
          (V (gDiscrete h F sol.1 rPrev) • (f ∘ sol.1) - κ • (sol.2.1 - sol.1))
          ((1 / P.τ n) • (sol.2.1 - ϕPrev (n - 1))) := by
  obtain ⟨ϕHatN, hpred, hpred_uniq⟩ :=
    existsUnique_bdf1PredictorStep M h ε hκ (P.τ_pos n hn) f (ϕPrev (n - 1))
  let rhs : GridFunc M :=
    P.bdf2Kernel n 0 • ϕPrev (n - 1) -
      (∑ k ∈ Finset.Icc 1 (n - 1), P.bdf2Kernel n (n - k) • nablaTau ϕPrev k) +
      (V (gDiscrete h F ϕHatN rPrev) • (f ∘ ϕHatN) + κ • ϕHatN)
  obtain ⟨ϕN, hlin, hlin_uniq⟩ :=
    existsUnique_sub_laplacian_mulVec M (add_pos_of_pos_of_nonneg (P.bdf2Kernel_zero_pos hn) hκ)
      ε h rhs
  let rhsR : ℝ :=
    -discreteInner h
      (V (gDiscrete h F ϕHatN rPrev) • (f ∘ ϕHatN) - κ • (ϕN - ϕHatN))
      ((1 / P.τ n) • (ϕN - ϕPrev (n - 1)))
  let rN : ℝ := rPrev + P.τ n * rhsR
  have hτn : P.τ n ≠ 0 := (P.τ_pos n hn).ne'
  refine ⟨⟨ϕHatN, ϕN, rN⟩, ⟨hpred, hlin, by dsimp [rN]; field_simp [hτn]; ring⟩, ?_⟩
  rintro ⟨ϕHat', ϕ', r'⟩ ⟨hpred', hlin', hr'⟩
  have h1 : ϕHat' = ϕHatN := hpred_uniq ϕHat' hpred'
  subst h1
  have h2 : ϕ' = ϕN := hlin_uniq ϕ' hlin'
  subst h2
  have h3 : r' = rN := by dsimp [rN, rhsR]; rw [← hr']; field_simp [hτn]; ring
  subst h3
  rfl

/-- Unique solvability of a BDF2-sESAV-III step under (**A2**) (Remark \ref{def:other_S}). -/
theorem existsUnique_bdf2sESAV3Step (P : TemporalPartition) (ε h : ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (F f : ℝ → ℝ) {V : ℝ → ℝ} (hV : AuxCutoffA2 V) {M : ℕ} [NeZero M] {n : ℕ} (hn : 1 ≤ n)
    (ϕPrev : ℕ → GridFunc M) (rPrev : ℝ) :
    ∃! sol : GridFunc M × GridFunc M × ℝ,
      let lam := V (gDiscrete h F sol.1 rPrev)
      IsBDF1PredictorStep M h ε κ f (P.τ n) (ϕPrev (n - 1)) sol.1 ∧
      bdf2sESAV1Op P ε h (κ * lam) M n *ᵥ sol.2.1 =
        P.bdf2Kernel n 0 • ϕPrev (n - 1) -
          (∑ k ∈ Finset.Icc 1 (n - 1), P.bdf2Kernel n (n - k) • nablaTau ϕPrev k) +
          lam • (f ∘ sol.1 + κ • sol.1) ∧
      (sol.2.2 - rPrev) / P.τ n =
        -lam * discreteInner h (f ∘ sol.1 - κ • (sol.2.1 - sol.1))
          ((1 / P.τ n) • (sol.2.1 - ϕPrev (n - 1))) := by
  obtain ⟨ϕHatN, hpred, hpred_uniq⟩ :=
    existsUnique_bdf1PredictorStep M h ε hκ (P.τ_pos n hn) f (ϕPrev (n - 1))
  let lam0 : ℝ := V (gDiscrete h F ϕHatN rPrev)
  have hlam0_nn : 0 ≤ κ * lam0 := mul_nonneg hκ (hV.nonneg _)
  let rhs : GridFunc M :=
    P.bdf2Kernel n 0 • ϕPrev (n - 1) -
      (∑ k ∈ Finset.Icc 1 (n - 1), P.bdf2Kernel n (n - k) • nablaTau ϕPrev k) +
      lam0 • (f ∘ ϕHatN + κ • ϕHatN)
  obtain ⟨ϕN, hlin, hlin_uniq⟩ :=
    existsUnique_sub_laplacian_mulVec M
      (add_pos_of_pos_of_nonneg (P.bdf2Kernel_zero_pos hn) hlam0_nn) ε h rhs
  let rhsR : ℝ :=
    -lam0 * discreteInner h (f ∘ ϕHatN - κ • (ϕN - ϕHatN))
      ((1 / P.τ n) • (ϕN - ϕPrev (n - 1)))
  let rN : ℝ := rPrev + P.τ n * rhsR
  have hτn : P.τ n ≠ 0 := (P.τ_pos n hn).ne'
  refine ⟨⟨ϕHatN, ϕN, rN⟩, ⟨hpred, hlin, by dsimp [rN]; field_simp [hτn]; ring⟩, ?_⟩
  rintro ⟨ϕHat', ϕ', r'⟩ ⟨hpred', hlin', hr'⟩
  have h1 : ϕHat' = ϕHatN := hpred_uniq ϕHat' hpred'
  subst h1
  have h2 : ϕ' = ϕN := hlin_uniq ϕ' hlin'
  subst h2
  have h3 : r' = rN := by dsimp [rN, rhsR]; rw [← hr']; field_simp [hτn]; ring
  subst h3
  rfl

end SchemeDefs

/-! ### 3. Discrete Maximum Bound Principle (`lem:MBP_BDF1`, `thm:MBP_2`, `rem:MBP`, `rem:MBP0`) -/

section DiscreteMBP

/-- **Lemma `lem:MBP_BDF1`**: Unconditional discrete maximum bound principle for the stabilized
BDF1 predictor step \eqref{sch:2_3}. -/
theorem bdf1_predictor_mbp {M : ℕ} [NeZero M] {h ε κ β τn : ℝ}
    {f f' : ℝ → ℝ} (hMBP : HasSignMBP f β)
    (hcont : ContinuousOn f (Set.Icc (-β) β))
    (hderiv : ∀ x ∈ Set.Ioo (-β) β, HasDerivAt f (f' x) x)
    (hκ : 0 < κ) (hbound : ∀ x ∈ Set.Ioo (-β) β, |f' x| ≤ κ)
    (hτn : 0 < τn) {ϕPrev ϕHat : GridFunc M}
    (hstep : IsBDF1PredictorStep M h ε κ f τn ϕPrev ϕHat)
    (hprev : linftyNorm ϕPrev ≤ β) :
    linftyNorm ϕHat ≤ β := by
  have ha : 0 < 1 / τn + κ := by positivity
  have hlin := (bdf1PredictorStep_linear_iff M h ε κ f τn ϕPrev ϕHat).mp hstep
  have hlower := linfty_sub_laplacian_lower M ha ε h ϕHat
  rw [hlin] at hlower
  have hstab : linftyNorm (f ∘ ϕPrev + κ • ϕPrev) ≤ κ * β := by
    refine linftyNorm_le_iff.mpr fun p ↦ ?_
    have hp : ϕPrev p ∈ Set.Icc (-β) β :=
      abs_le.mp ((abs_apply_le_linftyNorm ϕPrev p).trans hprev)
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] using
      stabilized_reaction_bound hMBP hcont hderiv hκ hbound hp
  have hrhs : linftyNorm ((1 / τn) • ϕPrev + (f ∘ ϕPrev + κ • ϕPrev)) ≤ (1 / τn + κ) * β := by
    refine (linftyNorm_add_le _ _).trans ?_
    rw [linftyNorm_smul, abs_of_pos (one_div_pos.mpr hτn)]
    nlinarith [one_div_pos.mpr hτn]
  exact le_of_mul_le_mul_left (hlower.trans hrhs) ha

private lemma recombinedKernel_telescope_sum (P : TemporalPartition) (η : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 (n - 1),
        (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) =
      P.recombinedKernel η n 0 - P.recombinedKernel η n n := by
  have hsum :
      ∑ k ∈ Finset.Icc 0 (n - 1),
          (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) =
        ∑ j ∈ Finset.Icc 0 (n - 1),
          (P.recombinedKernel η n j - P.recombinedKernel η n (j + 1)) := by
    refine Finset.sum_bij (fun k _ ↦ n - k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨n - j - 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro k hk
      have hk_le : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
      rw [show n - k - 1 + 1 = n - k by omega]
  rw [hsum]
  have hgen : ∀ m : ℕ, (∑ j ∈ Finset.Icc 0 m,
      (P.recombinedKernel η n j - P.recombinedKernel η n (j + 1))) =
      P.recombinedKernel η n 0 - P.recombinedKernel η n (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
  rw [hgen (n - 1), Nat.sub_add_cancel hn]

/-- Recombined $\phi^n$-equation \eqref{MBP:f1}:
$\mathcal{G}_h^n \phi^n = \eta d^{(n)}_0 \phi^{n-1} +
\sum_{k=0}^{n-1} (d^{(n)}_{n-k-1} - d^{(n)}_{n-k}) \psi^k +
V(g_h(\hat{\phi}^n, R^{n-1})) (f(\hat{\phi}^n) + \kappa \hat{\phi}^n)$. -/
theorem bdf2_sESAV1_recombined_phi_eq (P : TemporalPartition) (η ε h κ : ℝ)
    (F f V : ℝ → ℝ) {M : ℕ} [NeZero M] {n : ℕ} (hn : 1 ≤ n)
    (ϕ ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ)
    (hstep : bdf2Diff P ϕ n =
      ε ^ 2 • (discreteLaplacian2D M h *ᵥ ϕ n) +
        V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n) -
        κ • (ϕ n - V (gDiscrete h F (ϕHat n) (R (n - 1))) • ϕHat n)) :
    bdf2sESAV1Op P ε h κ M n *ᵥ ϕ n =
      (η * P.recombinedKernel η n 0) • ϕ (n - 1) +
        (∑ k ∈ Finset.Icc 0 (n - 1),
          (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) •
            recombinedSeq η ϕ k) +
        V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n + κ • ϕHat n) := by
  have hrec := bdf2Diff_eq_recombined_state P η ϕ hn
  rw [hrec, recombinedSeq_pos η ϕ hn] at hstep
  rw [bdf2sESAV1Op_eq_recombined P ε h κ η M n, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  ext p
  have hp := congrFun hstep p
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    Finset.sum_apply] at hp ⊢
  linarith

/-- Recombined $\psi^n$-equation \eqref{MBP:f2}:
$\mathcal{G}_h^n \psi^n = \sum_{k=0}^{n-1} Q^n_{n-k}(1) \psi^k +
V(g_h(\hat{\phi}^n, R^{n-1})) (f(\hat{\phi}^n) + \kappa \hat{\phi}^n)$. -/
theorem bdf2_sESAV1_recombined_psi_eq (P : TemporalPartition) (η ε h κ : ℝ)
    (F f V : ℝ → ℝ) {M : ℕ} [NeZero M] {n : ℕ} (hn : 1 ≤ n)
    (ϕ ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ)
    (hstep : bdf2Diff P ϕ n =
      ε ^ 2 • (discreteLaplacian2D M h *ᵥ ϕ n) +
        V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n) -
        κ • (ϕ n - V (gDiscrete h F (ϕHat n) (R (n - 1))) • ϕHat n)) :
    bdf2sESAV1Op P ε h κ M n *ᵥ recombinedSeq η ϕ n =
      (∑ k ∈ Finset.Icc 0 (n - 1),
          recombinedOpQ P η ε h κ 1 M n (n - k) *ᵥ recombinedSeq η ϕ k) +
        V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n + κ • ϕHat n) := by
  have hphi := bdf2_sESAV1_recombined_phi_eq P η ε h κ F f V hn ϕ ϕHat R hstep
  have hprev : ϕ (n - 1) =
      ∑ k ∈ Finset.Icc 0 (n - 1), η ^ (n - 1 - k) • recombinedSeq η ϕ k :=
    eq_sum_recombinedSeq η ϕ (n - 1)
  have hGprev :
      bdf2sESAV1Op P ε h κ M n *ᵥ ϕ (n - 1) =
        ∑ k ∈ Finset.Icc 0 (n - 1),
          η ^ (n - 1 - k) • (bdf2sESAV1Op P ε h κ M n *ᵥ recombinedSeq η ϕ k) := by
    rw [hprev, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Matrix.mulVec_smul _ _ _
  have hpsi : bdf2sESAV1Op P ε h κ M n *ᵥ recombinedSeq η ϕ n =
      bdf2sESAV1Op P ε h κ M n *ᵥ ϕ n - η • (bdf2sESAV1Op P ε h κ M n *ᵥ ϕ (n - 1)) := by
    rw [recombinedSeq_pos η ϕ hn, Matrix.mulVec_sub, Matrix.mulVec_smul]
  rw [hpsi, hphi, hGprev, Finset.smul_sum]
  have hdiff_sum :
      ((η * P.recombinedKernel η n 0) • ϕ (n - 1) +
          ∑ k ∈ Finset.Icc 0 (n - 1),
            (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) •
              recombinedSeq η ϕ k) -
        ∑ k ∈ Finset.Icc 0 (n - 1),
          η • (η ^ (n - 1 - k) • (bdf2sESAV1Op P ε h κ M n *ᵥ recombinedSeq η ϕ k)) =
      ∑ k ∈ Finset.Icc 0 (n - 1),
        recombinedOpQ P η ε h κ 1 M n (n - k) *ᵥ recombinedSeq η ϕ k := by
    rw [hprev, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
    have hpow : η * η ^ (n - 1 - k) = η ^ (n - k) := by
      rw [← pow_succ', show n - 1 - k + 1 = n - k by omega]
    rw [recombinedOpQ_def, bdf2sESAV1Op_eq_recombined P ε h κ η M n, Matrix.add_mulVec,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, mul_one]
    ext p
    have hpow' : η ^ (n - k) = η * η ^ (n - 1 - k) := hpow.symm
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hpow']
    ring
  calc ((η * P.recombinedKernel η n 0) • ϕ (n - 1) +
          ∑ k ∈ Finset.Icc 0 (n - 1),
            (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) •
              recombinedSeq η ϕ k +
          V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n + κ • ϕHat n)) -
        ∑ k ∈ Finset.Icc 0 (n - 1),
          η • (η ^ (n - 1 - k) • (bdf2sESAV1Op P ε h κ M n *ᵥ recombinedSeq η ϕ k))
      = (((η * P.recombinedKernel η n 0) • ϕ (n - 1) +
            ∑ k ∈ Finset.Icc 0 (n - 1),
              (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) •
                recombinedSeq η ϕ k) -
          ∑ k ∈ Finset.Icc 0 (n - 1),
            η • (η ^ (n - 1 - k) • (bdf2sESAV1Op P ε h κ M n *ᵥ recombinedSeq η ϕ k))) +
          V (gDiscrete h F (ϕHat n) (R (n - 1))) • (f ∘ ϕHat n + κ • ϕHat n) := by abel
    _ = _ := by rw [hdiff_sum]

private lemma linftyNorm_sum_le {ι : Type*} [Fintype ι] [Nonempty ι] {α : Type*}
    (s : Finset α) (g : α → ι → ℝ) :
    linftyNorm (∑ k ∈ s, g k) ≤ ∑ k ∈ s, linftyNorm (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (linftyNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma mbp_phi_sum_bound (P : TemporalPartition) {η β : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η < 1) {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ} (hn : 1 ≤ n)
    (hη_lb : 2 ≤ n → NumericalAnalysis.vBDF2RatioFactor (P.ratio n) ≤ η)
    (ψ : ℕ → ι → ℝ) (hψ0 : linftyNorm (ψ 0) ≤ β)
    (hψ_rec : ∀ k, 1 ≤ k → k ≤ n - 1 → linftyNorm (ψ k) ≤ (1 - η) * β) :
    ∑ k ∈ Finset.Icc 0 (n - 1),
        (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) *
          linftyNorm (ψ k) ≤
      (1 - η) * P.recombinedKernel η n 0 * β := by
  have hIcc : Finset.Icc 0 (n - 1) = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hdiff_nn : ∀ k ∈ Finset.Icc 0 (n - 1),
      0 ≤ P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k) := fun k hk ↦ by
    have hk_le : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
    exact P.recombinedKernel_antitone_diff hη0 hη1.le hn (by omega : 1 ≤ n - k) hη_lb
  have h0_nn : 0 ≤ P.recombinedKernel η n (n - 0 - 1) - P.recombinedKernel η n (n - 0) :=
    hdiff_nn 0 (by simp)
  have htail :
      ∑ k ∈ Finset.Icc 1 (n - 1),
          (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) * linftyNorm (ψ k) ≤
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) *
            ((1 - η) * β) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
    exact mul_le_mul_of_nonneg_left (hψ_rec k hk1 hkn) (hdiff_nn k (by simp; omega))
  have htot := add_le_add (mul_le_mul_of_nonneg_left hψ0 h0_nn) htail
  have htele :
      ∑ k ∈ Finset.Icc 1 (n - 1),
          (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) =
        (P.recombinedKernel η n 0 - P.recombinedKernel η n n) -
          (P.recombinedKernel η n (n - 0 - 1) - P.recombinedKernel η n (n - 0)) := by
    have hsum := recombinedKernel_telescope_sum P η hn
    rw [hIcc, Finset.sum_insert (by simp)] at hsum
    linarith
  rw [← Finset.sum_mul, htele] at htot
  have hrec_n : P.recombinedKernel η n n = η * P.recombinedKernel η n (n - 1) := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact P.recombinedKernel_succ_eq η (le_refl 1) (Or.inr ⟨rfl, le_refl 1⟩)
    · exact P.recombinedKernel_succ_eq η hn (Or.inl hn2)
  have h_eq :
      (P.recombinedKernel η n (n - 0 - 1) - P.recombinedKernel η n (n - 0)) * β +
          ((P.recombinedKernel η n 0 - P.recombinedKernel η n n) -
            (P.recombinedKernel η n (n - 0 - 1) - P.recombinedKernel η n (n - 0))) *
            ((1 - η) * β) =
        (1 - η) * P.recombinedKernel η n 0 * β := by
    simp only [Nat.sub_zero]
    rw [hrec_n]
    ring
  exact htot.trans_eq h_eq

private lemma sum_geom_Icc_one_sub {η : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (1 - η) * ∑ k ∈ Finset.Icc 1 (n - 1), η ^ (n - k) = η - η ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (1 + (m + 1) - 1) =
        insert 1 (Finset.Icc 2 (1 + (m + 1) - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hshift :
        ∑ k ∈ Finset.Icc 2 (1 + (m + 1) - 1), η ^ (1 + (m + 1) - k) =
          ∑ k ∈ Finset.Icc 1 (1 + m - 1), η ^ (1 + m - k) := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj
        exact ⟨j + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        congr 1; omega
    rw [hsplit, Finset.sum_insert (by simp), hshift, mul_add, ih, show 1 + (m + 1) - 1 = 1 + m by
      omega, show 1 + (m + 1) = (1 + m) + 1 by ring, pow_succ]
    ring

private lemma mbp_psi_Q_sum_bound (P : TemporalPartition) {η β lam : ℝ}
    (_hβ : 0 ≤ β) {n : ℕ} (hn : 1 ≤ n)
    (qnorm : ℕ → ℝ) (hq_nn : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ qnorm k)
    (hq : ∀ k, 1 ≤ k → k ≤ n →
      qnorm k ≤ P.recombinedKernel η n (k - 1) - P.recombinedKernel η n k - lam * η ^ k)
    (vnorm : ℕ → ℝ) (hv_nn : ∀ k, 0 ≤ vnorm k) (hv0 : vnorm 0 ≤ β)
    (hv_rec : ∀ k, 1 ≤ k → k ≤ n - 1 → vnorm k ≤ (1 - η) * β) :
    ∑ k ∈ Finset.Icc 0 (n - 1), qnorm (n - k) * vnorm k ≤
      ((1 - η) * P.recombinedKernel η n 0 - lam * η) * β := by
  have hIcc : Finset.Icc 0 (n - 1) = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hq0_le := hq n hn (le_refl n)
  have hq0_nn := hq_nn n hn (le_refl n)
  have h0 : qnorm (n - 0) * vnorm 0 ≤
      (P.recombinedKernel η n (n - 1) - P.recombinedKernel η n n - lam * η ^ n) * β := by
    rw [Nat.sub_zero]
    exact mul_le_mul hq0_le hv0 (hv_nn 0) (hq0_nn.trans hq0_le)
  have htail :
      ∑ k ∈ Finset.Icc 1 (n - 1), qnorm (n - k) * vnorm k ≤
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k) -
            lam * η ^ (n - k)) * ((1 - η) * β) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
    have hqk_le := hq (n - k) (by omega) (by omega)
    have hqk_nn := hq_nn (n - k) (by omega) (by omega)
    exact mul_le_mul hqk_le (hv_rec k hk1 hkn) (hv_nn k) (hqk_nn.trans hqk_le)
  have htot := add_le_add h0 htail
  have hsum_d :
      ∑ k ∈ Finset.Icc 1 (n - 1),
          (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) =
        (P.recombinedKernel η n 0 - P.recombinedKernel η n n) -
          (P.recombinedKernel η n (n - 1) - P.recombinedKernel η n n) := by
    have htele := recombinedKernel_telescope_sum P η hn
    rw [hIcc, Finset.sum_insert (by simp), Nat.sub_zero] at htele
    linarith
  have hsplit_sum :
      ∑ k ∈ Finset.Icc 1 (n - 1),
          (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k) -
            lam * η ^ (n - k)) * ((1 - η) * β) =
        ((∑ k ∈ Finset.Icc 1 (n - 1),
            (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k))) -
          lam * ∑ k ∈ Finset.Icc 1 (n - 1), η ^ (n - k)) * ((1 - η) * β) := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsplit_sum, hsum_d] at htot
  have hrec_n : P.recombinedKernel η n n = η * P.recombinedKernel η n (n - 1) := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact P.recombinedKernel_succ_eq η (le_refl 1) (Or.inr ⟨rfl, le_refl 1⟩)
    · exact P.recombinedKernel_succ_eq η hn (Or.inl hn2)
  have hgeom := sum_geom_Icc_one_sub (η := η) hn
  have h_eq :
      (P.recombinedKernel η n (n - 1) - P.recombinedKernel η n n - lam * η ^ n) * β +
          (((P.recombinedKernel η n 0 - P.recombinedKernel η n n) -
            (P.recombinedKernel η n (n - 1) - P.recombinedKernel η n n)) -
            lam * ∑ k ∈ Finset.Icc 1 (n - 1), η ^ (n - k)) * ((1 - η) * β) =
        ((1 - η) * P.recombinedKernel η n 0 - lam * η) * β := by
    have he1 : P.recombinedKernel η n n = η * P.recombinedKernel η n (n - 1) := hrec_n
    have he2 : (1 - η) * ∑ k ∈ Finset.Icc 1 (n - 1), η ^ (n - k) = η - η ^ n := hgeom
    calc _ = (P.recombinedKernel η n (n - 1) - P.recombinedKernel η n n - lam * η ^ n +
              (1 - η) * (P.recombinedKernel η n 0 - P.recombinedKernel η n (n - 1)) -
              lam * ((1 - η) * ∑ k ∈ Finset.Icc 1 (n - 1), η ^ (n - k))) * β := by ring
      _ = (P.recombinedKernel η n (n - 1) - η * P.recombinedKernel η n (n - 1) - lam * η ^ n +
              (1 - η) * (P.recombinedKernel η n 0 - P.recombinedKernel η n (n - 1)) -
              lam * (η - η ^ n)) * β := by rw [he1, he2]
      _ = ((1 - η) * P.recombinedKernel η n 0 - lam * η) * β := by ring
  exact htot.trans_eq h_eq

/-- Penalty term $\mathcal{P}^n = \frac{V(g_h(\hat{\phi}^n, R^{n-1})) - 1}{d^{(n)}_0 + \kappa}
\kappa \beta$ from Remark \ref{rem:MBP}. -/
noncomputable def mbpPenaltyTerm (P : TemporalPartition) (h κ β : ℝ) (F V : ℝ → ℝ)
    {M : ℕ} [NeZero M] (n : ℕ) (ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ) : ℝ :=
  ((V (gDiscrete h F (ϕHat n) (R (n - 1))) - 1) / (P.bdf2Kernel n 0 + κ)) * (κ * β)

theorem mbpPenaltyTerm_def (P : TemporalPartition) (h κ β : ℝ) (F V : ℝ → ℝ)
    {M : ℕ} [NeZero M] (n : ℕ) (ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ) :
    mbpPenaltyTerm P h κ β F V n ϕHat R =
      ((V (gDiscrete h F (ϕHat n) (R (n - 1))) - 1) / (P.bdf2Kernel n 0 + κ)) * (κ * β) := by
  rfl

theorem mbpPenaltyTerm_nonpos (P : TemporalPartition) (h : ℝ) {κ β : ℝ}
    (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (F : ℝ → ℝ) {V : ℝ → ℝ} (hV : AuxCutoffA2 V)
    {M : ℕ} [NeZero M] {n : ℕ} (hn : 1 ≤ n) (ϕHat : ℕ → GridFunc M) (R : ℕ → ℝ) :
    mbpPenaltyTerm P h κ β F V n ϕHat R ≤ 0 := by
  rw [mbpPenaltyTerm_def]
  have hb0 : 0 < P.bdf2Kernel n 0 + κ := add_pos_of_pos_of_nonneg (P.bdf2Kernel_zero_pos hn) hκ
  have hV1 : V (gDiscrete h F (ϕHat n) (R (n - 1))) - 1 ≤ 0 :=
    sub_nonpos.mpr (hV.le_one _)
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hV1 hb0.le)
    (mul_nonneg hκ hβ)

private lemma stabilized_reaction_linfty_le {M : ℕ} [NeZero M] {f f' : ℝ → ℝ} {β κ : ℝ}
    (hMBP : HasSignMBP f β) (hcont : ContinuousOn f (Set.Icc (-β) β))
    (hderiv : ∀ x ∈ Set.Ioo (-β) β, HasDerivAt f (f' x) x) (hκ : 0 < κ)
    (hbound : ∀ x ∈ Set.Ioo (-β) β, |f' x| ≤ κ)
    {v : GridFunc M} (hv : linftyNorm v ≤ β) :
    linftyNorm (f ∘ v + κ • v) ≤ κ * β := by
  refine linftyNorm_le_iff.mpr fun p ↦ ?_
  have hp : v p ∈ Set.Icc (-β) β := abs_le.mp ((abs_apply_le_linftyNorm v p).trans hv)
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] using
    stabilized_reaction_bound hMBP hcont hderiv hκ hbound hp

private lemma generic_recombined_phi_psi_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : TemporalPartition) (η κEff : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (B : Matrix ι ι ℝ) (ϕ : ℕ → ι → ℝ) (reac : ι → ℝ)
    (hstep : bdf2Diff P ϕ n = B *ᵥ ϕ n + reac - κEff • ϕ n) :
    (((P.bdf2Kernel n 0 + κEff) • (1 : Matrix ι ι ℝ) - B) *ᵥ ϕ n =
      (η * P.recombinedKernel η n 0) • ϕ (n - 1) +
        (∑ k ∈ Finset.Icc 0 (n - 1),
          (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) •
            recombinedSeq η ϕ k) + reac) ∧
    (((P.bdf2Kernel n 0 + κEff) • (1 : Matrix ι ι ℝ) - B) *ᵥ recombinedSeq η ϕ n =
      (∑ k ∈ Finset.Icc 0 (n - 1),
        ((P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k) -
            κEff * η ^ (n - k)) • (1 : Matrix ι ι ℝ) + (η ^ (n - k)) • B) *ᵥ
          recombinedSeq η ϕ k) + reac) := by
  have hphi_eq :
      ((P.bdf2Kernel n 0 + κEff) • (1 : Matrix ι ι ℝ) - B) *ᵥ ϕ n =
        (η * P.recombinedKernel η n 0) • ϕ (n - 1) +
          (∑ k ∈ Finset.Icc 0 (n - 1),
            (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) •
              recombinedSeq η ϕ k) + reac := by
    have hrec := bdf2Diff_eq_recombined_state P η ϕ hn
    rw [hrec, recombinedSeq_pos η ϕ hn] at hstep
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← P.recombinedKernel_zero η n]
    ext p
    have hp := congrFun hstep p
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hp ⊢
    linarith
  refine ⟨hphi_eq, ?_⟩
  let G : Matrix ι ι ℝ := (P.bdf2Kernel n 0 + κEff) • (1 : Matrix ι ι ℝ) - B
  have hprev : ϕ (n - 1) =
      ∑ k ∈ Finset.Icc 0 (n - 1), η ^ (n - 1 - k) • recombinedSeq η ϕ k :=
    eq_sum_recombinedSeq η ϕ (n - 1)
  have hGprev : G *ᵥ ϕ (n - 1) =
      ∑ k ∈ Finset.Icc 0 (n - 1), η ^ (n - 1 - k) • (G *ᵥ recombinedSeq η ϕ k) := by
    rw [hprev, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Matrix.mulVec_smul _ _ _
  have hpsi : G *ᵥ recombinedSeq η ϕ n = G *ᵥ ϕ n - η • (G *ᵥ ϕ (n - 1)) := by
    rw [recombinedSeq_pos η ϕ hn, Matrix.mulVec_sub, Matrix.mulVec_smul]
  have hdiff_sum :
      ((η * P.recombinedKernel η n 0) • ϕ (n - 1) +
          ∑ k ∈ Finset.Icc 0 (n - 1),
            (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) •
              recombinedSeq η ϕ k) -
        ∑ k ∈ Finset.Icc 0 (n - 1), η • (η ^ (n - 1 - k) • (G *ᵥ recombinedSeq η ϕ k)) =
      ∑ k ∈ Finset.Icc 0 (n - 1),
        ((P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k) -
            κEff * η ^ (n - k)) • (1 : Matrix ι ι ℝ) + (η ^ (n - k)) • B) *ᵥ
          recombinedSeq η ϕ k := by
    rw [hprev, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
    have hpow : η * η ^ (n - 1 - k) = η ^ (n - k) := by
      rw [← pow_succ', show n - 1 - k + 1 = n - k by omega]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    dsimp only [G]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← P.recombinedKernel_zero η n]
    ext p
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hpow]
    ring
  calc G *ᵥ recombinedSeq η ϕ n
      = G *ᵥ ϕ n - η • (G *ᵥ ϕ (n - 1)) := hpsi
    _ = ((η * P.recombinedKernel η n 0) • ϕ (n - 1) +
          ∑ k ∈ Finset.Icc 0 (n - 1),
            (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) •
              recombinedSeq η ϕ k -
          ∑ k ∈ Finset.Icc 0 (n - 1), η • (η ^ (n - 1 - k) • (G *ᵥ recombinedSeq η ϕ k))) +
          reac := by rw [hphi_eq, hGprev, Finset.smul_sum]; abel
    _ = _ := by rw [hdiff_sum]

private lemma generic_bdf2_mbp_step {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (P : TemporalPartition) {η κEff qκ β rhsBound : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hκ : 0 ≤ κEff) (hβ : 0 ≤ β) {n : ℕ} (hn : 1 ≤ n)
    (hη_lb : 2 ≤ n → NumericalAnalysis.vBDF2RatioFactor (P.ratio n) ≤ η)
    (B : Matrix ι ι ℝ)
    (hB : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |B i j| ≤ -B i i)
    (Q : ℕ → Matrix ι ι ℝ)
    (hQ : ∀ k, 1 ≤ k → k ≤ n →
      matrixLinftyNorm (Q k) ≤
        P.recombinedKernel η n (k - 1) - P.recombinedKernel η n k - qκ * η ^ k)
    (ϕ : ℕ → ι → ℝ) (reac : ι → ℝ) (hreac : linftyNorm reac ≤ rhsBound)
    (hstep_phi :
      ((P.bdf2Kernel n 0 + κEff) • (1 : Matrix ι ι ℝ) - B) *ᵥ ϕ n =
        (η * P.recombinedKernel η n 0) • ϕ (n - 1) +
          (∑ k ∈ Finset.Icc 0 (n - 1),
            (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) •
              recombinedSeq η ϕ k) + reac)
    (hstep_psi :
      ((P.bdf2Kernel n 0 + κEff) • (1 : Matrix ι ι ℝ) - B) *ᵥ recombinedSeq η ϕ n =
        (∑ k ∈ Finset.Icc 0 (n - 1), Q (n - k) *ᵥ recombinedSeq η ϕ k) + reac)
    (hprev : linftyNorm (ϕ (n - 1)) ≤ β)
    (hψ0 : linftyNorm (recombinedSeq η ϕ 0) ≤ β)
    (hψ_rec : ∀ k, 1 ≤ k → k ≤ n - 1 → linftyNorm (recombinedSeq η ϕ k) ≤ (1 - η) * β) :
    (P.bdf2Kernel n 0 + κEff) * linftyNorm (ϕ n) ≤ P.recombinedKernel η n 0 * β + rhsBound ∧
      (P.bdf2Kernel n 0 + κEff) * linftyNorm (recombinedSeq η ϕ n) ≤
        ((1 - η) * P.recombinedKernel η n 0 - qκ * η) * β + rhsBound := by
  have ha : 0 ≤ P.bdf2Kernel n 0 + κEff :=
    (add_pos_of_pos_of_nonneg (P.bdf2Kernel_zero_pos hn) hκ).le
  have hdiff_nn : ∀ k ∈ Finset.Icc 0 (n - 1),
      0 ≤ P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k) := fun k hk ↦ by
    have hkn : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
    exact P.recombinedKernel_antitone_diff hη0.le hη1.le hn (by omega : 1 ≤ n - k) hη_lb
  have hphi_le :
      (P.bdf2Kernel n 0 + κEff) * linftyNorm (ϕ n) ≤
        P.recombinedKernel η n 0 * β + rhsBound := by
    have hlow := linfty_diag_dom_lower_of_le B hB ha (ϕ n)
    rw [hstep_phi] at hlow
    have h1 : linftyNorm ((η * P.recombinedKernel η n 0) • ϕ (n - 1)) ≤
        η * P.recombinedKernel η n 0 * β := by
      rw [linftyNorm_smul, P.recombinedKernel_zero,
        abs_of_nonneg (mul_nonneg hη0.le (P.bdf2Kernel_zero_pos hn).le)]
      exact mul_le_mul_of_nonneg_left hprev (mul_nonneg hη0.le (P.bdf2Kernel_zero_pos hn).le)
    have h2 :
        ∑ k ∈ Finset.Icc 0 (n - 1),
            linftyNorm ((P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) •
              recombinedSeq η ϕ k) ≤ (1 - η) * P.recombinedKernel η n 0 * β := by
      have hcongr :
          ∑ k ∈ Finset.Icc 0 (n - 1),
              linftyNorm ((P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) •
                recombinedSeq η ϕ k) =
            ∑ k ∈ Finset.Icc 0 (n - 1),
              (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) *
                linftyNorm (recombinedSeq η ϕ k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [linftyNorm_smul, abs_of_nonneg (hdiff_nn k hk)]
      rw [hcongr]
      exact mbp_phi_sum_bound P hη0.le hη1 hn hη_lb (recombinedSeq η ϕ) hψ0 hψ_rec
    have htri := (linftyNorm_add_le _ _).trans
      (add_le_add ((linftyNorm_add_le _ _).trans (add_le_add h1
        ((linftyNorm_sum_le _ _).trans h2))) hreac)
    calc (P.bdf2Kernel n 0 + κEff) * linftyNorm (ϕ n) ≤ _ := hlow
      _ ≤ _ := htri
      _ = P.recombinedKernel η n 0 * β + rhsBound := by ring
  have hpsi_le :
      (P.bdf2Kernel n 0 + κEff) * linftyNorm (recombinedSeq η ϕ n) ≤
        ((1 - η) * P.recombinedKernel η n 0 - qκ * η) * β + rhsBound := by
    have hlow := linfty_diag_dom_lower_of_le B hB ha (recombinedSeq η ϕ n)
    rw [hstep_psi] at hlow
    have hqsum := mbp_psi_Q_sum_bound P hβ hn (fun k ↦ matrixLinftyNorm (Q k))
      (fun k _ _ ↦ matrixLinftyNorm_nonneg _) hQ
      (fun k ↦ linftyNorm (recombinedSeq η ϕ k)) (fun k ↦ linftyNorm_nonneg _) hψ0 hψ_rec
    have hmulsum :
        ∑ k ∈ Finset.Icc 0 (n - 1), linftyNorm (Q (n - k) *ᵥ recombinedSeq η ϕ k) ≤
          ∑ k ∈ Finset.Icc 0 (n - 1),
            matrixLinftyNorm (Q (n - k)) * linftyNorm (recombinedSeq η ϕ k) :=
      Finset.sum_le_sum fun k _ ↦ linftyNorm_mulVec_le _ _
    calc (P.bdf2Kernel n 0 + κEff) * linftyNorm (recombinedSeq η ϕ n) ≤ _ := hlow
      _ ≤ linftyNorm (∑ k ∈ Finset.Icc 0 (n - 1), Q (n - k) *ᵥ recombinedSeq η ϕ k) +
            linftyNorm reac := linftyNorm_add_le _ _
      _ ≤ (∑ k ∈ Finset.Icc 0 (n - 1), matrixLinftyNorm (Q (n - k)) *
            linftyNorm (recombinedSeq η ϕ k)) + linftyNorm reac :=
          add_le_add ((linftyNorm_sum_le _ _).trans hmulsum) le_rfl
      _ ≤ ((1 - η) * P.recombinedKernel η n 0 - qκ * η) * β + rhsBound :=
          add_le_add hqsum hreac
  exact ⟨hphi_le, hpsi_le⟩

private lemma bdf2_sESAV1_step_mbp_and_penalty (P : TemporalPartition) {η ε h κ β : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {F f f' V : ℝ → ℝ}
    (hMBP : HasSignMBP f β) (hcont : ContinuousOn f (Set.Icc (-β) β))
    (hderiv : ∀ x ∈ Set.Ioo (-β) β, HasDerivAt f (f' x) x)
    (hκ : 0 < κ) (hbound : ∀ x ∈ Set.Ioo (-β) β, |f' x| ≤ κ) (hV : AuxCutoffA2 V)
    (hε : 0 < ε) (hh : 0 < h)
    {M : ℕ} [NeZero M] {n : ℕ} (hn : 1 ≤ n)
    (hη_lb : 2 ≤ n → NumericalAnalysis.vBDF2RatioFactor (P.ratio n) ≤ η)
    (hτ : P.τ n ≤
      (((1 + 2 * P.ratio n) * η - P.ratio n ^ 2) / (η ^ 2 * (1 + P.ratio n))) *
        ((1 - η) / (κ + 4 * ε ^ 2 / h ^ 2)))
    {ϕ ϕHat : ℕ → GridFunc M} {R : ℕ → ℝ}
    (hstep : IsBDF2sESAV1AtStep P ε h κ F f V n ϕ ϕHat R)
    (hprev : linftyNorm (ϕ (n - 1)) ≤ β)
    (hψ0 : linftyNorm (recombinedSeq η ϕ 0) ≤ β)
    (hψ_rec : ∀ k, 1 ≤ k → k ≤ n - 1 → linftyNorm (recombinedSeq η ϕ k) ≤ (1 - η) * β) :
    linftyNorm (ϕ n) ≤ β + mbpPenaltyTerm P h κ β F V n ϕHat R ∧
      linftyNorm (recombinedSeq η ϕ n) ≤ (1 - η) * β + mbpPenaltyTerm P h κ β F V n ϕHat R := by
  have hβ : 0 < β := hMBP.pos
  have ha : 0 < P.bdf2Kernel n 0 + κ := add_pos (P.bdf2Kernel_zero_pos hn) hκ
  have hhat : linftyNorm (ϕHat n) ≤ β :=
    bdf1_predictor_mbp hMBP hcont hderiv hκ hbound (P.τ_pos n hn) hstep.1 hprev
  let s : ℝ := V (gDiscrete h F (ϕHat n) (R (n - 1)))
  have hs0 : 0 ≤ s := hV.nonneg _
  have hreac : linftyNorm (s • (f ∘ ϕHat n + κ • ϕHat n)) ≤ s * (κ * β) := by
    rw [linftyNorm_smul, abs_of_nonneg hs0]
    exact mul_le_mul_of_nonneg_left
      (stabilized_reaction_linfty_le hMBP hcont hderiv hκ hbound hhat) hs0
  have hB : ∀ i : ZMod M × ZMod M,
      ∑ j ∈ Finset.univ.erase i, |(ε ^ 2 • discreteLaplacian2D M h) i j| ≤
        -(ε ^ 2 • discreteLaplacian2D M h) i i := fun i ↦ by
    rw [discreteLaplacian2D_diag_dom M ε h i, neg_neg]
    exact Finset.le_sup' (fun m ↦ ∑ j ∈ Finset.univ.erase m,
      |(ε ^ 2 • discreteLaplacian2D M h) m j|) (Finset.mem_univ i)
  have hstep_phi :
      ((P.bdf2Kernel n 0 + κ) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
          ε ^ 2 • discreteLaplacian2D M h) *ᵥ ϕ n =
        (η * P.recombinedKernel η n 0) • ϕ (n - 1) +
          (∑ k ∈ Finset.Icc 0 (n - 1),
            (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) •
              recombinedSeq η ϕ k) + s • (f ∘ ϕHat n + κ • ϕHat n) := by
    simpa only [bdf2sESAV1Op_def] using
      bdf2_sESAV1_recombined_phi_eq P η ε h κ F f V hn ϕ ϕHat R hstep.2.1
  have hstep_psi :
      ((P.bdf2Kernel n 0 + κ) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
          ε ^ 2 • discreteLaplacian2D M h) *ᵥ recombinedSeq η ϕ n =
        (∑ k ∈ Finset.Icc 0 (n - 1),
          recombinedOpQ P η ε h κ 1 M n (n - k) *ᵥ recombinedSeq η ϕ k) +
          s • (f ∘ ϕHat n + κ • ϕHat n) := by
    simpa only [bdf2sESAV1Op_def] using
      bdf2_sESAV1_recombined_psi_eq P η ε h κ F f V hn ϕ ϕHat R hstep.2.1
  have hmbp := generic_bdf2_mbp_step P hη0 hη1 hκ.le hβ.le hn hη_lb
    (ε ^ 2 • discreteLaplacian2D M h) hB (recombinedOpQ P η ε h κ 1 M n)
    (fun k hk _ ↦ by
      simpa only [mul_one] using recombinedOpQ_one_linfty_le P hη0 hη1 hκ.le hε hh M hn hk hτ)
    ϕ (s • (f ∘ ϕHat n + κ • ϕHat n)) hreac hstep_phi hstep_psi hprev hψ0 hψ_rec
  have hdiv_phi := div_le_div_of_nonneg_right hmbp.1 ha.le
  have hdiv_psi := div_le_div_of_nonneg_right hmbp.2 ha.le
  rw [P.recombinedKernel_zero] at hdiv_phi hdiv_psi
  have hphi_pen : linftyNorm (ϕ n) ≤ β + mbpPenaltyTerm P h κ β F V n ϕHat R := by
    rw [mbpPenaltyTerm_def]
    refine (hdiv_phi.trans_eq' (by field_simp [ha.ne'])).trans_eq (by field_simp [ha.ne']; ring)
  have hpsi_pen :
      linftyNorm (recombinedSeq η ϕ n) ≤ (1 - η) * β + mbpPenaltyTerm P h κ β F V n ϕHat R := by
    rw [mbpPenaltyTerm_def]
    refine (hdiv_psi.trans_eq' (by field_simp [ha.ne'])).trans_eq (by field_simp [ha.ne']; ring)
  exact ⟨hphi_pen, hpsi_pen⟩

private lemma bdf2_mbp_induction_of_step {N : ℕ} {η β : ℝ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (ϕ : ℕ → ι → ℝ) (hinit : linftyNorm (ϕ 0) ≤ β)
    (hstep : ∀ n, 1 ≤ n → n ≤ N →
      linftyNorm (ϕ (n - 1)) ≤ β →
      linftyNorm (recombinedSeq η ϕ 0) ≤ β →
      (∀ k, 1 ≤ k → k ≤ n - 1 → linftyNorm (recombinedSeq η ϕ k) ≤ (1 - η) * β) →
      linftyNorm (ϕ n) ≤ β ∧ linftyNorm (recombinedSeq η ϕ n) ≤ (1 - η) * β) :
    ∀ n, 1 ≤ n → n ≤ N →
      linftyNorm (ϕ n) ≤ β ∧ linftyNorm (recombinedSeq η ϕ n) ≤ (1 - η) * β := by
  have hstrong : ∀ n, n ≤ N →
      linftyNorm (ϕ n) ≤ β ∧ (1 ≤ n → linftyNorm (recombinedSeq η ϕ n) ≤ (1 - η) * β) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnN
      rcases Nat.eq_zero_or_pos n with rfl | hn1
      · exact ⟨hinit, fun h ↦ absurd h (by omega)⟩
      · have hprev := (ih (n - 1) (by omega) (by omega)).1
        have hψ0 : linftyNorm (recombinedSeq η ϕ 0) ≤ β := by
          simpa only [recombinedSeq_zero] using hinit
        have hψ_rec : ∀ k, 1 ≤ k → k ≤ n - 1 → linftyNorm (recombinedSeq η ϕ k) ≤ (1 - η) * β :=
          fun k hk1 hkn ↦ (ih k (by omega) (by omega)).2 hk1
        have hs := hstep n hn1 hnN hprev hψ0 hψ_rec
        exact ⟨hs.1, fun _ ↦ hs.2⟩
  intro n hn1 hnN
  exact ⟨(hstrong n hnN).1, (hstrong n hnN).2 hn1⟩

private lemma periodicLaplacian_diag_dom (M : ℕ) [NeZero M] (ε h : ℝ) :
    ∀ i : ZMod M × ZMod M,
      ∑ j ∈ Finset.univ.erase i, |(ε ^ 2 • discreteLaplacian2D M h) i j| ≤
        -(ε ^ 2 • discreteLaplacian2D M h) i i := fun i ↦ by
  rw [discreteLaplacian2D_diag_dom M ε h i, neg_neg]
  exact Finset.le_sup' (fun m ↦ ∑ j ∈ Finset.univ.erase m,
    |(ε ^ 2 • discreteLaplacian2D M h) m j|) (Finset.mem_univ i)

/-- **Theorem `thm:MBP_2` and \eqref{MBP:f3}**: Under the step-size ratio bound
$r_k^2 / (1 + 2 r_k) \le \eta < 1$ ($0 < \eta$), the temporal step-size condition
\eqref{Condition:tau1}, stabilized reaction assumptions (Lemma `lem:MBP_right`), and (**A2**),
the variable-step BDF2-sESAV-I scheme preserves the discrete maximum bound principle
$\|\phi^n\|_\infty \le \beta$ and $\|\psi^n\|_\infty \le (1 - \eta) \beta$ for all
$1 \le n \le N$. -/
theorem bdf2_sESAV1_mbp (P : TemporalPartition) {η ε h κ β : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {F f f' V : ℝ → ℝ}
    (hMBP : HasSignMBP f β) (hcont : ContinuousOn f (Set.Icc (-β) β))
    (hderiv : ∀ x ∈ Set.Ioo (-β) β, HasDerivAt f (f' x) x)
    (hκ : 0 < κ) (hbound : ∀ x ∈ Set.Ioo (-β) β, |f' x| ≤ κ) (hV : AuxCutoffA2 V)
    (hε : 0 < ε) (hh : 0 < h)
    {M : ℕ} [NeZero M] {N : ℕ}
    (hη_lb : ∀ k, 2 ≤ k → k ≤ N → NumericalAnalysis.vBDF2RatioFactor (P.ratio k) ≤ η)
    (hτ : ∀ n, 1 ≤ n → n ≤ N → P.τ n ≤
      (((1 + 2 * P.ratio n) * η - P.ratio n ^ 2) / (η ^ 2 * (1 + P.ratio n))) *
        ((1 - η) / (κ + 4 * ε ^ 2 / h ^ 2)))
    {ϕ ϕHat : ℕ → GridFunc M} {R : ℕ → ℝ}
    (hsol : IsBDF2sESAV1Solution P ε h κ F f V N ϕ ϕHat R)
    (hinit : linftyNorm (ϕ 0) ≤ β) :
    ∀ n, 1 ≤ n → n ≤ N →
      linftyNorm (ϕ n) ≤ β ∧ linftyNorm (recombinedSeq η ϕ n) ≤ (1 - η) * β :=
  bdf2_mbp_induction_of_step ϕ hinit fun n hn1 hnN hprev hψ0 hψ_rec ↦ by
    have hpen := bdf2_sESAV1_step_mbp_and_penalty P hη0 hη1 hMBP hcont hderiv hκ hbound hV
      hε hh hn1 (fun hk2 ↦ hη_lb n hk2 hnN) (hτ n hn1 hnN) (hsol.2 n hn1 hnN)
      hprev hψ0 hψ_rec
    have hpen_le := mbpPenaltyTerm_nonpos P h hκ.le hMBP.pos.le F hV hn1 ϕHat R
    exact ⟨by linarith [hpen.1], by linarith [hpen.2]⟩

/-- **Remark `rem:MBP`**: Sharp penalty-term refinement of the BDF2-sESAV-I discrete MBP:
$\|\phi^n\|_\infty \le \beta + \mathcal{P}^n$ and
$\|\psi^n\|_\infty \le (1 - \eta)\beta + \mathcal{P}^n$ with $\mathcal{P}^n \le 0$. -/
theorem bdf2_sESAV1_penalty_bound (P : TemporalPartition) {η ε h κ β : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {F f f' V : ℝ → ℝ}
    (hMBP : HasSignMBP f β) (hcont : ContinuousOn f (Set.Icc (-β) β))
    (hderiv : ∀ x ∈ Set.Ioo (-β) β, HasDerivAt f (f' x) x)
    (hκ : 0 < κ) (hbound : ∀ x ∈ Set.Ioo (-β) β, |f' x| ≤ κ) (hV : AuxCutoffA2 V)
    (hε : 0 < ε) (hh : 0 < h)
    {M : ℕ} [NeZero M] {N : ℕ}
    (hη_lb : ∀ k, 2 ≤ k → k ≤ N → NumericalAnalysis.vBDF2RatioFactor (P.ratio k) ≤ η)
    (hτ : ∀ n, 1 ≤ n → n ≤ N → P.τ n ≤
      (((1 + 2 * P.ratio n) * η - P.ratio n ^ 2) / (η ^ 2 * (1 + P.ratio n))) *
        ((1 - η) / (κ + 4 * ε ^ 2 / h ^ 2)))
    {ϕ ϕHat : ℕ → GridFunc M} {R : ℕ → ℝ}
    (hsol : IsBDF2sESAV1Solution P ε h κ F f V N ϕ ϕHat R)
    (hinit : linftyNorm (ϕ 0) ≤ β) :
    ∀ n, 1 ≤ n → n ≤ N →
      linftyNorm (ϕ n) ≤ β + mbpPenaltyTerm P h κ β F V n ϕHat R ∧
        linftyNorm (recombinedSeq η ϕ n) ≤
          (1 - η) * β + mbpPenaltyTerm P h κ β F V n ϕHat R := by
  have hmbp := bdf2_sESAV1_mbp P hη0 hη1 hMBP hcont hderiv hκ hbound hV hε hh hη_lb hτ hsol hinit
  intro n hn1 hnN
  have hprev : linftyNorm (ϕ (n - 1)) ≤ β := by
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · exact hinit
    · exact (hmbp (n - 1) (by omega) (by omega)).1
  have hψ0 : linftyNorm (recombinedSeq η ϕ 0) ≤ β := by
    simpa only [recombinedSeq_zero] using hinit
  have hψ_rec : ∀ k, 1 ≤ k → k ≤ n - 1 → linftyNorm (recombinedSeq η ϕ k) ≤ (1 - η) * β :=
    fun k hk1 hkn ↦ (hmbp k hk1 (hkn.trans (by omega))).2
  exact bdf2_sESAV1_step_mbp_and_penalty P hη0 hη1 hMBP hcont hderiv hκ hbound hV hε hh hn1
    (fun hk2 ↦ hη_lb n hk2 hnN) (hτ n hn1 hnN) (hsol.2 n hn1 hnN) hprev hψ0 hψ_rec

/-- **Remark `rem:MBP0` (BDF2-sESAV-II)**: Discrete MBP for BDF2-sESAV-II \eqref{sch:2_2_1}
with balanced stabilization $\kappa(\phi^n - \hat{\phi}^n)$. -/
theorem bdf2_sESAV2_mbp (P : TemporalPartition) {η ε h κ β : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {F f f' V : ℝ → ℝ}
    (hMBP : HasSignMBP f β) (hcont : ContinuousOn f (Set.Icc (-β) β))
    (hderiv : ∀ x ∈ Set.Ioo (-β) β, HasDerivAt f (f' x) x)
    (hκ : 0 < κ) (hbound : ∀ x ∈ Set.Ioo (-β) β, |f' x| ≤ κ) (hV : AuxCutoffA2 V)
    (hε : 0 < ε) (hh : 0 < h)
    {M : ℕ} [NeZero M] {N : ℕ}
    (hη_lb : ∀ k, 2 ≤ k → k ≤ N → NumericalAnalysis.vBDF2RatioFactor (P.ratio k) ≤ η)
    (hτ : ∀ n, 1 ≤ n → n ≤ N → P.τ n ≤
      (((1 + 2 * P.ratio n) * η - P.ratio n ^ 2) / (η ^ 2 * (1 + P.ratio n))) *
        ((1 - η) / (κ + 4 * ε ^ 2 / h ^ 2)))
    {ϕ ϕHat : ℕ → GridFunc M} {R : ℕ → ℝ}
    (hsol : IsBDF2sESAV2Solution P ε h κ F f V N ϕ ϕHat R)
    (hinit : linftyNorm (ϕ 0) ≤ β) :
    ∀ n, 1 ≤ n → n ≤ N →
      linftyNorm (ϕ n) ≤ β ∧ linftyNorm (recombinedSeq η ϕ n) ≤ (1 - η) * β :=
  bdf2_mbp_induction_of_step ϕ hinit fun n hn1 hnN hprev hψ0 hψ_rec ↦ by
    have hstep := hsol.2 n hn1 hnN
    have hβ := hMBP.pos
    have ha : 0 < P.bdf2Kernel n 0 + κ := add_pos (P.bdf2Kernel_zero_pos hn1) hκ
    have hhat : linftyNorm (ϕHat n) ≤ β :=
      bdf1_predictor_mbp hMBP hcont hderiv hκ hbound (P.τ_pos n hn1) hstep.1 hprev
    let s : ℝ := V (gDiscrete h F (ϕHat n) (R (n - 1)))
    have hs0 : 0 ≤ s := hV.nonneg _
    have hs1 : s ≤ 1 := hV.le_one _
    let reac : GridFunc M := s • (f ∘ ϕHat n) + κ • ϕHat n
    have hreac_split : reac = s • (f ∘ ϕHat n + κ • ϕHat n) + ((1 - s) * κ) • ϕHat n := by
      ext p; simp only [reac, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]; ring
    have hreac : linftyNorm reac ≤ κ * β := by
      rw [hreac_split]
      have h1 : linftyNorm (s • (f ∘ ϕHat n + κ • ϕHat n)) ≤ s * (κ * β) := by
        rw [linftyNorm_smul, abs_of_nonneg hs0]
        exact mul_le_mul_of_nonneg_left
          (stabilized_reaction_linfty_le hMBP hcont hderiv hκ hbound hhat) hs0
      have h2 : linftyNorm (((1 - s) * κ) • ϕHat n) ≤ (1 - s) * κ * β := by
        rw [linftyNorm_smul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hs1) hκ.le)]
        exact mul_le_mul_of_nonneg_left hhat (mul_nonneg (sub_nonneg.mpr hs1) hκ.le)
      exact ((linftyNorm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
    have hdiff : bdf2Diff P ϕ n = (ε ^ 2 • discreteLaplacian2D M h) *ᵥ ϕ n + reac - κ • ϕ n := by
      rw [hstep.2.1, Matrix.smul_mulVec]
      ext p; simp only [reac, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Function.comp_apply]; ring
    obtain ⟨hstep_phi, hstep_psi⟩ := generic_recombined_phi_psi_eq P η κ hn1
      (ε ^ 2 • discreteLaplacian2D M h) ϕ reac hdiff
    have hstep_psi' :
        ((P.bdf2Kernel n 0 + κ) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
            ε ^ 2 • discreteLaplacian2D M h) *ᵥ recombinedSeq η ϕ n =
          (∑ k ∈ Finset.Icc 0 (n - 1),
            recombinedOpQ P η ε h κ 1 M n (n - k) *ᵥ recombinedSeq η ϕ k) + reac := by
      refine hstep_psi.trans (congrArg (· + reac) (Finset.sum_congr rfl fun k _ ↦ ?_))
      rw [recombinedOpQ_def, mul_one, ← smul_smul]
    have hmbp := generic_bdf2_mbp_step P hη0 hη1 hκ.le hβ.le hn1 (fun hk2 ↦ hη_lb n hk2 hnN)
      (ε ^ 2 • discreteLaplacian2D M h) (periodicLaplacian_diag_dom M ε h)
      (recombinedOpQ P η ε h κ 1 M n)
      (fun k hk _ ↦ by
        simpa only [mul_one] using
          recombinedOpQ_one_linfty_le P hη0 hη1 hκ.le hε hh M hn1 hk (hτ n hn1 hnN))
      ϕ reac hreac hstep_phi hstep_psi' hprev hψ0 hψ_rec
    rw [P.recombinedKernel_zero] at hmbp
    exact ⟨le_of_mul_le_mul_left (hmbp.1.trans_eq (by ring)) ha,
      le_of_mul_le_mul_left (hmbp.2.trans_eq (by ring)) ha⟩

/-- **Remark `rem:MBP0` (BDF2-sESAV-III)**: Discrete MBP for BDF2-sESAV-III \eqref{sch:2_3_1}
with scaled stabilization $\kappa V(g_h(\hat{\phi}^n, R^{n-1})) (\phi^n - \hat{\phi}^n)$,
using \eqref{boundQ_tilde} with $\lambda = V(g_h(\hat{\phi}^n, R^{n-1})) \in [0, 1]$. -/
theorem bdf2_sESAV3_mbp (P : TemporalPartition) {η ε h κ β : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) {F f f' V : ℝ → ℝ}
    (hMBP : HasSignMBP f β) (hcont : ContinuousOn f (Set.Icc (-β) β))
    (hderiv : ∀ x ∈ Set.Ioo (-β) β, HasDerivAt f (f' x) x)
    (hκ : 0 < κ) (hbound : ∀ x ∈ Set.Ioo (-β) β, |f' x| ≤ κ) (hV : AuxCutoffA2 V)
    (hε : 0 < ε) (hh : 0 < h)
    {M : ℕ} [NeZero M] {N : ℕ}
    (hη_lb : ∀ k, 2 ≤ k → k ≤ N → NumericalAnalysis.vBDF2RatioFactor (P.ratio k) ≤ η)
    (hτ : ∀ n, 1 ≤ n → n ≤ N → P.τ n ≤
      (((1 + 2 * P.ratio n) * η - P.ratio n ^ 2) / (η ^ 2 * (1 + P.ratio n))) *
        ((1 - η) / (κ + 4 * ε ^ 2 / h ^ 2)))
    {ϕ ϕHat : ℕ → GridFunc M} {R : ℕ → ℝ}
    (hsol : IsBDF2sESAV3Solution P ε h κ F f V N ϕ ϕHat R)
    (hinit : linftyNorm (ϕ 0) ≤ β) :
    ∀ n, 1 ≤ n → n ≤ N →
      linftyNorm (ϕ n) ≤ β ∧ linftyNorm (recombinedSeq η ϕ n) ≤ (1 - η) * β :=
  bdf2_mbp_induction_of_step ϕ hinit fun n hn1 hnN hprev hψ0 hψ_rec ↦ by
    have hstep := hsol.2 n hn1 hnN
    have hβ := hMBP.pos
    let s : ℝ := V (gDiscrete h F (ϕHat n) (R (n - 1)))
    have hs0 : 0 ≤ s := hV.nonneg _
    have hs1 : s ≤ 1 := hV.le_one _
    have ha : 0 < P.bdf2Kernel n 0 + κ * s :=
      add_pos_of_pos_of_nonneg (P.bdf2Kernel_zero_pos hn1) (mul_nonneg hκ.le hs0)
    have hhat : linftyNorm (ϕHat n) ≤ β :=
      bdf1_predictor_mbp hMBP hcont hderiv hκ hbound (P.τ_pos n hn1) hstep.1 hprev
    let reac : GridFunc M := s • (f ∘ ϕHat n + κ • ϕHat n)
    have hreac : linftyNorm reac ≤ s * (κ * β) := by
      rw [linftyNorm_smul, abs_of_nonneg hs0]
      exact mul_le_mul_of_nonneg_left
        (stabilized_reaction_linfty_le hMBP hcont hderiv hκ hbound hhat) hs0
    have hdiff : bdf2Diff P ϕ n =
        (ε ^ 2 • discreteLaplacian2D M h) *ᵥ ϕ n + reac - (κ * s) • ϕ n := by
      rw [hstep.2.1, Matrix.smul_mulVec]
      ext p; simp only [reac, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Function.comp_apply]; ring
    obtain ⟨hstep_phi, hstep_psi⟩ := generic_recombined_phi_psi_eq P η (κ * s) hn1
      (ε ^ 2 • discreteLaplacian2D M h) ϕ reac hdiff
    have hstep_psi' :
        ((P.bdf2Kernel n 0 + κ * s) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
            ε ^ 2 • discreteLaplacian2D M h) *ᵥ recombinedSeq η ϕ n =
          (∑ k ∈ Finset.Icc 0 (n - 1),
            recombinedOpQ P η ε h κ s M n (n - k) *ᵥ recombinedSeq η ϕ k) + reac := by
      refine hstep_psi.trans (congrArg (· + reac) (Finset.sum_congr rfl fun k _ ↦ ?_))
      rw [recombinedOpQ_def, ← smul_smul]
    have hmbp := generic_bdf2_mbp_step P hη0 hη1 (mul_nonneg hκ.le hs0) hβ.le hn1
      (fun hk2 ↦ hη_lb n hk2 hnN) (ε ^ 2 • discreteLaplacian2D M h)
      (periodicLaplacian_diag_dom M ε h) (recombinedOpQ P η ε h κ s M n)
      (fun k hk _ ↦
        recombinedOpQ_linfty_le P hη0 hη1 hκ.le hs0 hs1 hε hh M hn1 hk (hτ n hn1 hnN))
      ϕ reac hreac hstep_phi hstep_psi' hprev hψ0 hψ_rec
    rw [P.recombinedKernel_zero] at hmbp
    exact ⟨le_of_mul_le_mul_left (hmbp.1.trans_eq (by ring)) ha,
      le_of_mul_le_mul_left (hmbp.2.trans_eq (by ring)) ha⟩

/-- Dimension-independent and boundary-condition-independent abstract MBP step
(Remark \ref{rem:Neumann_3D} and Section 3.1): for any diagonally dominant operator $B$
and recombined matrices $Q^n_k$, the exact induction step of Theorem \ref{thm:MBP_2}
holds on any finite nonempty grid $\iota$ (covering 2D and 3D homogeneous Neumann
Laplacians via `recombinedOpQNeumann3D_linfty_le` and `recombinedOpQNeumann2D_linfty_le`). -/
theorem abstract_bdf2_mbp_step {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (P : TemporalPartition) {η κ β s : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hκ : 0 ≤ κ) (_hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hβ : 0 ≤ β) {n : ℕ} (hn : 1 ≤ n)
    (hη_lb : 2 ≤ n → NumericalAnalysis.vBDF2RatioFactor (P.ratio n) ≤ η)
    (B : Matrix ι ι ℝ)
    (hB : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |B i j| ≤ -B i i)
    (Q : ℕ → Matrix ι ι ℝ)
    (hQ : ∀ k, 1 ≤ k → k ≤ n →
      matrixLinftyNorm (Q k) ≤
        P.recombinedKernel η n (k - 1) - P.recombinedKernel η n k - κ * η ^ k)
    (ϕ : ℕ → ι → ℝ) (reac : ι → ℝ)
    (hreac : linftyNorm reac ≤ s * (κ * β))
    (hstep_phi :
      ((P.bdf2Kernel n 0 + κ) • (1 : Matrix ι ι ℝ) - B) *ᵥ ϕ n =
        (η * P.recombinedKernel η n 0) • ϕ (n - 1) +
          (∑ k ∈ Finset.Icc 0 (n - 1),
            (P.recombinedKernel η n (n - k - 1) - P.recombinedKernel η n (n - k)) •
              recombinedSeq η ϕ k) + reac)
    (hstep_psi :
      ((P.bdf2Kernel n 0 + κ) • (1 : Matrix ι ι ℝ) - B) *ᵥ recombinedSeq η ϕ n =
        (∑ k ∈ Finset.Icc 0 (n - 1), Q (n - k) *ᵥ recombinedSeq η ϕ k) + reac)
    (hprev : linftyNorm (ϕ (n - 1)) ≤ β)
    (hψ0 : linftyNorm (recombinedSeq η ϕ 0) ≤ β)
    (hψ_rec : ∀ k, 1 ≤ k → k ≤ n - 1 → linftyNorm (recombinedSeq η ϕ k) ≤ (1 - η) * β) :
    linftyNorm (ϕ n) ≤ β ∧ linftyNorm (recombinedSeq η ϕ n) ≤ (1 - η) * β := by
  have ha : 0 < P.bdf2Kernel n 0 + κ := add_pos_of_pos_of_nonneg (P.bdf2Kernel_zero_pos hn) hκ
  have hmbp := generic_bdf2_mbp_step P hη0 hη1 hκ hβ hn hη_lb B hB Q hQ ϕ reac hreac
    hstep_phi hstep_psi hprev hψ0 hψ_rec
  have hsk : s * (κ * β) ≤ κ * β := mul_le_of_le_one_left (mul_nonneg hκ hβ) hs1
  rw [P.recombinedKernel_zero] at hmbp
  exact ⟨le_of_mul_le_mul_left (hmbp.1.trans (by linarith)) ha,
    le_of_mul_le_mul_left (hmbp.2.trans (by linarith)) ha⟩

end DiscreteMBP

end Papers.arxiv_2502_04616

