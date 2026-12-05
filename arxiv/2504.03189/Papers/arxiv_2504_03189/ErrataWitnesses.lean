module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohith Reddy Mada, Rajasekhar Anguluri,
   "Structure Learning via ADMM in Networks obeying Conservation Laws", arXiv:2504.03189,
   https://arxiv.org/abs/2504.03189. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Papers.arxiv_2504_03189.ADMM
public import Papers.arxiv_2504_03189.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Counterexamples for Source Discrepancies and Intended-Domain Non-Vacuity Witness

Formal counterexamples on concrete real matrices demonstrating five mathematical discrepancies in
Sections 3 and 4 of Rohith Reddy Mada and Rajasekhar Anguluri, *Structure Learning via ADMM in
Networks obeying Conservation Laws* (`arXiv:2504.03189`; `main.tex`),
together with a non-vacuity witness on a connected $3$-node weighted network showing that all
standing hypotheses of the paper hold jointly on a non-trivial domain instance.

## Main declarations

- `erratum_dual_diag_threshold_counterexample`: counterexample to `eq: dual step` (`main.tex:521`),
  showing that entrywise soft-thresholding applied uniformly to diagonal entries collapses
  $L = I_2$ to $Z = 0 \notin \mathbb{S}_2^{++}$ with strictly suboptimal dual objective $1 > 0$.
- `erratum_noncommuting_nare_gradient_counterexample`: counterexample to `eq: NARE`
  (`main.tex:531–540`), showing that for non-commuting positive definite $S$ and $L$,
  $\Theta_x L S + S L \Theta_x \ne 2 \Theta_x L S$ and the true stationarity equation differs from
  $L(2S + \rho I)L + (\Lambda^k - \rho Z^k)L - 2I = 0$.
- `erratum_sylvester_order_and_sign_counterexample`: counterexample to `eq: Sylvester`
  (`main.tex:579`), showing both that $(M + L_t \tilde{S}) H + H (L_t \tilde{S})$ fails to preserve
  symmetry (unlike the true Fréchet derivative $(M + L_t \tilde{S}) H + H (\tilde{S} L_t)$) and
  that solving with $+F(L_t)$ instead of $-F(L_t)$ steps away from the root.
- `erratum_ice_mqe_sign_counterexample`: counterexample to `eq: naive MQE` (`main.tex:587–589`),
  showing that $M = \rho(\Lambda^k - Z^k) - S$ fails the ICE primal stationarity condition while
  $M_{\mathrm{true}} = S + \Lambda^k - \rho Z^k$ satisfies it.
- `erratum_linf_norm_formula_counterexample`: counterexample to the matrix $\infty$-norm formula at
  `main.tex:744`, where $\sum_{j=1}^n \max_{i,j} |A_{ij}| = 2$ on $I_2$, whereas
  $\|I_2\|_{\infty,\mathrm{off}} = 0$ and $\max_i \sum_j |A_{ij}| = 1$.
- `admmDualZUpdate_not_always_posDef`: $3 \times 3$ positive definite witness showing that the
  unconstrained off-diagonal soft-thresholding matrix `admmDualZUpdate` need not remain positive
  definite for arbitrary $\lambda > 0$.
- `non_vacuity_connected_network_witness`: explicit connected $3$-node weighted network ($p = 2$)
  and $3 \times 2$ spanning sample matrix realizing a non-identity positive definite reduced
  Laplacian $L^* \ne I_2$ and positive definite sample covariance $S$.

## Source correspondence

`main.tex`:
- `eq: dual step` (line 521): `erratum_dual_diag_threshold_counterexample`.
- `eq: MQE`, `eq: NARE` (lines 531–540): `erratum_noncommuting_nare_gradient_counterexample`.
- `eq: Sylvester` (line 579): `erratum_sylvester_order_and_sign_counterexample`.
- `eq: naive MQE` (lines 587–589): `erratum_ice_mqe_sign_counterexample`.
- `sec: simulations` (line 744): `erratum_linf_norm_formula_counterexample`.
- `sec: prelims` (lines 324–336, 415–464): `non_vacuity_connected_network_witness`.

## Formalization Notes

See `README.md#formalization-notes` for detailed documentation of all five errata.
-/

public section

noncomputable section

open Matrix SimpleGraph
open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2504_03189

/-! ### 1. Dual ADMM Subproblem Diagonal-Thresholding Counterexample -/

/-- Counterexample to `eq: dual step` (`main.tex:521`): for $p = 2$, $\rho = 1$, $\lambda = 1$,
$L = I_2$, and $\Lambda = 0$, applying scalar soft-thresholding uniformly to all entries of
$\rho L + \Lambda = I_2$ yields $Z_{\mathrm{unif}} = 0 \notin \mathbb{S}_2^{++}$ with dual
augmented-Lagrangian objective $1 > 0$, whereas $Z_{\mathrm{true}} = I_2 \in \mathbb{S}_2^{++}$
achieves objective $0$. -/
theorem erratum_dual_diag_threshold_counterexample :
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Λ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let ZUnif : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ Real.softThreshold 1 (L i j)
    let ZTrue : Matrix (Fin 2) (Fin 2) ℝ := 1
    ZUnif = 0 ∧
      ¬ZUnif.PosDef ∧
      (1 : ℝ) * offDiagL1Norm ZUnif + (Λ * (L - ZUnif)ᵀ).trace +
          (1 / 2 : ℝ) * ((L - ZUnif) * (L - ZUnif)ᵀ).trace = 1 ∧
      ZTrue.PosDef ∧
      (1 : ℝ) * offDiagL1Norm ZTrue + (Λ * (L - ZTrue)ᵀ).trace +
          (1 / 2 : ℝ) * ((L - ZTrue) * (L - ZTrue)ᵀ).trace = 0 := by
  intro L Λ ZUnif ZTrue
  have hZUnif : ZUnif = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ZUnif, L, Real.softThreshold_of_abs_le]
  have hnotPosDef : ¬ZUnif.PosDef := by
    rw [hZUnif]
    intro hpd
    have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
    have hpos := hpd.dotProduct_mulVec_pos hv
    simp at hpos
  have hoffUnif : offDiagL1Norm ZUnif = 0 := by
    rw [hZUnif, offDiagL1Norm_def]
    simp
  have htraceUnif : ((L - ZUnif) * (L - ZUnif)ᵀ).trace = 2 := by
    rw [hZUnif]
    simp [L, Matrix.trace]
  have hobjUnif :
      (1 : ℝ) * offDiagL1Norm ZUnif + (Λ * (L - ZUnif)ᵀ).trace +
        (1 / 2 : ℝ) * ((L - ZUnif) * (L - ZUnif)ᵀ).trace = 1 := by
    rw [hoffUnif, htraceUnif]
    simp [Λ]
  have hZTruePosDef : ZTrue.PosDef := Matrix.PosDef.one
  have hoffTrue : offDiagL1Norm ZTrue = 0 := by
    rw [offDiagL1Norm_def]
    simp [ZTrue]
    norm_num
  have hobjTrue :
      (1 : ℝ) * offDiagL1Norm ZTrue + (Λ * (L - ZTrue)ᵀ).trace +
        (1 / 2 : ℝ) * ((L - ZTrue) * (L - ZTrue)ᵀ).trace = 0 := by
    rw [hoffTrue]
    simp [L, ZTrue]
  exact ⟨hZUnif, hnotPosDef, hobjUnif, hZTruePosDef, hobjTrue⟩

/-! ### 2. Non-Commuting NARE Gradient Counterexample -/

private lemma posDef_two_one_one_one :
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (2 : ℝ) else if i = j then 1 else 1).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro v hv
    rw [star_trivial, dotProduct, Fin.sum_univ_two]
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, true_and, and_true, ↓reduceIte, zero_ne_one, and_false, one_ne_zero]
    have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rcases hv01 with h0 | h1
    · have : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (v 0 + v 1)]
    · have : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (v 0 + v 1)]

private lemma posDef_diagonal_one_two :
    (Matrix.diagonal (![1, 2] : Fin 2 → ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro v hv
    rw [star_trivial, dotProduct, Fin.sum_univ_two]
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply,
      Fin.isValue, ↓reduceIte, Matrix.cons_val_zero, zero_ne_one, Matrix.cons_val_one, one_ne_zero]
    have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rcases hv01 with h0 | h1
    · have : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (v 1)]
    · have : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (v 0)]

/-- Counterexample to `eq: MQE` and `eq: NARE` (`main.tex:531–540`): for $\Theta_x = I_2$,
$\rho = 1$, $Z = I_2$, $\Lambda = 0$, $S = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix} \succ 0$,
and $L = \mathrm{diag}(1, 2) \succ 0$, the matrices $S$ and $L$ do not commute,
$\Theta_x L S + S L \Theta_x \ne 2 \Theta_x L S$, and the true stationarity equation
$L(S + \rho I)L + S L^2 + (\Lambda - \rho Z)L - 2I = 0$ differs from the paper's NARE
$L(2S + \rho I)L + (\Lambda - \rho Z)L - 2I = 0$. -/
theorem erratum_noncommuting_nare_gradient_counterexample :
    let Θx : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Z : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Λ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let S : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 2 else if i = j then 1 else 1
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    S.PosDef ∧
      L.PosDef ∧
      S * L ≠ L * S ∧
      Θx * L * S + S * L * Θx ≠ (2 : ℝ) • (Θx * L * S) ∧
      L * (S + (1 : ℝ) • 1) * L + S * L ^ 2 + (Λ - (1 : ℝ) • Z) * L - (2 : ℝ) • 1 ≠
        L * ((2 : ℝ) • S + (1 : ℝ) • 1) * L + (Λ - (1 : ℝ) • Z) * L - (2 : ℝ) • 1 := by
  intro Θx Z Λ S L
  refine ⟨posDef_two_one_one_one, posDef_diagonal_one_two, ?_, ?_, ?_⟩
  · intro hcomm
    have h01 := congrFun (congrFun hcomm 0) 1
    simp [S, L, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · intro hgrad
    have h01 := congrFun (congrFun hgrad 0) 1
    simp [Θx, S, L, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · intro hnare
    have h01 := congrFun (congrFun hnare 0) 1
    simp [Z, Λ, S, L, sq, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-! ### 3. Sylvester Equation Factor-Order and Sign Counterexample -/

/-- Counterexample to `eq: Sylvester` (`main.tex:579`):
1. With $\tilde{S} = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$, $L_t = \mathrm{diag}(1, 2)$,
   $M = 0$, and $H = I_2$, the paper's Sylvester operator
   $(M + L_t \tilde{S}) H + H (L_t \tilde{S})$ is non-symmetric, whereas the true Fréchet
   derivative $(M + L_t \tilde{S}) H + H (\tilde{S} L_t)$ is symmetric.
2. With $L_t = I_2$, $\tilde{S} = I_2$, and $M = 0$, $F(I_2) = -I_2$; solving with $+F(L_t)$
   yields $H = -\tfrac{1}{2} I_2$ and $L_t + H = \tfrac{1}{2} I_2$ with
   $F(\tfrac{1}{2} I_2) = -\tfrac{7}{4} I_2$ (worse residual), whereas solving with $-F(L_t)$
   yields $H = \tfrac{1}{2} I_2$ and $L_t + H = \tfrac{3}{2} I_2$ with
   $F(\tfrac{3}{2} I_2) = \tfrac{1}{4} I_2$. -/
theorem erratum_sylvester_order_and_sign_counterexample :
    let Stilde : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 2 else if i = j then 1 else 1
    let Lt : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let M : Matrix (Fin 2) (Fin 2) ℝ := 0
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let F1 : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun X ↦ X * (1 : Matrix (Fin 2) (Fin 2) ℝ) * X +
        (0 : Matrix (Fin 2) (Fin 2) ℝ) * X - (2 : ℝ) • 1
    let HWrong : Matrix (Fin 2) (Fin 2) ℝ := -(1 / 2 : ℝ) • 1
    let HRight : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    ¬((M + Lt * Stilde) * H + H * (Lt * Stilde)).IsSymm ∧
      ((M + Lt * Stilde) * H + H * (Stilde * Lt)).IsSymm ∧
      F1 1 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ((0 : Matrix (Fin 2) (Fin 2) ℝ) + (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1) * HWrong +
          HWrong * ((1 : Matrix (Fin 2) (Fin 2) ℝ) * 1) = F1 1 ∧
      F1 (1 + HWrong) = -(7 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ((0 : Matrix (Fin 2) (Fin 2) ℝ) + (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1) * HRight +
          HRight * ((1 : Matrix (Fin 2) (Fin 2) ℝ) * 1) = -F1 1 ∧
      F1 (1 + HRight) = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro Stilde Lt M H F1 HWrong HRight
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hsymm
    have h01 := congrFun (congrFun hsymm.eq 0) 1
    simp [M, Lt, Stilde, H, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Lt, Stilde, H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [F1] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [F1, HWrong] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [F1, HWrong, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [F1, HRight] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [F1, HRight, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num

/-! ### 4. ICE Primal Quadratic Equation Sign and Multiplier Scaling Counterexample -/

/-- Counterexample to `eq: naive MQE` (`main.tex:587–589`): for $p = 1$, $S = I_1$, $\rho = 1$,
$Z = I_1$, and $\Lambda = I_1$, the source formula $M_{\mathrm{src}} = \rho(\Lambda - Z) - S =
-I_1$ yields `icePrimalClosedForm 1 M_src = (2 : ℝ) • 1`, which fails the unscaled ICE
stationarity equation $S - 2 \Theta^{-1} + \Lambda + \rho(\Theta - Z) = 0$ (residual $2 I_1 \ne 0$)
and also fails the scaled ICE stationarity equation $S - 2 \Theta^{-1} + \rho(\Theta - Z + \Lambda)
= 0$, whereas $M_{\mathrm{true}} = S + \Lambda - \rho Z = I_1$ gives $\Theta = I_1$, solving the
stationarity equation. -/
theorem erratum_ice_mqe_sign_counterexample :
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Z : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let M_src : Matrix (Fin 1) (Fin 1) ℝ := (1 : ℝ) • (Λ - Z) - S
    let M_true : Matrix (Fin 1) (Fin 1) ℝ := S + Λ - (1 : ℝ) • Z
    let Θ_src : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let Θ_true : Matrix (Fin 1) (Fin 1) ℝ := 1
    (1 : ℝ) • Θ_src ^ 2 + M_src * Θ_src = (2 : ℝ) • 1 ∧
      S - (2 : ℝ) • Θ_src⁻¹ + Λ + (1 : ℝ) • (Θ_src - Z) ≠ 0 ∧
      (1 : ℝ) • Θ_true ^ 2 + M_true * Θ_true = (2 : ℝ) • 1 ∧
      S - (2 : ℝ) • Θ_true⁻¹ + Λ + (1 : ℝ) • (Θ_true - Z) = 0 := by
  intro S Z Λ M_src M_true Θ_src Θ_true
  have hΘsrc_inv : Θ_src⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i; fin_cases j
    simp [Θ_src]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [S, Z, Λ, M_src, Θ_src, sq]; norm_num
  · intro h0
    have h00 := congrFun (congrFun h0 0) 0
    rw [hΘsrc_inv] at h00
    simp [S, Z, Λ, Θ_src] at h00
  · ext i j; fin_cases i; fin_cases j; simp [S, Z, Λ, M_true, Θ_true]; norm_num
  · ext i j; fin_cases i; fin_cases j; simp [S, Z, Λ, Θ_true]; norm_num

/-! ### 5. Matrix $\infty$-Norm Formula Counterexample -/

/-- Counterexample to the matrix $\infty$-norm formula at `main.tex:744`: for $A = I_2$, the
paper's expression $\sum_{j=1}^2 \max_{i,j} |A_{ij}|$ evaluates to $2$, whereas the off-diagonal
worst-case entry error $\|I_2\|_{\infty,\mathrm{off}}$ is $0$ and the standard matrix
$\infty$-norm $\max_i \sum_j |A_{ij}|$ is $1$. -/
theorem erratum_linf_norm_formula_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    ((∑ _j : Fin 2, Finset.sup Finset.univ
        (fun p : Fin 2 × Fin 2 ↦ Real.toNNReal |A p.1 p.2|) : ℝ≥0) : ℝ) = 2 ∧
      offDiagLInfNorm A = 0 ∧
      ((Finset.sup Finset.univ
        (fun i : Fin 2 ↦ Real.toNNReal (∑ j : Fin 2, |A i j|)) : ℝ≥0) : ℝ) = 1 := by
  intro A
  have hsup : Finset.sup Finset.univ
      (fun p : Fin 2 × Fin 2 ↦ Real.toNNReal |A p.1 p.2|) = 1 := by
    apply le_antisymm
    · refine Finset.sup_le fun p _ ↦ ?_
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [A]
    · simp [A]
  have hoff : offDiagLInfNorm A = 0 := by
    have h0 : (Finset.sup Finset.univ fun i : Fin 2 ↦
        Finset.sup (Finset.univ.erase i) fun j ↦ Real.toNNReal |A i j|) = 0 := by
      apply le_antisymm
      · refine Finset.sup_le fun i _ ↦ Finset.sup_le fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [A, Matrix.one_apply_ne hij]
      · exact bot_le
    exact congrArg NNReal.toReal h0
  have hinf : Finset.sup Finset.univ
      (fun i : Fin 2 ↦ Real.toNNReal (∑ j : Fin 2, |A i j|)) = 1 := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ ↦ ?_
      fin_cases i <;> simp [A, Fin.sum_univ_two]
    · simp [A, Fin.sum_univ_two]
  refine ⟨?_, hoff, ?_⟩
  · rw [Fin.sum_univ_two, hsup]
    norm_num
  · rw [hinf, NNReal.coe_one]

/-! ### 6. Non-Vacuity Intended-Domain Witness -/

/-- Counterexample showing that `admmDualZUpdate` (off-diagonal soft-thresholding) need not stay
positive definite even when $L \in \mathbb{S}_3^{++}$, $\Lambda = 0$, $\rho = 1$, and $\lambda = 2$:
for $L = \begin{pmatrix} 41 & -10 & -10 \\ -10 & 3 & 2 \\ -10 & 2 & 3 \end{pmatrix} \succ 0$,
`admmDualZUpdate 2 1 L 0` is symmetric with negative quadratic form at $v = (2, 5, 5)^\top$
($v^\top Z v = -6 < 0$). -/
theorem admmDualZUpdate_not_always_posDef :
    let L : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j : Fin 3 ↦
        if i = 0 ∧ j = 0 then 41
        else if (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0) then -10
        else if i = j then 3
        else 2
    L.PosDef ∧ ¬(admmDualZUpdate 2 1 L 0).PosDef := by
  intro L
  have hL_symm : L.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hL_pd : L.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hL_symm fun v hv ↦ ?_
    rw [star_trivial, dotProduct, Fin.sum_univ_three]
    simp only [mulVec, dotProduct, Fin.sum_univ_three]
    norm_num [L]
    have hv_nz : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2.1, h.2.2])
    have hsq1 : 0 ≤ (v 1 - v 2) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (6 * v 0 - (5 / 2 : ℝ) * (v 1 + v 2)) ^ 2 := sq_nonneg _
    have hsq3 : 0 ≤ (5 * v 0 - (v 1 + v 2)) ^ 2 := sq_nonneg _
    rcases hv_nz with h0 | h1 | h2
    · have : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith
    · have : 0 < (v 1 - v 2) ^ 2 + (v 1 + v 2) ^ 2 := by nlinarith [sq_pos_of_ne_zero h1]
      nlinarith [sq_nonneg (v 0)]
    · have : 0 < (v 1 - v 2) ^ 2 + (v 1 + v 2) ^ 2 := by nlinarith [sq_pos_of_ne_zero h2]
      nlinarith [sq_nonneg (v 0)]
  refine ⟨hL_pd, fun hZ ↦ ?_⟩
  let v : Fin 3 → ℝ := ![2, 5, 5]
  have hv : v ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [v] at h0
  have hpos := hZ.dotProduct_mulVec_pos hv
  have hZ01 : admmDualZUpdate 2 1 L 0 0 1 = -8 := by
    rw [admmDualZUpdate_apply_of_ne 2 1 L 0 (by decide : (0 : Fin 3) ≠ 1)]
    simp [L, Real.softThreshold_def]
    norm_num
  have hZ02 : admmDualZUpdate 2 1 L 0 0 2 = -8 := by
    rw [admmDualZUpdate_apply_of_ne 2 1 L 0 (by decide : (0 : Fin 3) ≠ 2)]
    simp [L, Real.softThreshold_def]
    norm_num
  have hZ12 : admmDualZUpdate 2 1 L 0 1 2 = 0 := by
    rw [admmDualZUpdate_apply_of_ne 2 1 L 0 (by decide : (1 : Fin 3) ≠ 2)]
    simp [L, Real.softThreshold_def]
  have hZ10 : admmDualZUpdate 2 1 L 0 1 0 = -8 := by
    rw [admmDualZUpdate_apply_of_ne 2 1 L 0 (by decide : (1 : Fin 3) ≠ 0)]
    simp [L, Real.softThreshold_def]
    norm_num
  have hZ20 : admmDualZUpdate 2 1 L 0 2 0 = -8 := by
    rw [admmDualZUpdate_apply_of_ne 2 1 L 0 (by decide : (2 : Fin 3) ≠ 0)]
    simp [L, Real.softThreshold_def]
    norm_num
  have hZ21 : admmDualZUpdate 2 1 L 0 2 1 = 0 := by
    rw [admmDualZUpdate_apply_of_ne 2 1 L 0 (by decide : (2 : Fin 3) ≠ 1)]
    simp [L, Real.softThreshold_def]
  rw [star_trivial, dotProduct, Fin.sum_univ_three] at hpos
  simp only [mulVec, dotProduct, Fin.sum_univ_three, admmDualZUpdate_apply_same,
    hZ01, hZ02, hZ12, hZ10, hZ20, hZ21, v, L] at hpos
  norm_num at hpos

/-- Non-vacuity witness on a connected $3$-node weighted path graph ($p = 2$, edge weights
$a_{01} = 2$ and $a_{12} = 3$) and a $3 \times 2$ spanning sample matrix: the support graph is
connected, the reduced Laplacian $L^* = \begin{pmatrix} 5 & -3 \\ -3 & 3 \end{pmatrix}$ is
symmetric positive definite with $L^* \ne I_2$ and $(L^*)_{01} = -3 \ne 0$, the sample vectors
span $\mathbb{R}^2$, and the sample covariance $S$ is positive definite. -/
theorem non_vacuity_connected_network_witness :
    let a : Fin 3 → Fin 3 → ℝ := fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 3
      else 0
    have ha_symm : ∀ i j, a i j = a j i := by
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
    let y : Fin 3 → Fin 2 → ℝ := fun t ↦
      if t = 0 then ![1, 0] else if t = 1 then ![0, 1] else ![1, 1]
    (weightSupportGraph a ha_symm).Connected ∧
      (reducedLaplacian a).PosDef ∧
      reducedLaplacian a ≠ 1 ∧
      reducedLaplacian a 0 1 = -3 ∧
      Submodule.span ℝ (Set.range y) = ⊤ ∧
      (sampleCovariance y).PosDef := by
  intro a ha_symm y
  have ha_nonneg : ∀ i j, 0 ≤ a i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [a]
  let G := weightSupportGraph a ha_symm
  have h01 : G.Adj 0 1 := ⟨by decide, by simp [a]⟩
  have h12 : G.Adj 1 2 := ⟨by decide, by simp [a]⟩
  have hconn : G.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0u : G.Reachable 0 u := by
      fin_cases u
      · exact Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
    have h0v : G.Reachable 0 v := by
      fin_cases v
      · exact Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
    exact h0u.symm.trans h0v
  have hL_posDef : (reducedLaplacian a).PosDef :=
    reducedLaplacian_posDef_of_connected ha_symm ha_nonneg hconn
  have hL01 : reducedLaplacian a 0 1 = -3 := by
    simp [reducedLaplacian_apply, fullLaplacian_apply_of_ne, a]
  have hL_ne_one : reducedLaplacian a ≠ 1 := by
    intro h1
    have h01' := congrFun (congrFun h1 0) 1
    rw [hL01, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01'
    norm_num at h01'
  have hspan : Submodule.span ℝ (Set.range y) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hy0 : y 0 ∈ Submodule.span ℝ (Set.range y) :=
      Submodule.subset_span ⟨0, rfl⟩
    have hy1 : y 1 ∈ Submodule.span ℝ (Set.range y) :=
      Submodule.subset_span ⟨1, rfl⟩
    have hcomb : w 0 • y 0 + w 1 • y 1 ∈ Submodule.span ℝ (Set.range y) :=
      Submodule.add_mem _ (Submodule.smul_mem _ (w 0) hy0) (Submodule.smul_mem _ (w 1) hy1)
    have heq : w 0 • y 0 + w 1 • y 1 = w := by
      ext i
      fin_cases i <;> simp [y]
    rwa [heq] at hcomb
  have hS_posDef : (sampleCovariance y).PosDef :=
    sampleCovariance_posDef_of_span_top (by norm_num : 0 < 3) hspan
  exact ⟨hconn, hL_posDef, hL_ne_one, hL01, hspan, hS_posDef⟩

end Papers.arxiv_2504_03189
