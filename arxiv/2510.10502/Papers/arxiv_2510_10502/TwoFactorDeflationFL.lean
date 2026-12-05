module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Huang, Jungong Xue, "Exact deflation
   for accurate SVD computation of nonnegative bidiagonal products of arbitrary rank",
   arXiv:2510.10502, https://arxiv.org/abs/2510.10502v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10502.RightOrthogElimFL
public import Papers.arxiv_2510_10502.ZeroScansFL
public import Papers.arxiv_2510_10502.FactorCondenseFL
public import Papers.arxiv_2510_10502.PeriodicDeflation

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating-Point Two-Factor Deflation and Algorithm 2 Periodic Deflation

This module formalizes the floating-point output carrier `DeflationFLOutput`, the floating-point
two-factor deflation algorithm `twoFactorDeflateFL`, and Algorithm 2 floating-point periodic
deflation `periodicDeflateFL`, together with positivity, exact rank preservation, and additive
relative singular-value accuracy guarantees (`SVRelApprox`) in terms of $O(r S + \max(n_0^2 r,
n_K^2 r)) \mu$, for Rong Huang and Jungong Xue, *Exact deflation for accurate SVD computation of
nonnegative bidiagonal products of arbitrary rank* (`arXiv:2510.10502v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2510_10502.DeflationFLOutput`,
  `Papers.arxiv_2510_10502.DeflationFLOutput.stageMatrix`,
  `Papers.arxiv_2510_10502.DeflationFLOutput.stageMatrix_rank`,
  `Papers.arxiv_2510_10502.DeflationFLOutput.stageMatrix_singularValues`: deflated upper
  bidiagonal core carrier and stage matrix rank / singular-value bridges.
* `Papers.arxiv_2510_10502.twoFactorLoopUnit`, `Papers.arxiv_2510_10502.twoFactorPot`,
  `Papers.arxiv_2510_10502.twoFactorDeflatePot_le`,
  `Papers.arxiv_2510_10502.twoFactorDeflateFL`,
  `Papers.arxiv_2510_10502.twoFactorDeflateFL_spec`: floating-point two-factor deflation with
  potential-based `O(max(n₀² r, n_K² r) μ)` singular-value accuracy.
* `Papers.arxiv_2510_10502.periodicDeflateFL`,
  `Papers.arxiv_2510_10502.periodicDeflateFL_spec`: floating-point Algorithm 2 periodic deflation
  on arbitrary-rank `BidiagProd` chains.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 4.2
  (`\label{biform}`, lines 677–828) and Section 4.3 (`\label{nbp}`, lines 835–908).

## Formalization Notes

* Same Algorithm 2 errata as `PeriodicDeflation.lean`
  (`alg2_unchased_col_perm_counterexample_fin_three`,
  `alg2_trailing_zero_row_coupling_counterexample_fin_two`): `chaseZeroColFL` is invoked before
  column permutation or termination when trailing dimensions degenerate or column `0` vanishes.
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset
open FloatingPoint (flAdd flMul flAdd_def flMul_def)

noncomputable section

/-! ### 1. Floating-Point Deflation Output Carrier and Stage Bridges -/

section DeflationFLOutput

/-- Output of floating-point bidiagonal deflation of an `n₀ × n_K` matrix: deflated rank `rBar`,
positive diagonal `d`, and nonnegative superdiagonal `e` forming the `rBar × rBar` upper bidiagonal
core `Matrix.upperBidiag d e`. -/
structure DeflationFLOutput (n₀ n_K : ℕ) where
  /-- Deflated rank $\bar{r}$. -/
  rBar : ℕ
  /-- Row bound $\bar{r} \le n_0$. -/
  hr0 : rBar ≤ n₀
  /-- Column bound $\bar{r} \le n_K$. -/
  hrK : rBar ≤ n_K
  /-- Computed main diagonal of the deflated bidiagonal core $\bar{B}$. -/
  d : Fin rBar → ℝ
  /-- Computed superdiagonal of the deflated bidiagonal core $\bar{B}$. -/
  e : Fin (rBar - 1) → ℝ

/-- Zero-padded `n₀ × n_K` stage matrix embedding `Matrix.upperBidiag out.d out.e` in the
top-left `out.rBar × out.rBar` block. -/
@[expose] def DeflationFLOutput.stageMatrix {n₀ n_K : ℕ} (out : DeflationFLOutput n₀ n_K) :
    Matrix (Fin n₀) (Fin n_K) ℝ :=
  deflateStageMatrix n₀ n_K out.rBar 0 0 out.hr0 out.hrK out.d
    (fun p ↦ if hp : (p : ℕ) < out.rBar - 1 then out.e ⟨p, hp⟩ else 0)
    (0 : Matrix (Fin 0) (Fin 0) ℝ)

/-- Definitional expansion of `DeflationFLOutput.stageMatrix`. -/
theorem DeflationFLOutput.stageMatrix_def {n₀ n_K : ℕ} (out : DeflationFLOutput n₀ n_K) :
    out.stageMatrix = deflateStageMatrix n₀ n_K out.rBar 0 0 out.hr0 out.hrK out.d
      (fun p ↦ if hp : (p : ℕ) < out.rBar - 1 then out.e ⟨p, hp⟩ else 0)
      (0 : Matrix (Fin 0) (Fin 0) ℝ) := rfl

private lemma DeflationFLOutput.isExactDeflation_stageMatrix {n₀ n_K : ℕ}
    (out : DeflationFLOutput n₀ n_K) (hd : ∀ p, 0 < out.d p) (he : ∀ p, 0 ≤ out.e p) :
    DeflationOutput.IsExactDeflation ⟨out.rBar, out.hr0, out.hrK, 1, 1, out.d, out.e⟩
      out.stageMatrix := by
  let eExt : Fin out.rBar → ℝ :=
    fun p ↦ if hp : (p : ℕ) < out.rBar - 1 then out.e ⟨p, hp⟩ else 0
  have heExt_nn : ∀ p, 0 ≤ eExt p :=
    fun p ↦ by dsimp only [eExt]; split_ifs; exacts [he _, le_rfl]
  have he_last : ∀ ht : 0 < out.rBar, eExt ⟨out.rBar - 1, by omega⟩ = 0 :=
    fun _ ↦ dite_eq_right (Nat.lt_irrefl _)
  have hex := isExactDeflation_of_done (n₀ := n₀) (n_K := n_K) (t := out.rBar) (n' := 0)
    (m' := 0) (A_init := out.stageMatrix) (by simpa using out.hr0) (by simpa using out.hrK)
    (OneMemClass.one_mem _) (OneMemClass.one_mem _) hd heExt_nn (Or.inl rfl) he_last
    (by rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      DeflationFLOutput.stageMatrix_def])
  have he_eq : (fun p : Fin (out.rBar - 1) ↦ eExt ⟨p, by omega⟩) = out.e :=
    funext fun p ↦ dite_eq_left p.2
  simpa only [he_eq] using hex

/-- Whenever `out.d > 0` and `out.e ≥ 0`, `out.stageMatrix` has exact matrix rank `out.rBar`. -/
theorem DeflationFLOutput.stageMatrix_rank {n₀ n_K : ℕ} (out : DeflationFLOutput n₀ n_K)
    (hd : ∀ p, 0 < out.d p) (he : ∀ p, 0 ≤ out.e p) : out.stageMatrix.rank = out.rBar :=
  (((DeflationOutput.isExactDeflation_iff _ _).mp
    (out.isExactDeflation_stageMatrix hd he)).2.2.2.2.2).symm

/-- Whenever `out.d > 0` and `out.e ≥ 0`, the first `out.rBar` singular values of
`out.stageMatrix` agree with those of `Matrix.upperBidiag out.d out.e`, and all remaining
singular values at indices `out.rBar ≤ i < min n₀ n_K` vanish identically. -/
theorem DeflationFLOutput.stageMatrix_singularValues {n₀ n_K : ℕ}
    (out : DeflationFLOutput n₀ n_K) (hd : ∀ p, 0 < out.d p) (he : ∀ p, 0 ≤ out.e p) :
    (∀ i : Fin out.rBar,
      (out.stageMatrix.toEuclideanLin).singularValues i =
        ((Matrix.upperBidiag out.d out.e).toEuclideanLin).singularValues i) ∧
    (∀ i : Fin (min n₀ n_K), out.rBar ≤ (i : ℕ) →
      (out.stageMatrix.toEuclideanLin).singularValues i = 0) := by
  rcases (out.isExactDeflation_stageMatrix hd he).toFullSVD_isFullSVD with
    ⟨_, _, _, hzero, hcore⟩
  exact ⟨hcore, fun i hi ↦ hzero i (by rw [out.stageMatrix_rank hd he]; exact hi)⟩

end DeflationFLOutput

/-! ### 2. Floating-Point Two-Factor Deflation and Potential Function -/

section TwoFactorDeflationFLDef

mutual
private def twoFactorDeflateBranchFL {n₀ n_K : ℕ}
    (t lim n1 r3 m3 : ℕ) (hbound : n1 + r3 + m3 ≤ lim)
    (htn1 : t + n1 ≤ n₀) (htm3 : t + m3 ≤ n_K)
    (B₂ : BDRep n1 r3 ℝ) (B₁ : BDRep r3 m3 ℝ)
    (d e : Fin t → ℝ) (ρ : RoundEnv) : DeflationFLOutput n₀ n_K :=
  match n1, r3, m3 with
  | 0, _, _ =>
    let chase := chaseZeroColFL t d e (ρ.sub 0)
    ⟨t, by omega, by omega, chase.1, fun p ↦ chase.2 ⟨p, by omega⟩⟩
  | _ + 1, 0, _ =>
    let chase := chaseZeroColFL t d e (ρ.sub 0)
    ⟨t, by omega, by omega, chase.1, fun p ↦ chase.2 ⟨p, by omega⟩⟩
  | _ + 1, _ + 1, 0 =>
    let chase := chaseZeroColFL t d e (ρ.sub 0)
    ⟨t, by omega, by omega, chase.1, fun p ↦ chase.2 ⟨p, by omega⟩⟩
  | n'' + 1, r'' + 1, m'' + 1 =>
    if _h01 : if hm'' : 0 < m'' then B₁.gBar 0 ⟨1, Nat.succ_lt_succ hm''⟩ = 0 else False then
      let chase := chaseZeroColFL t d e (ρ.sub 1)
      twoFactorDeflateLoopFL t (n'' + 1) (r'' + 1) m'' htn1 (by omega)
        B₂ (deleteColBDFL (0 : Fin (m'' + 1)) B₁ (ρ.sub 2)) chase.1 chase.2 (ρ.sub 3)
    else
      let B₁' := rightOrthogElimRowAfterSecondBDFL B₁ (ρ.sub 4)
      let d_new := flMul (B₂.g 0 0) (B₁'.g 0 0) ((ρ.sub 6).pert 0)
      if d_new = 0 then
        let chase := chaseZeroColFL t d e (ρ.sub 5)
        twoFactorDeflateLoopFL t n'' r'' m'' (by omega) (by omega)
          B₂.peelTopLeft B₁'.peelTopLeft chase.1 chase.2 (ρ.sub 8)
      else
        let e_new := if hm : 0 < m'' then
          flMul d_new (B₁'.g 0 ⟨1, Nat.succ_lt_succ hm⟩) ((ρ.sub 7).pert 0) else 0
        twoFactorDeflateLoopFL (t + 1) n'' r'' m'' (by omega) (by omega)
          B₂.peelTopLeft B₁'.peelTopLeft (Fin.snoc d d_new) (Fin.snoc e e_new) (ρ.sub 8)
termination_by 3 * lim
decreasing_by
  · exact show 3 * ((n'' + 1) + (r'' + 1) + m'') + 2 < 3 * lim by omega
  · exact show 3 * (n'' + r'' + m'') + 2 < 3 * lim by omega
  · exact show 3 * (n'' + r'' + m'') + 2 < 3 * lim by omega

private def twoFactorDeflateMidFL {n₀ n_K : ℕ}
    (t lim n1 r2 m' : ℕ) (hbound : n1 + r2 + m' ≤ lim)
    (htn1 : t + n1 ≤ n₀) (htm : t + m' ≤ n_K)
    (B₂ : BDRep n1 r2 ℝ) (B₁ : BDRep r2 m' ℝ)
    (d e : Fin t → ℝ) (ρ : RoundEnv) : DeflationFLOutput n₀ n_K :=
  if hn1 : n1 = 0 then
    let chase := chaseZeroColFL t d e (ρ.sub 0)
    ⟨t, by omega, by omega, chase.1, fun p ↦ chase.2 ⟨p, by omega⟩⟩
  else
    let inner3 := deleteZeroInnerColsRowBD2FL r2 r2 B₂ B₁ (ρ.sub 1)
    let r3 := inner3.1
    if hr01 : if hr3 : 2 ≤ r3 then inner3.2.1.gBar ⟨0, Nat.pos_of_ne_zero hn1⟩
        ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hr3⟩ = 0 else False then
      have hr3_ge2 : 2 ≤ r3 := by
        by_contra hnot; rw [dite_eq_right hnot] at hr01; exact hr01
      twoFactorDeflateLoopFL t n1 (r3 - 1) m' htn1 htm
        (deleteColBDFL (⟨0, by omega⟩ : Fin r3) inner3.2.1 (ρ.sub 2))
        (deleteRowBDFL (⟨0, by omega⟩ : Fin r3) inner3.2.2 (ρ.sub 3)) d e (ρ.sub 4)
    else
      let B₂'' := inner3.2.1.zeroFirstRowFrom 1
      let B₁'' := absorbRowElimLeftBDFL inner3.2.1 inner3.2.2 (ρ.sub 5)
      let step4 := deleteZeroColsFromFirstRowBDFL m' m' B₁'' (ρ.sub 6)
      have hm3_le : step4.1 ≤ m' := deleteZeroColsFromFirstRowBDFL_le m' m' B₁'' (ρ.sub 6)
      have hr3_le : r3 ≤ r2 := (deleteZeroInnerColsRowBD2FL_bounds r2 r2 B₂ B₁ (ρ.sub 1)).1
      twoFactorDeflateBranchFL t lim n1 r3 step4.1 (by omega) htn1 (by omega)
        B₂'' step4.2 d e (ρ.sub 7)
termination_by 3 * lim + 1
decreasing_by
  · have hr3_le : inner3.1 ≤ r2 := (deleteZeroInnerColsRowBD2FL_bounds r2 r2 B₂ B₁ (ρ.sub 1)).1
    exact show 3 * (n1 + (inner3.1 - 1) + m') + 2 < 3 * lim + 1 by omega
  · exact show 3 * lim < 3 * lim + 1 by omega

private def twoFactorDeflateLoopFL {n₀ n_K : ℕ} :
    ∀ (t n' r' m' : ℕ), t + n' ≤ n₀ → t + m' ≤ n_K →
      BDRep n' r' ℝ → BDRep r' m' ℝ → (Fin t → ℝ) → (Fin t → ℝ) → RoundEnv →
      DeflationFLOutput n₀ n_K
  | t, 0, _, 0, htn, htm, _, _, d, e, _ =>
    ⟨t, by omega, by omega, d, fun p ↦ e ⟨p, by omega⟩⟩
  | t, 0, _, _ + 1, _, htm, _, _, d, e, ρ =>
    let chase := chaseZeroColFL t d e (ρ.sub 0)
    ⟨t, by omega, by omega, chase.1, fun p ↦ chase.2 ⟨p, by omega⟩⟩
  | t, _ + 1, _, 0, htn, htm, _, _, d, e, _ =>
    ⟨t, by omega, by omega, d, fun p ↦ e ⟨p, by omega⟩⟩
  | t, _ + 1, 0, _ + 1, htn, htm, _, _, d, e, ρ =>
    let chase := chaseZeroColFL t d e (ρ.sub 0)
    ⟨t, by omega, by omega, chase.1, fun p ↦ chase.2 ⟨p, by omega⟩⟩
  | t, n' + 1, r' + 1, m' + 1, htn, htm, B₂, B₁, d, e, ρ =>
    let inner1 := deleteZeroInnerRowsColBDFL (r' + 1) (r' + 1) B₂ B₁ (ρ.sub 1)
    let B₁' := inner1.2.2.zeroFirstCol
    let B₂'' := absorbColElimRightBDFL inner1.2.1 inner1.2.2 (ρ.sub 2)
    let step2 := deleteZeroRowsFromFirstColBDFL (n' + 1) (n' + 1) B₂'' (ρ.sub 3)
    have hn1_le : step2.1 ≤ n' + 1 :=
      deleteZeroRowsFromFirstColBDFL_le (n' + 1) (n' + 1) B₂'' (ρ.sub 3)
    have hr1_le : inner1.1 ≤ r' + 1 :=
      (deleteZeroInnerRowsColBDFL_bounds (r' + 1) (r' + 1) B₂ B₁ (ρ.sub 1)).1
    let B₂_1 := leftOrthogElimColBDFL step2.2 (ρ.sub 4)
    twoFactorDeflateMidFL t (n' + 1 + (r' + 1) + (m' + 1)) step2.1 inner1.1 (m' + 1) (by omega)
      (by omega) htm B₂_1 B₁' d e (ρ.sub 5)
termination_by _ n' r' m' => 3 * (n' + r' + m') + 2
decreasing_by
  exact show 3 * (n' + 1 + (r' + 1) + (m' + 1)) + 1 < 3 * (n' + 1 + (r' + 1) + (m' + 1)) + 2 by
    omega
end

/-- **Floating-point Section 4.2 two-factor deflation (`twoFactorDeflateFL`).** Given two
condensed representations `B₂ : BDRep n₀ r ℝ` and `B₁ : BDRep r n_K ℝ` and rounding tape `ρ`,
computes positive core diagonal `d`, nonnegative superdiagonal `e`, and deflated rank `rBar`. -/
def twoFactorDeflateFL {n₀ r n_K : ℕ} (B₂ : BDRep n₀ r ℝ) (B₁ : BDRep r n_K ℝ) (ρ : RoundEnv) :
    DeflationFLOutput n₀ n_K :=
  twoFactorDeflateLoopFL 0 n₀ r n_K (by omega) (by omega) B₂ B₁ Fin.elim0 Fin.elim0 ρ

/-- Loop unit cost budget per outer deflation step. -/
@[expose] def twoFactorLoopUnit (n₀ r_max n_K : ℕ) : ℕ :=
  300 * (n₀ + n_K + 2) * (r_max + 1) + 8 * r_max * r_max + 2

/-- Definitional expansion of `twoFactorLoopUnit`. -/
theorem twoFactorLoopUnit_def (n₀ r_max n_K : ℕ) :
    twoFactorLoopUnit n₀ r_max n_K =
      300 * (n₀ + n_K + 2) * (r_max + 1) + 8 * r_max * r_max + 2 := rfl

private def twoFactorMidUnit (n₀ r_max n_K : ℕ) : ℕ :=
  162 * (n₀ + n_K + 2) * (r_max + 1) + 8 * r_max * r_max + 2

private def twoFactorBranchUnit (n₀ r_max n_K : ℕ) : ℕ :=
  102 * (n₀ + n_K + 2) * (r_max + 1) + 8 * r_max * r_max + 2

private def twoFactorPotWith (n₀ r_max n_K n' r' m' u : ℕ) : ℕ :=
  60 * n₀ * (r_max + 1) * n' +
  (60 * r_max * (n₀ + n_K + 2) + twoFactorLoopUnit n₀ r_max n_K) * r' +
  (60 * n_K * (r_max + 1) + twoFactorLoopUnit n₀ r_max n_K) * m' +
  (8 * r_max * r_max + u)

/-- Linear potential function bounding the cumulative rounding-step count of
`twoFactorDeflateLoopFL`. -/
@[expose] def twoFactorPot (n₀ r_max n_K n' r' m' : ℕ) : ℕ :=
  60 * n₀ * (r_max + 1) * n' +
  (60 * r_max * (n₀ + n_K + 2) + twoFactorLoopUnit n₀ r_max n_K) * r' +
  (60 * n_K * (r_max + 1) + twoFactorLoopUnit n₀ r_max n_K) * m' +
  (8 * r_max * r_max + twoFactorLoopUnit n₀ r_max n_K)

/-- Definitional expansion of `twoFactorPot`. -/
theorem twoFactorPot_def (n₀ r_max n_K n' r' m' : ℕ) :
    twoFactorPot n₀ r_max n_K n' r' m' =
      60 * n₀ * (r_max + 1) * n' +
      (60 * r_max * (n₀ + n_K + 2) + twoFactorLoopUnit n₀ r_max n_K) * r' +
      (60 * n_K * (r_max + 1) + twoFactorLoopUnit n₀ r_max n_K) * m' +
      (8 * r_max * r_max + twoFactorLoopUnit n₀ r_max n_K) := rfl

end TwoFactorDeflationFLDef

/-! ### 3. Stage Helpers and Potential Transition Inequalities -/

section TwoFactorFLHelpers

private lemma two_mul_lt_one_of_le {a b : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hab : a ≤ b)
    (hb : 2 * (b : ℝ) * μ < 1) : 2 * (a : ℝ) * μ < 1 := by
  have h : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  nlinarith

private lemma svRelApprox_compose {n₀ n_K N₁ N₂ N : ℕ} {μ : ℝ}
    {M₁ M₂ M₃ : Matrix (Fin n₀) (Fin n_K) ℝ} (hμ0 : 0 ≤ μ) (hsum : N₁ + N₂ ≤ N)
    (h2N : 2 * (N : ℝ) * μ < 1)
    (h12 : M₂.rank = M₁.rank ∧ ∀ i : Fin (min n₀ n_K), SVRelApprox N₁ μ
      ((M₁.toEuclideanLin).singularValues i) ((M₂.toEuclideanLin).singularValues i))
    (h23 : M₃.rank = M₂.rank ∧ ∀ i : Fin (min n₀ n_K), SVRelApprox N₂ μ
      ((M₂.toEuclideanLin).singularValues i) ((M₃.toEuclideanLin).singularValues i)) :
    M₃.rank = M₁.rank ∧ ∀ i : Fin (min n₀ n_K), SVRelApprox N μ
      ((M₁.toEuclideanLin).singularValues i) ((M₃.toEuclideanLin).singularValues i) :=
  ⟨h23.1.trans h12.1, fun i ↦
    ((h12.2 i).trans hμ0 (two_mul_lt_one_of_le hμ0 hsum h2N) (h23.2 i)).mono hsum hμ0 h2N⟩

private lemma done_stageMatrix_eq {n₀ n_K t n' m' : ℕ}
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K) (d e : Fin t → ℝ)
    (A_trail : Matrix (Fin n') (Fin m') ℝ)
    (he_last : ∀ ht : 0 < t, e ⟨t - 1, by omega⟩ = 0)
    (hdone : n' = 0 ∨ m' = 0 ∨ A_trail = 0) :
    let out : DeflationFLOutput n₀ n_K :=
      ⟨t, by omega, by omega, d, fun p ↦ e ⟨p, by omega⟩⟩
    out.stageMatrix = deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail := by
  intro out; ext i j; dsimp only [out]
  rw [DeflationFLOutput.stageMatrix_def, deflateStageMatrix_apply, deflateStageMatrix_apply]
  by_cases hi : (i : ℕ) < t
  · rw [dite_eq_left hi, dite_eq_left hi]
    by_cases hj1 : (j : ℕ) = (i : ℕ)
    · simp [hj1]
    · by_cases hj2 : (j : ℕ) = (i : ℕ) + 1
      · simp only [ite_eq_right hj1, ite_eq_left hj2]
        by_cases hlt : (i : ℕ) < t - 1
        · rw [dite_eq_left hlt]
        · have ht_pos : 0 < t := by omega
          have hfin : (⟨(i : ℕ), hi⟩ : Fin t) = ⟨t - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [dite_eq_right hlt, hfin, he_last ht_pos]
      · simp [hj1, hj2]
  · rw [dite_eq_right hi, dite_eq_right hi, dite_eq_right (by omega : ¬(i : ℕ) < t + 0)]
    by_cases hi' : (i : ℕ) < t + n'
    · rw [dite_eq_left hi']
      by_cases hj' : t ≤ (j : ℕ) ∧ (j : ℕ) < t + m'
      · rw [dite_eq_left hj']
        rcases hdone with rfl | rfl | hz <;> first | omega | simp [hz]
      · rw [dite_eq_right hj']
    · rw [dite_eq_right hi']

private lemma unchased_done_spec {n₀ n_K t n' m' N_rem : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ)
    (h2N : 2 * (N_rem : ℝ) * μ < 1) (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    (d e : Fin t → ℝ) (A_trail : Matrix (Fin n') (Fin m') ℝ)
    (hd : ∀ p, 0 < d p) (he : ∀ p, 0 ≤ e p)
    (he_last : ∀ ht : 0 < t, e ⟨t - 1, by omega⟩ = 0)
    (hdone : n' = 0 ∨ m' = 0) :
    let out : DeflationFLOutput n₀ n_K :=
      ⟨t, by omega, by omega, d, fun p ↦ e ⟨p, by omega⟩⟩
    let M_in := deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail
    (∀ p, 0 < out.d p) ∧ (∀ p, 0 ≤ out.e p) ∧ out.rBar = M_in.rank ∧
      ∀ i : Fin (min n₀ n_K), SVRelApprox N_rem μ ((M_in.toEuclideanLin).singularValues i)
        ((out.stageMatrix.toEuclideanLin).singularValues i) := by
  intro out M_in
  have hst : out.stageMatrix = M_in :=
    done_stageMatrix_eq htn htm d e A_trail he_last (hdone.imp id Or.inl)
  have hrank : t = M_in.rank :=
    (((deflateStageMatrix_done htn htm d e A_trail hdone he_last).2.2.2 hd).2).symm
  exact ⟨hd, fun (p : Fin (t - 1)) ↦ he ⟨p, by omega⟩, hrank, fun i ↦ by
    rw [hst]; exact (SVRelApprox.refl μ _).mono (Nat.zero_le _) hμ0 h2N⟩

private lemma chaseZeroColFL_stage_sv {n₀ n_K t n' m' : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    (h2N : 2 * ((8 * t * t : ℕ) : ℝ) * μ < 1)
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K) (ht1 : t + 1 ≤ n_K)
    (d e : Fin t → ℝ) (A_trail : Matrix (Fin n') (Fin m') ℝ)
    (hd : ∀ p, 0 < d p) (he : ∀ p, 0 ≤ e p) (hA_cn : A_trail.IsTotallyNonnegRect)
    (hcol0 : ∀ (r : Fin n') (hm' : 0 < m'), A_trail r ⟨0, hm'⟩ = 0) :
    let chase := chaseZeroColFL t d e ρ
    let M_in := deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail
    let M_out := deflateStageMatrix n₀ n_K t n' m' htn htm chase.1 chase.2 A_trail
    ((∀ p, 0 < chase.1 p) ∧ (∀ p, 0 ≤ chase.2 p) ∧
      (∀ ht : 0 < t, chase.2 ⟨t - 1, by omega⟩ = 0)) ∧
      M_out.rank = M_in.rank ∧ ∀ i : Fin (min n₀ n_K), SVRelApprox (8 * t * t) μ
        ((M_in.toEuclideanLin).singularValues i) ((M_out.toEuclideanLin).singularValues i) := by
  have hexact := chaseZeroCol_spec htn htm ht1 d e A_trail hd he hcol0
  have hfl := chaseZeroColFL_spec hμ0 hμ1 hρ ht1 hd he
  rcases hch : chaseZeroCol n_K t ht1 d e with ⟨d', e', R_chase⟩
  rcases hcfl : chaseZeroColFL t d e ρ with ⟨dHat, eHat⟩
  rw [hch] at hexact hfl; rw [hcfl] at hfl
  rcases hexact with ⟨hR_orth, hd', he', _, _, hmul, _⟩
  rcases hfl with ⟨hsign, _, hstage_pert, _⟩
  have hR_unit : IsUnit R_chase.det := IsUnit.of_mul_eq_one R_chaseᵀ.det (by
    rw [← Matrix.det_mul, (Matrix.mem_orthogonalGroup_iff (Fin n_K) ℝ).mp hR_orth, Matrix.det_one])
  have hmid_cn : (deflateStageMatrix n₀ n_K t n' m' htn htm d' e' A_trail).IsTotallyNonnegRect :=
    deflateStageMatrix_isTotallyNonnegRect htn htm (fun p ↦ (hd' p).le) he' hA_cn
  obtain ⟨hrank, hsv⟩ :=
    SVRelApprox.of_minorPerturb hμ0 h2N hmid_cn (hstage_pert htn htm hA_cn)
  refine ⟨hsign, hrank.trans (by
      rw [← hmul, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hR_unit]),
    fun i ↦ ?_⟩
  have hsi := hsv i; rwa [← hmul, singularValues_mul_orthogonal_eq _ hR_orth] at hsi

private lemma chased_done_spec {n₀ n_K t n' m' N_rem : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ) (h8 : 8 * t * t ≤ N_rem)
    (h2N : 2 * (N_rem : ℝ) * μ < 1) (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    (ht1 : t + 1 ≤ n_K) (d e : Fin t → ℝ) (A_trail : Matrix (Fin n') (Fin m') ℝ)
    (hd : ∀ p, 0 < d p) (he : ∀ p, 0 ≤ e p) (hA_cn : A_trail.IsTotallyNonnegRect)
    (hdone : n' = 0 ∨ m' = 0 ∨ A_trail = 0) :
    let chase := chaseZeroColFL t d e ρ
    let out : DeflationFLOutput n₀ n_K :=
      ⟨t, by omega, by omega, chase.1, fun p ↦ chase.2 ⟨p, by omega⟩⟩
    let M_in := deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail
    (∀ p, 0 < out.d p) ∧ (∀ p, 0 ≤ out.e p) ∧ out.rBar = M_in.rank ∧
      ∀ i : Fin (min n₀ n_K), SVRelApprox N_rem μ ((M_in.toEuclideanLin).singularValues i)
        ((out.stageMatrix.toEuclideanLin).singularValues i) := by
  have hcol0 : ∀ (r : Fin n') (hm' : 0 < m'), A_trail r ⟨0, hm'⟩ = 0 := fun r hm' ↦ by
    rcases hdone with rfl | rfl | hz <;>
      first | exact Fin.elim0 r | exact absurd hm' (Nat.not_lt_zero 0) | simp [hz]
  obtain ⟨⟨hdH, heH, heH_last⟩, hrank, hsv⟩ := chaseZeroColFL_stage_sv hμ0 hμ1 hρ
    (two_mul_lt_one_of_le hμ0 h8 h2N) htn htm ht1 d e A_trail hd he hA_cn hcol0
  set chase := chaseZeroColFL t d e ρ
  let out : DeflationFLOutput n₀ n_K :=
    ⟨t, by omega, by omega, chase.1, fun p ↦ chase.2 ⟨p, by omega⟩⟩
  have hst : out.stageMatrix =
      deflateStageMatrix n₀ n_K t n' m' htn htm chase.1 chase.2 A_trail :=
    done_stageMatrix_eq htn htm chase.1 chase.2 A_trail heH_last hdone
  have hdone_rank : t = (deflateStageMatrix n₀ n_K t n' m' htn htm chase.1 chase.2 A_trail).rank :=
    hst ▸ (out.stageMatrix_rank hdH (fun (p : Fin (t - 1)) ↦ heH ⟨p, by omega⟩)).symm
  exact ⟨hdH, fun (p : Fin (t - 1)) ↦ heH ⟨p, by omega⟩, hdone_rank.trans hrank,
    fun i ↦ by rw [hst]; exact (hsv i).mono h8 hμ0 h2N⟩

private lemma innerDelete_hr01_step {n₀ n_K t n1 r3 m' : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ) (htn : t + n1 ≤ n₀) (htm : t + m' ≤ n_K)
    (h2N : 2 * ((60 * (r3 - 1) * (n1 + m' + 2) : ℕ) : ℝ) * μ < 1)
    {d e : Fin t → ℝ} (hd : ∀ q, 0 ≤ d q) (he : ∀ q, 0 ≤ e q) (p : Fin r3)
    {B₂₀ B₂ : BDRep n1 r3 ℝ} {B₁₀ B₁ : BDRep r3 m' ℝ}
    (hB₂₀ : B₂₀.IsNonneg) (hB₂₀_u : B₂₀.IsUnitNormalized) (hps₂ : B₂₀.PosScaled B₂)
    (hB₁₀ : B₁₀.IsNonneg) (hB₁₀_u : B₁₀.IsUnitNormalized) (hps₁ : B₁₀.PosScaled B₁)
    (hp0 : ∀ i : Fin n1, B₂.eval i p = 0) :
    let B₂'₀ := deleteColBDFL p B₂₀ RoundEnv.zero; let B₁'₀ := deleteRowBDFL p B₁₀ RoundEnv.zero
    let B₂' := deleteColBDFL p B₂ (ρ.sub 2); let B₁' := deleteRowBDFL p B₁ (ρ.sub 3)
    let M_in := deflateStageMatrix n₀ n_K t n1 m' htn htm d e (B₂.eval * B₁.eval)
    let M_out := deflateStageMatrix n₀ n_K t n1 m' htn htm d e (B₂'.eval * B₁'.eval)
    B₂'₀.IsNonneg ∧ B₂'₀.IsUnitNormalized ∧ B₂'₀.PosScaled B₂' ∧
      B₁'₀.IsNonneg ∧ B₁'₀.IsUnitNormalized ∧ B₁'₀.PosScaled B₁' ∧
      M_out.rank = M_in.rank ∧ ∀ i : Fin (min n₀ n_K), SVRelApprox (60 * (r3 - 1) * (n1 + m' + 2)) μ
        ((M_in.toEuclideanLin).singularValues i) ((M_out.toEuclideanLin).singularValues i) := by
  obtain ⟨h20_nn, h20_u, _, h2_ps, _, h2_pert⟩ :=
    deleteColBDFL_spec p hμ0 hμ1 (hρ.sub 2) hB₂₀ hB₂₀_u hps₂
  obtain ⟨h10_nn, h10_u, _, h1_ps, _, h1_pert⟩ :=
    deleteRowBDFL_spec p hμ0 hμ1 (hρ.sub 3) hB₁₀ hB₁₀_u hps₁
  have h2_cn : (deleteCol p B₂.eval).IsTotallyNonnegRect :=
    (B₂.isTotallyNonnegRect (hps₂.isNonneg hB₂₀)).submatrix
      strictMono_id (complOrderEmb (singleOrderEmb p)).strictMono
  have h1_cn : (deleteRow p B₁.eval).IsTotallyNonnegRect :=
    (B₁.isTotallyNonnegRect (hps₁.isNonneg hB₁₀)).submatrix
      (complOrderEmb (singleOrderEmb p)).strictMono strictMono_id
  have hmul := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1 h2_cn h1_cn h2_pert h1_pert
  rw [innerProduct_deleteCol_deleteRow_eq B₂.eval B₁.eval p (Or.inr hp0),
    show 60 * (r3 - 1) * (n1 + 1) + 60 * (r3 - 1) * (m' + 1) =
      60 * (r3 - 1) * (n1 + m' + 2) by ring] at hmul
  have hAB_cn : (B₂.eval * B₁.eval).IsTotallyNonnegRect :=
    (B₂.isTotallyNonnegRect (hps₂.isNonneg hB₂₀)).mul
      (B₁.isTotallyNonnegRect (hps₁.isNonneg hB₁₀))
  obtain ⟨hrank, hsv⟩ := sv_rank_of_minor_pert hμ0 hμ1 h2N htn htm hd he hAB_cn hmul
  exact ⟨h20_nn, h20_u, h2_ps, h10_nn, h10_u, h1_ps, hrank, hsv⟩

private lemma mul4_le {k a b c d e : ℕ} (hb : b ≤ d) (hc : c ≤ e) :
    k * a * b * c ≤ k * d * e * a :=
  calc k * a * b * c = k * a * (b * c) := by ring
    _ ≤ k * a * (d * e) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hb hc)
    _ = k * d * e * a := by ring

private lemma twoFactorPot_loop_to_mid {n₀ r_max n_K n' r' m' n1 r2 : ℕ}
    (hn1 : n1 ≤ n' + 1) (hr2 : r2 ≤ r' + 1) (hr_max : r' + 1 ≤ r_max)
    (hn0 : n' + 1 ≤ n₀) (hmK : m' + 1 ≤ n_K) :
    60 * ((r' + 1) - r2) * (r' + 1) * (n' + 1 + (m' + 1) + 2) +
      (r2 - 1) * (60 * (n' + 1 + 1)) + 60 * ((n' + 1) - n1) * (n' + 1) * (r2 + 1) +
      78 * n1 * (r2 + 1) +
      twoFactorPotWith n₀ r_max n_K n1 r2 (m' + 1) (twoFactorMidUnit n₀ r_max n_K) ≤
    twoFactorPot n₀ r_max n_K (n' + 1) (r' + 1) (m' + 1) := by
  have h1 : 60 * ((r' + 1) - r2) * (r' + 1) * (n' + 1 + (m' + 1) + 2) ≤
      60 * r_max * (n₀ + n_K + 2) * ((r' + 1) - r2) := mul4_le hr_max (by omega)
  have h2 : (r2 - 1) * (60 * (n' + 1 + 1)) ≤ 60 * (n₀ + n_K + 2) * (r_max + 1) :=
    (Nat.mul_le_mul (show r2 - 1 ≤ r_max + 1 by omega)
      (Nat.mul_le_mul_left 60 (show n' + 1 + 1 ≤ n₀ + n_K + 2 by omega))).trans_eq (by ring)
  have h3 : 60 * ((n' + 1) - n1) * (n' + 1) * (r2 + 1) ≤
      60 * n₀ * (r_max + 1) * ((n' + 1) - n1) := mul4_le hn0 (by omega)
  have h4 : 78 * n1 * (r2 + 1) ≤ 78 * (n₀ + n_K + 2) * (r_max + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 78 (by omega)) (by omega)
  have h5 : 60 * r_max * (n₀ + n_K + 2) * ((r' + 1) - r2) ≤
      (60 * r_max * (n₀ + n_K + 2) + twoFactorLoopUnit n₀ r_max n_K) * ((r' + 1) - r2) :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hu : twoFactorMidUnit n₀ r_max n_K + 60 * (n₀ + n_K + 2) * (r_max + 1) +
      78 * (n₀ + n_K + 2) * (r_max + 1) = twoFactorLoopUnit n₀ r_max n_K := by
    dsimp only [twoFactorMidUnit, twoFactorLoopUnit]; ring
  have hr_eq : r' + 1 = r2 + ((r' + 1) - r2) := by omega
  have hn_eq : n' + 1 = n1 + ((n' + 1) - n1) := by omega
  dsimp only [twoFactorPot, twoFactorPotWith]
  conv_rhs => rw [hr_eq, hn_eq, Nat.mul_add _ n1, Nat.mul_add _ r2]
  linarith

private lemma twoFactorPot_mid_del_le {n₀ r_max n_K n1 r2 r3 m' : ℕ}
    (hr2_max : r2 ≤ r_max) (hn1 : n1 ≤ n₀) (hmK : m' ≤ n_K) :
    60 * (r2 - r3) * r2 * (n1 + m' + 2) ≤
      twoFactorPotWith n₀ r_max n_K n1 r2 m' (twoFactorMidUnit n₀ r_max n_K) := by
  have h1 : 60 * (r2 - r3) * r2 * (n1 + m' + 2) ≤ 60 * r_max * (n₀ + n_K + 2) * r2 :=
    (mul4_le hr2_max (by omega)).trans (Nat.mul_le_mul_left _ (Nat.sub_le r2 r3))
  dsimp only [twoFactorPotWith]; rw [Nat.add_mul (60 * r_max * (n₀ + n_K + 2))]; omega

private lemma twoFactorPot_mid_to_hr01 {n₀ r_max n_K n1 r2 r3 m' : ℕ}
    (hr3_ge2 : 2 ≤ r3) (hr3_le : r3 ≤ r2) (hr2_max : r2 ≤ r_max)
    (hn1 : n1 ≤ n₀) (hmK : m' ≤ n_K) :
    60 * (r2 - r3) * r2 * (n1 + m' + 2) + 60 * (r3 - 1) * (n1 + m' + 2) +
      twoFactorPot n₀ r_max n_K n1 (r3 - 1) m' ≤
    twoFactorPotWith n₀ r_max n_K n1 r2 m' (twoFactorMidUnit n₀ r_max n_K) := by
  have h1 : 60 * (r2 - r3) * r2 * (n1 + m' + 2) ≤ 60 * r_max * (n₀ + n_K + 2) * (r2 - r3) :=
    mul4_le hr2_max (by omega)
  have h2 : 60 * (r3 - 1) * (n1 + m' + 2) ≤ 60 * r_max * (n₀ + n_K + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 60 (by omega)) (by omega)
  have h3 : 60 * r_max * (n₀ + n_K + 2) * (r2 - r3) ≤
      (60 * r_max * (n₀ + n_K + 2) + twoFactorLoopUnit n₀ r_max n_K) * (r2 - r3) :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hr_eq : r2 = (r3 - 1) + ((r2 - r3) + 1) := by omega
  dsimp only [twoFactorPot, twoFactorPotWith]
  conv_rhs => rw [hr_eq, Nat.mul_add _ (r3 - 1), Nat.mul_add _ (r2 - r3), Nat.mul_one]
  linarith

private lemma twoFactorPot_mid_to_branch {n₀ r_max n_K n1 r2 r3 m' m3 : ℕ}
    (hr3_le : r3 ≤ r2) (hr2_max : r2 ≤ r_max) (hm3_le : m3 ≤ m')
    (hn1 : n1 ≤ n₀) (hmK : m' ≤ n_K) :
    60 * (r2 - r3) * r2 * (n1 + m' + 2) + (r3 - 1) * (60 * (m' + 1)) +
      60 * (m' - m3) * m' * (r3 + 1) +
      twoFactorPotWith n₀ r_max n_K n1 r3 m3 (twoFactorBranchUnit n₀ r_max n_K) ≤
    twoFactorPotWith n₀ r_max n_K n1 r2 m' (twoFactorMidUnit n₀ r_max n_K) := by
  have h1 : 60 * (r2 - r3) * r2 * (n1 + m' + 2) ≤ 60 * r_max * (n₀ + n_K + 2) * (r2 - r3) :=
    mul4_le hr2_max (by omega)
  have h2 : (r3 - 1) * (60 * (m' + 1)) ≤ 60 * (n₀ + n_K + 2) * (r_max + 1) :=
    (Nat.mul_le_mul (show r3 - 1 ≤ r_max + 1 by omega)
      (Nat.mul_le_mul_left 60 (show m' + 1 ≤ n₀ + n_K + 2 by omega))).trans_eq (by ring)
  have h3 : 60 * (m' - m3) * m' * (r3 + 1) ≤ 60 * n_K * (r_max + 1) * (m' - m3) :=
    mul4_le hmK (by omega)
  have h4 : 60 * r_max * (n₀ + n_K + 2) * (r2 - r3) ≤
      (60 * r_max * (n₀ + n_K + 2) + twoFactorLoopUnit n₀ r_max n_K) * (r2 - r3) :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have h5 : 60 * n_K * (r_max + 1) * (m' - m3) ≤
      (60 * n_K * (r_max + 1) + twoFactorLoopUnit n₀ r_max n_K) * (m' - m3) :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hu : twoFactorBranchUnit n₀ r_max n_K + 60 * (n₀ + n_K + 2) * (r_max + 1) =
      twoFactorMidUnit n₀ r_max n_K := by
    dsimp only [twoFactorBranchUnit, twoFactorMidUnit]; ring
  have hr_eq : r2 = r3 + (r2 - r3) := by omega
  have hm_eq : m' = m3 + (m' - m3) := by omega
  dsimp only [twoFactorPotWith]
  conv_rhs => rw [hr_eq, hm_eq, Nat.mul_add _ r3, Nat.mul_add _ m3]
  linarith

private lemma twoFactorPot_branch_h01 {n₀ r_max n_K t n'' r'' m'' : ℕ}
    (htr : t + (r'' + 1) ≤ r_max) (hmK : m'' + 1 ≤ n_K) :
    8 * t * t + 60 * m'' * (r'' + 1 + 1) +
      twoFactorPot n₀ r_max n_K (n'' + 1) (r'' + 1) m'' ≤
    twoFactorPotWith n₀ r_max n_K (n'' + 1) (r'' + 1) (m'' + 1)
      (twoFactorBranchUnit n₀ r_max n_K) := by
  have htt : 8 * t * t ≤ 8 * r_max * r_max :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) (by omega)
  have hcol : 60 * m'' * (r'' + 1 + 1) ≤ 60 * n_K * (r_max + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 60 (by omega)) (by omega)
  dsimp only [twoFactorPot, twoFactorPotWith, twoFactorBranchUnit]
  conv_rhs => rw [Nat.mul_add _ m'']; simp only [Nat.mul_one]
  omega

private lemma twoFactorPot_branch_d0 {n₀ r_max n_K t n'' r'' m'' : ℕ}
    (htr : t + (r'' + 1) ≤ r_max) (hmK : m'' + 1 ≤ n_K) :
    80 * (m'' + 1) * (r'' + 1 + 1) + 8 * t * t +
      twoFactorPot n₀ r_max n_K n'' r'' m'' ≤
    twoFactorPotWith n₀ r_max n_K (n'' + 1) (r'' + 1) (m'' + 1)
      (twoFactorBranchUnit n₀ r_max n_K) := by
  have htt : 8 * t * t ≤ 8 * r_max * r_max :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) (by omega)
  have h80 : 80 * (m'' + 1) * (r'' + 1 + 1) ≤ 80 * (n₀ + n_K + 2) * (r_max + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 80 (by omega)) (by omega)
  have h102 : 80 * (n₀ + n_K + 2) * (r_max + 1) ≤ 102 * (n₀ + n_K + 2) * (r_max + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  dsimp only [twoFactorPot, twoFactorPotWith, twoFactorBranchUnit]
  conv_rhs => rw [Nat.mul_add _ n'', Nat.mul_add _ r'', Nat.mul_add _ m'']; simp only [Nat.mul_one]
  omega

private lemma twoFactorPot_branch_dpos {n₀ r_max n_K n'' r'' m'' : ℕ}
    (hr_max : r'' + 1 ≤ r_max) (hmK : m'' + 1 ≤ n_K) :
    80 * (m'' + 1) * (r'' + 1 + 1) + 2 + twoFactorPot n₀ r_max n_K n'' r'' m'' ≤
    twoFactorPotWith n₀ r_max n_K (n'' + 1) (r'' + 1) (m'' + 1)
      (twoFactorBranchUnit n₀ r_max n_K) := by
  have h80 : 80 * (m'' + 1) * (r'' + 1 + 1) ≤ 80 * (n₀ + n_K + 2) * (r_max + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 80 (by omega)) (by omega)
  have h102 : 80 * (n₀ + n_K + 2) * (r_max + 1) ≤ 102 * (n₀ + n_K + 2) * (r_max + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  dsimp only [twoFactorPot, twoFactorPotWith, twoFactorBranchUnit]
  conv_rhs => rw [Nat.mul_add _ n'', Nat.mul_add _ r'', Nat.mul_add _ m'']; simp only [Nat.mul_one]
  omega

private lemma twoFactorPot_base_chase {n₀ r_max n_K t n' r' m' u : ℕ} (htr : t ≤ r_max) :
    8 * t * t ≤ twoFactorPotWith n₀ r_max n_K n' r' m' u := by
  have htt : 8 * t * t ≤ 8 * r_max * r_max := Nat.mul_le_mul (Nat.mul_le_mul_left 8 htr) htr
  dsimp only [twoFactorPotWith]; omega

private lemma twoFactorPot_loop_chase {n₀ r_max n_K t n' r' m' : ℕ} (htr : t ≤ r_max) :
    8 * t * t ≤ twoFactorPot n₀ r_max n_K n' r' m' :=
  twoFactorPot_base_chase htr

private lemma branch_h01_step {n₀ n_K t n'' r'' m'' : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    (htn1 : t + (n'' + 1) ≤ n₀) (htm3 : t + (m'' + 1) ≤ n_K) (ht_chase : t + 1 ≤ n_K)
    (h2N : 2 * ((8 * t * t + 60 * m'' * (r'' + 1 + 1) : ℕ) : ℝ) * μ < 1)
    {B₂₀ B₂ : BDRep (n'' + 1) (r'' + 1) ℝ} {B₁₀ B₁ : BDRep (r'' + 1) (m'' + 1) ℝ}
    (hB₂₀ : B₂₀.IsNonneg) (hps₂ : B₂₀.PosScaled B₂)
    (hB₁₀ : B₁₀.IsNonneg) (hB₁₀_u : B₁₀.IsUnitNormalized) (hps₁ : B₁₀.PosScaled B₁)
    (d e : Fin t → ℝ) (hd : ∀ p, 0 < d p) (he : ∀ p, 0 ≤ e p)
    (hm'' : 0 < m'') (hg01 : B₁.gBar 0 ⟨1, Nat.succ_lt_succ hm''⟩ = 0) :
    let chase := chaseZeroColFL t d e (ρ.sub 1)
    let B₁'₀ := deleteColBDFL (0 : Fin (m'' + 1)) B₁₀ RoundEnv.zero
    let B₁' := deleteColBDFL (0 : Fin (m'' + 1)) B₁ (ρ.sub 2)
    let M_in := deflateStageMatrix n₀ n_K t (n'' + 1) (m'' + 1) htn1 htm3 d e (B₂.eval * B₁.eval)
    let M_out := deflateStageMatrix n₀ n_K t (n'' + 1) m'' htn1 (by omega) chase.1 chase.2
      (B₂.eval * B₁'.eval)
    ((∀ p, 0 < chase.1 p) ∧ (∀ p, 0 ≤ chase.2 p) ∧
      (∀ ht : 0 < t, chase.2 ⟨t - 1, by omega⟩ = 0)) ∧
      B₁'₀.IsNonneg ∧ B₁'₀.IsUnitNormalized ∧ B₁'₀.PosScaled B₁' ∧
      M_out.rank = M_in.rank ∧ ∀ i : Fin (min n₀ n_K),
        SVRelApprox (8 * t * t + 60 * m'' * (r'' + 1 + 1)) μ
          ((M_in.toEuclideanLin).singularValues i)
          ((M_out.toEuclideanLin).singularValues i) := by
  have hB₂_nn := hps₂.isNonneg hB₂₀
  have hB₁_nn := hps₁.isNonneg hB₁₀
  have hAB_cn := (B₂.isTotallyNonnegRect hB₂_nn).mul (B₁.isTotallyNonnegRect hB₁_nn)
  have hcol0 : ∀ (r : Fin (n'' + 1)) (_ : 0 < m'' + 1),
      (B₂.eval * B₁.eval) r ⟨0, Nat.succ_pos m''⟩ = 0 := fun r _ ↦ by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [show (⟨0, Nat.succ_pos m''⟩ : Fin (m'' + 1)) =
        ⟨(⟨1, Nat.succ_lt_succ hm''⟩ : Fin (m'' + 1)).val - 1, by omega⟩ from Fin.ext rfl,
      B₁.eval_col_eq_zero_of_gBar_firstRow_eq_zero le_rfl (fun _ ↦ hg01) s, mul_zero]
  obtain ⟨⟨hdH, heH, heH_last⟩, hrank1, hsv1⟩ := chaseZeroColFL_stage_sv hμ0 hμ1 (hρ.sub 1)
    (two_mul_lt_one_of_le hμ0 (Nat.le_add_right _ _) h2N)
    htn1 htm3 ht_chase d e (B₂.eval * B₁.eval) hd he hAB_cn hcol0
  set chase := chaseZeroColFL t d e (ρ.sub 1)
  let Q_del := embedSubblockOrthog (R := ℝ) htm3 (cycleToEndPerm (m'' + 1) 0 ℝ)
  have hQ_orth :=
    embedSubblockOrthog_mem_orthogonalGroup htm3 (cycleToEndPerm_mem_orthogonalGroup (m'' + 1) 0)
  let M_mid := deflateStageMatrix n₀ n_K t (n'' + 1) (m'' + 1) htn1 htm3 chase.1 chase.2
    (B₂.eval * B₁.eval)
  let M_ex := deflateStageMatrix n₀ n_K t (n'' + 1) m'' htn1 (by omega) chase.1 chase.2
    (B₂.eval * deleteCol (0 : Fin (m'' + 1)) B₁.eval)
  let M_del := deflateStageMatrix n₀ n_K t (n'' + 1) m'' htn1 (by omega) chase.1 chase.2
    (B₂.eval * (deleteColBDFL (0 : Fin (m'' + 1)) B₁ (ρ.sub 2)).eval)
  have hshrink : M_mid * Q_del = M_ex := by
    dsimp only [M_mid, M_ex]
    rw [deflateStageMatrix_cycleZeroCol_shrink htn1 htm3 (0 : Fin (m'' + 1)) chase.1 chase.2
      (B₂.eval * B₁.eval) (fun r ↦ hcol0 r (Nat.succ_pos m'')) (Or.inr heH_last),
      ← mul_rectColDel, ← mul_rectColDel, Matrix.mul_assoc]; rfl
  have h1_cn : (deleteCol (0 : Fin (m'' + 1)) B₁.eval).IsTotallyNonnegRect :=
    (B₁.isTotallyNonnegRect hB₁_nn).submatrix strictMono_id
      (complOrderEmb (singleOrderEmb 0)).strictMono
  obtain ⟨hdel0_nn, hdel0_u, _, hdel_ps, _, hdel_pert⟩ :=
    deleteColBDFL_spec (0 : Fin (m'' + 1)) hμ0 hμ1 (hρ.sub 2) hB₁₀ hB₁₀_u hps₁
  have hmul_pert := HasRelMinorPerturb.mul_stepRelBound hμ0 hμ1
    (B₂.isTotallyNonnegRect hB₂_nn) h1_cn (refl_step μ B₂.eval) hdel_pert
  rw [Nat.zero_add] at hmul_pert
  change HasRelMinorPerturb (stepRelBound (60 * m'' * (r'' + 1 + 1)) μ) _ _ at hmul_pert
  obtain ⟨hrank2, hsv2⟩ := sv_rank_of_minor_pert hμ0 hμ1
    (two_mul_lt_one_of_le hμ0 (Nat.le_add_left _ _) h2N) (n_K := n_K) htn1 (by omega)
    (fun q ↦ (hdH q).le) heH ((B₂.isTotallyNonnegRect hB₂_nn).mul h1_cn) hmul_pert
  have hrank2' : M_del.rank = M_mid.rank := by
    rw [show M_del.rank = M_ex.rank from hrank2, ← hshrink]
    simpa only [Matrix.transpose_one, Matrix.one_mul] using rank_transpose_mul_self_orthog
      (OneMemClass.one_mem (Matrix.orthogonalGroup (Fin n₀) ℝ)) hQ_orth M_mid
  have hsv2' : ∀ i : Fin (min n₀ n_K), SVRelApprox (60 * m'' * (r'' + 1 + 1)) μ
      ((M_mid.toEuclideanLin).singularValues i) ((M_del.toEuclideanLin).singularValues i) := by
    intro i; have hs : SVRelApprox _ _ ((M_ex.toEuclideanLin).singularValues i)
      ((M_del.toEuclideanLin).singularValues i) := hsv2 i
    rwa [← hshrink, singularValues_mul_orthogonal_eq _ hQ_orth] at hs
  exact ⟨⟨hdH, heH, heH_last⟩, hdel0_nn, hdel0_u, hdel_ps,
    svRelApprox_compose hμ0 le_rfl h2N ⟨hrank1, hsv1⟩ ⟨hrank2', hsv2'⟩⟩

private lemma branch_d0_step {n₀ n_K t n'' r'' m'' : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    (htn1 : t + (n'' + 1) ≤ n₀) (htm3 : t + (m'' + 1) ≤ n_K) (ht_chase : t + 1 ≤ n_K)
    (h2N : 2 * ((8 * t * t : ℕ) : ℝ) * μ < 1)
    {B₂ : BDRep (n'' + 1) (r'' + 1) ℝ} {B₁' : BDRep (r'' + 1) (m'' + 1) ℝ}
    (hB₂_nn : B₂.IsNonneg) (hB₁'_nn : B₁'.IsNonneg)
    (d e : Fin t → ℝ) (hd : ∀ p, 0 < d p) (he : ∀ p, 0 ≤ e p)
    (hpeel : B₂.eval * B₁'.eval = padOneTopLeft (B₂.peelTopLeft.eval * B₁'.peelTopLeft.eval) *
      elemUpp (m'' + 1) 0 (B₂.g 0 0 * B₁'.g 0 0)
        (if hm : 0 < m'' then (B₂.g 0 0 * B₁'.g 0 0) * B₁'.g 0 ⟨1, Nat.succ_lt_succ hm⟩ else 0))
    (hd0 : flMul (B₂.g 0 0) (B₁'.g 0 0) ((ρ.sub 6).pert 0) = 0) :
    let chase := chaseZeroColFL t d e (ρ.sub 5)
    let M_mid := deflateStageMatrix n₀ n_K t (n'' + 1) (m'' + 1) htn1 htm3 d e (B₂.eval * B₁'.eval)
    let M_out := deflateStageMatrix n₀ n_K t n'' m'' (by omega) (by omega) chase.1 chase.2
      (B₂.peelTopLeft.eval * B₁'.peelTopLeft.eval)
    ((∀ p, 0 < chase.1 p) ∧ (∀ p, 0 ≤ chase.2 p) ∧
      (∀ ht : 0 < t, chase.2 ⟨t - 1, by omega⟩ = 0)) ∧
      M_out.rank = M_mid.rank ∧ ∀ i : Fin (min n₀ n_K), SVRelApprox (8 * t * t) μ
        ((M_mid.toEuclideanLin).singularValues i) ((M_out.toEuclideanLin).singularValues i) := by
  have hd_ex0 : B₂.g 0 0 * B₁'.g 0 0 = 0 := by
    rcases (flMul_eq_zero_iff ((hρ.sub 6).apply 0) hμ1).mp hd0 with h | h <;> simp [h]
  have hpeel0 : B₂.eval * B₁'.eval =
      padOneTopLeft (B₂.peelTopLeft.eval * B₁'.peelTopLeft.eval) *
        elemUpp (m'' + 1) 0 (0 : ℝ) (0 : ℝ) := by simpa [hd_ex0] using hpeel
  have hcol0 : ∀ (r : Fin (n'' + 1)) (_ : 0 < m'' + 1),
      (B₂.eval * B₁'.eval) r ⟨0, Nat.succ_pos m''⟩ = 0 := fun r _ ↦ by
    rw [hpeel0]; exact (padOneTopLeft_mul_elemUpp_zero_col0 _).1 r
  obtain ⟨⟨hdH, heH, heH_last⟩, hrank2, hsv2⟩ := chaseZeroColFL_stage_sv hμ0 hμ1 (hρ.sub 5) h2N
    htn1 htm3 ht_chase d e (B₂.eval * B₁'.eval) hd he
    ((B₂.isTotallyNonnegRect hB₂_nn).mul (B₁'.isTotallyNonnegRect hB₁'_nn)) hcol0
  set chase := chaseZeroColFL t d e (ρ.sub 5)
  let G_p := embedSubblockOrthog (R := ℝ) htn1 (cycleToEndPerm (n'' + 1) 0 ℝ)
  let V_p := embedSubblockOrthog (R := ℝ) htm3 (cycleToEndPerm (m'' + 1) 0 ℝ)
  have hG_orth :=
    embedSubblockOrthog_mem_orthogonalGroup htn1 (cycleToEndPerm_mem_orthogonalGroup (n'' + 1) 0)
  have hV_orth :=
    embedSubblockOrthog_mem_orthogonalGroup htm3 (cycleToEndPerm_mem_orthogonalGroup (m'' + 1) 0)
  have hGt_orth : G_pᵀ ∈ Matrix.orthogonalGroup (Fin n₀) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n₀) ℝ).mp hG_orth
  let M_ch := deflateStageMatrix n₀ n_K t (n'' + 1) (m'' + 1) htn1 htm3 chase.1 chase.2
    (B₂.eval * B₁'.eval)
  let M_peel := deflateStageMatrix n₀ n_K t n'' m'' (by omega) (by omega) chase.1 chase.2
    (B₂.peelTopLeft.eval * B₁'.peelTopLeft.eval)
  have hpeel_eq : G_pᵀ * (M_ch * V_p) = M_peel := by
    dsimp only [M_ch, M_peel]; rw [hpeel0]
    exact deflateStageMatrix_peel_zero_diag htn1 htm3 chase.1 chase.2 _ heH_last
  have hrank_peel : M_peel.rank = M_ch.rank := by
    rw [← hpeel_eq, ← Matrix.mul_assoc, rank_transpose_mul_self_orthog hG_orth hV_orth]
  have hsv_peel :
      (M_peel.toEuclideanLin).singularValues = (M_ch.toEuclideanLin).singularValues := by
    rw [← hpeel_eq, singularValues_orthogonal_mul_eq hGt_orth,
      singularValues_mul_orthogonal_eq _ hV_orth]
  refine ⟨⟨hdH, heH, heH_last⟩, hrank_peel.trans hrank2, fun i ↦ ?_⟩
  have hs := hsv2 i; rwa [← hsv_peel] at hs

private lemma branch_dpos_step {n₀ n_K t n'' r'' m'' : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    (htn1 : t + (n'' + 1) ≤ n₀) (htm3 : t + (m'' + 1) ≤ n_K) (h2N : 2 * ((2 : ℕ) : ℝ) * μ < 1)
    {B₂ : BDRep (n'' + 1) (r'' + 1) ℝ} {B₁' : BDRep (r'' + 1) (m'' + 1) ℝ}
    (hB₂_nn : B₂.IsNonneg) (hB₁'_nn : B₁'.IsNonneg)
    (d e : Fin t → ℝ) (hd : ∀ p, 0 < d p) (he : ∀ p, 0 ≤ e p)
    (hpeel : B₂.eval * B₁'.eval = padOneTopLeft (B₂.peelTopLeft.eval * B₁'.peelTopLeft.eval) *
      elemUpp (m'' + 1) 0 (B₂.g 0 0 * B₁'.g 0 0)
        (if hm : 0 < m'' then (B₂.g 0 0 * B₁'.g 0 0) * B₁'.g 0 ⟨1, Nat.succ_lt_succ hm⟩ else 0))
    (hd0 : flMul (B₂.g 0 0) (B₁'.g 0 0) ((ρ.sub 6).pert 0) ≠ 0) :
    let d_new := flMul (B₂.g 0 0) (B₁'.g 0 0) ((ρ.sub 6).pert 0)
    let e_new := if hm : 0 < m'' then
      flMul d_new (B₁'.g 0 ⟨1, Nat.succ_lt_succ hm⟩) ((ρ.sub 7).pert 0) else 0
    let M_mid := deflateStageMatrix n₀ n_K t (n'' + 1) (m'' + 1) htn1 htm3 d e (B₂.eval * B₁'.eval)
    let M_out := deflateStageMatrix n₀ n_K (t + 1) n'' m'' (by omega) (by omega)
      (Fin.snoc d d_new) (Fin.snoc e e_new) (B₂.peelTopLeft.eval * B₁'.peelTopLeft.eval)
    0 < d_new ∧ 0 ≤ e_new ∧ (m'' = 0 → e_new = 0) ∧ M_out.rank = M_mid.rank ∧
      ∀ i : Fin (min n₀ n_K), SVRelApprox 2 μ ((M_mid.toEuclideanLin).singularValues i)
        ((M_out.toEuclideanLin).singularValues i) := by
  have hne0 := (mt (flMul_eq_zero_iff ((hρ.sub 6).apply 0) hμ1).mpr) hd0
  push Not at hne0
  have hb2_pos : 0 < B₂.g 0 0 := lt_of_le_of_ne (hB₂_nn.2 0 0) (Ne.symm hne0.1)
  have hb1_pos : 0 < B₁'.g 0 0 := lt_of_le_of_ne (hB₁'_nn.2 0 0) (Ne.symm hne0.2)
  let d_ex := B₂.g 0 0 * B₁'.g 0 0
  let e_ex := if hm : 0 < m'' then d_ex * B₁'.g 0 ⟨1, Nat.succ_lt_succ hm⟩ else 0
  let d_new := flMul (B₂.g 0 0) (B₁'.g 0 0) ((ρ.sub 6).pert 0)
  have hd_new_pos : 0 < d_new := flMul_pos hb2_pos hb1_pos ((hρ.sub 6).apply 0) hμ1
  let e_new := if hm : 0 < m'' then
    flMul d_new (B₁'.g 0 ⟨1, Nat.succ_lt_succ hm⟩) ((ρ.sub 7).pert 0) else 0
  have he_new_nn : 0 ≤ e_new := by
    dsimp only [e_new]; split_ifs
    · exact flMul_nonneg hd_new_pos.le (hB₁'_nn.2 _ _) ((hρ.sub 7).apply 0) hμ1
    · exact le_rfl
  have hd_rel1 : RelApprox 1 μ d_ex d_new := by
    dsimp only [d_ex, d_new]; rw [flMul_def]; exact relApprox_one_round hμ0 hμ1 ((hρ.sub 6).apply 0)
  have hd_rel : RelApprox 2 μ d_ex d_new := relApprox_mono (by omega) hμ0 hμ1 hd_rel1
  have he_rel : RelApprox 2 μ (if 0 < m'' then e_ex else 0) (if 0 < m'' then e_new else 0) := by
    by_cases hm : 0 < m''
    · simp only [e_ex, e_new, dite_eq_left hm, ite_eq_left hm]; rw [flMul_def]
      have h1 : RelApprox 1 μ (d_ex * B₁'.g 0 ⟨1, Nat.succ_lt_succ hm⟩)
          (d_new * B₁'.g 0 ⟨1, Nat.succ_lt_succ hm⟩) := by
        simpa only [add_zero] using relApprox_mul hμ1 hd_rel1 (relApprox_refl μ _)
      exact relApprox_trans hμ1 h1 (relApprox_one_round hμ0 hμ1 ((hρ.sub 7).apply 0))
    · simp only [ite_eq_right hm]
      exact relApprox_mono (Nat.zero_le 2) hμ0 hμ1 (relApprox_refl μ 0)
  have hpeel_blk : B₂.eval * B₁'.eval =
      blockOneSum (B₂.peelTopLeft.eval * B₁'.peelTopLeft.eval) * elemUpp (m'' + 1) 0 d_ex e_ex := by
    rw [← padOneTopLeft_eq_blockOneSum]; exact hpeel
  have hnext_cn := (B₂.peelTopLeft.isTotallyNonnegRect (B₂.peelTopLeft_isNonneg hB₂_nn)).mul
    (B₁'.peelTopLeft.isTotallyNonnegRect (B₁'.peelTopLeft_isNonneg hB₁'_nn))
  have hadv := deflateStageMatrix_peel_advance_rel (k_de := 2) hμ0 hμ1 htn1 htm3
    (fun q ↦ (hd q).le) he hnext_cn d_ex e_ex d_new e_new (mul_nonneg hb2_pos.le hb1_pos.le)
    (by dsimp only [e_ex]; split_ifs; exacts
      [mul_nonneg (mul_nonneg hb2_pos.le hb1_pos.le) (hB₁'_nn.2 _ _), le_rfl])
    hpeel_blk hd_rel he_rel
  have he_last_eq : (if 0 < m'' then e_new else 0) = e_new := by
    dsimp only [e_new]; split_ifs <;> rfl
  rw [he_last_eq] at hadv
  have hstep2 := SVRelApprox.of_minorPerturb hμ0 h2N
    (deflateStageMatrix_isTotallyNonnegRect htn1 htm3 (fun q ↦ (hd q).le) he
      ((B₂.isTotallyNonnegRect hB₂_nn).mul (B₁'.isTotallyNonnegRect hB₁'_nn))) hadv
  dsimp only
  exact ⟨hd_new_pos, he_new_nn, fun hm0 ↦ dite_eq_right (by omega), hstep2⟩

private lemma mid_branch_step {n₀ r_max n_K t n1 r2 r3 m' : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    (htn1 : t + n1 ≤ n₀) (htm : t + m' ≤ n_K) (hr3_le : r3 ≤ r2) (hr2_max : r2 ≤ r_max)
    {A_in : Matrix (Fin n1) (Fin m') ℝ} (B₂₃₀ B₂₃ : BDRep n1 r3 ℝ) (B₁₃₀ B₁₃ : BDRep r3 m' ℝ)
    (h20_nn : B₂₃₀.IsNonneg) (h20_u : B₂₃₀.IsUnitNormalized) (hps2 : B₂₃₀.PosScaled B₂₃)
    (h2_col : B₂₃.HasZeroFirstColSubdiag) (hbar1₂ : B₂₃.HasUnitFirstRowBarFrom 1)
    (h10_nn : B₁₃₀.IsNonneg) (h10_u : B₁₃₀.IsUnitNormalized) (hps1 : B₁₃₀.PosScaled B₁₃)
    (h1_col : B₁₃.HasZeroFirstColSubdiag) (d e : Fin t → ℝ) (hd : ∀ p, 0 < d p) (he : ∀ p, 0 ≤ e p)
    (h2N : 2 * ((twoFactorPotWith n₀ r_max n_K n1 r2 m' (twoFactorMidUnit n₀ r_max n_K) : ℕ) :
      ℝ) * μ < 1)
    (hstep1 : (deflateStageMatrix n₀ n_K t n1 m' htn1 htm d e (B₂₃.eval * B₁₃.eval)).rank =
        (deflateStageMatrix n₀ n_K t n1 m' htn1 htm d e A_in).rank ∧
      ∀ i : Fin (min n₀ n_K), SVRelApprox (60 * (r2 - r3) * r2 * (n1 + m' + 2)) μ
        (((deflateStageMatrix n₀ n_K t n1 m' htn1 htm d e A_in).toEuclideanLin).singularValues i)
        (((deflateStageMatrix n₀ n_K t n1 m' htn1 htm d e
          (B₂₃.eval * B₁₃.eval)).toEuclideanLin).singularValues i)) :
    let B₂'' := B₂₃.zeroFirstRowFrom 1
    let B₂''₀ := B₂₃₀.zeroFirstRowFrom 1
    let B₁'' := absorbRowElimLeftBDFL B₂₃ B₁₃ (ρ.sub 5)
    let B₁''₀ := absorbRowElimLeftBDFL B₂₃₀ B₁₃₀ RoundEnv.zero
    let step4 := deleteZeroColsFromFirstRowBDFL m' m' B₁'' (ρ.sub 6)
    let step4₀ := deleteZeroColsFromFirstRowBDFL m' m' B₁''₀ RoundEnv.zero
    let M_in := deflateStageMatrix n₀ n_K t n1 m' htn1 htm d e A_in
    let M_out := deflateStageMatrix n₀ n_K t n1 step4.1 htn1
      (by have : step4.1 ≤ m' := deleteZeroColsFromFirstRowBDFL_le m' m' B₁'' (ρ.sub 6); omega)
      d e (B₂''.eval * step4.2.eval)
    step4.1 ≤ m' ∧ ∃ (hm3_eq : step4₀.1 = step4.1) (N_s : ℕ),
      N_s + twoFactorPotWith n₀ r_max n_K n1 r3 step4.1 (twoFactorBranchUnit n₀ r_max n_K) ≤
        twoFactorPotWith n₀ r_max n_K n1 r2 m' (twoFactorMidUnit n₀ r_max n_K) ∧
      B₂''₀.IsNonneg ∧ B₂''₀.IsUnitNormalized ∧ B₂''₀.PosScaled B₂'' ∧
      B₂''.HasZeroFirstColSubdiag ∧ B₂''.HasZeroFirstRowSuperdiagFrom 1 ∧
      (step4₀.2.castDim rfl hm3_eq).IsNonneg ∧
      (step4₀.2.castDim rfl hm3_eq).IsUnitNormalized ∧
      (step4₀.2.castDim rfl hm3_eq).PosScaled step4.2 ∧
      step4.2.HasZeroFirstColSubdiag ∧ step4.2.HasUnitFirstRowBarFrom 2 ∧
      M_out.rank = M_in.rank ∧ ∀ i : Fin (min n₀ n_K),
        SVRelApprox N_s μ ((M_in.toEuclideanLin).singularValues i)
          ((M_out.toEuclideanLin).singularValues i) := by
  obtain ⟨hB₁''₀_nn, hB₁''₀_u, _, hB₁''_ps, _, _, hpert_abs⟩ :=
    absorbRowElimLeftBDFL_spec hμ0 hμ1 (hρ.sub 5) h20_nn hps2 hbar1₂ h10_nn h10_u hps1
  let step4 := deleteZeroColsFromFirstRowBDFL m' m'
    (absorbRowElimLeftBDFL B₂₃ B₁₃ (ρ.sub 5)) (ρ.sub 6)
  have hm3_le : step4.1 ≤ m' := deleteZeroColsFromFirstRowBDFL_le m' m' _ (ρ.sub 6)
  have hsum := twoFactorPot_mid_to_branch (n₀ := n₀) (r_max := r_max) (n_K := n_K)
    (n1 := n1) (r2 := r2) (r3 := r3) (m' := m') (m3 := step4.1)
    hr3_le hr2_max hm3_le (by omega) (by omega)
  have hle3' := (Nat.le_add_right _ _).trans hsum
  have hle2' := (Nat.le_add_right _ _).trans hle3'
  have h3_cn := (B₂₃.isTotallyNonnegRect (hps2.isNonneg h20_nn)).mul
    (B₁₃.isTotallyNonnegRect (hps1.isNonneg h10_nn))
  have hstep2 := sv_rank_of_minor_pert hμ0 hμ1
    (two_mul_lt_one_of_le hμ0 ((Nat.le_add_left _ _).trans hle2') h2N)
    htn1 htm (fun q ↦ (hd q).le) he h3_cn hpert_abs
  have hB₂''_nn := B₂₃.zeroFirstRowFrom_isNonneg 1 (hps2.isNonneg h20_nn)
  have hB₁''_col := absorbRowElimLeftBDFL_hasZeroFirstColSubdiag B₂₃ h1_col (ρ.sub 5)
  have hspec4 := deleteZeroColsFromFirstRowBDFL_twoFactor_spec hμ0 hμ1 htn1
    (fun q ↦ (hd q).le) he ((B₂₃.zeroFirstRowFrom 1).isTotallyNonnegRect hB₂''_nn)
    m' m' le_rfl htm
    (hρ.sub 6) hB₁''₀_nn hB₁''₀_u hB₁''_ps hB₁''_col (fun j hj ↦ absurd hj (not_le_of_gt j.2))
    (two_mul_lt_one_of_le hμ0 ((Nat.le_add_left _ _).trans hle3') h2N)
  rcases hspec4 with ⟨_, hm3_eq, h40_nn, h40_u, h40_ps_fn, _, _, h4_col, h4_bar, hsv4_fn⟩
  have hstep12 := svRelApprox_compose hμ0 (le_refl _) (two_mul_lt_one_of_le hμ0 hle2' h2N)
    hstep1 hstep2
  have hstep123 := svRelApprox_compose hμ0 (le_refl _) (two_mul_lt_one_of_le hμ0 hle3' h2N)
    hstep12 (hsv4_fn (by omega : t + step4.1 ≤ n_K))
  exact ⟨hm3_le, hm3_eq, _, hsum, BDRep.zeroFirstRowFrom_isNonneg 1 h20_nn,
    BDRep.zeroFirstRowFrom_isUnitNormalized 1 h20_u, hps2.zeroFirstRowFrom 1,
    B₂₃.zeroFirstRowFrom_hasZeroFirstColSubdiag 1 h2_col,
    B₂₃.zeroFirstRowFrom_hasZeroFirstRowSuperdiagFrom 1 hbar1₂,
    BDRep.castDim_isNonneg rfl hm3_eq h40_nn, BDRep.castDim_isUnitNormalized rfl hm3_eq h40_u,
    h40_ps_fn hm3_eq, h4_col, h4_bar, hstep123⟩

private lemma loop_to_mid_step {n₀ r_max n_K t n' r' m' : ℕ} {μ : ℝ} {ρ : RoundEnv}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hρ : ρ.BoundedBy μ)
    (htn : t + (n' + 1) ≤ n₀) (htm : t + (m' + 1) ≤ n_K) (hr_max : r' + 1 ≤ r_max)
    (B₂₀ B₂ : BDRep (n' + 1) (r' + 1) ℝ) (B₁₀ B₁ : BDRep (r' + 1) (m' + 1) ℝ)
    (hB₂₀ : B₂₀.IsNonneg) (hB₂₀_u : B₂₀.IsUnitNormalized) (hps₂ : B₂₀.PosScaled B₂)
    (hB₁₀ : B₁₀.IsNonneg) (hB₁₀_u : B₁₀.IsUnitNormalized) (hps₁ : B₁₀.PosScaled B₁)
    (d e : Fin t → ℝ) (hd : ∀ p, 0 < d p) (he : ∀ p, 0 ≤ e p)
    (h2N : 2 * ((twoFactorPot n₀ r_max n_K (n' + 1) (r' + 1) (m' + 1) : ℕ) : ℝ) * μ < 1) :
    let inner1 := deleteZeroInnerRowsColBDFL (r' + 1) (r' + 1) B₂ B₁ (ρ.sub 1)
    let inner1₀ := deleteZeroInnerRowsColBDFL (r' + 1) (r' + 1) B₂₀ B₁₀ RoundEnv.zero
    let B₁' := inner1.2.2.zeroFirstCol
    let B₂'' := absorbColElimRightBDFL inner1.2.1 inner1.2.2 (ρ.sub 2)
    let step2 := deleteZeroRowsFromFirstColBDFL (n' + 1) (n' + 1) B₂'' (ρ.sub 3)
    let B₂_1 := leftOrthogElimColBDFL step2.2 (ρ.sub 4)
    let M_in := deflateStageMatrix n₀ n_K t (n' + 1) (m' + 1) htn htm d e (B₂.eval * B₁.eval)
    let M_mid := deflateStageMatrix n₀ n_K t step2.1 (m' + 1)
      (by have hle : step2.1 ≤ n' + 1 :=
        deleteZeroRowsFromFirstColBDFL_le (n' + 1) (n' + 1) B₂'' (ρ.sub 3); omega)
      htm d e (B₂_1.eval * B₁'.eval)
    step2.1 ≤ n' + 1 ∧ inner1.1 ≤ r' + 1 ∧ 0 < inner1.1 ∧
      ∃ (hr1_eq : inner1₀.1 = inner1.1),
        let step2₀ := deleteZeroRowsFromFirstColBDFL (n' + 1) (n' + 1)
          (absorbColElimRightBDFL (inner1₀.2.1.castDim rfl hr1_eq)
            (inner1₀.2.2.castDim hr1_eq rfl) RoundEnv.zero) RoundEnv.zero
        ∃ (hn1_eq : step2₀.1 = step2.1) (N_s : ℕ),
          N_s + twoFactorPotWith n₀ r_max n_K step2.1 inner1.1 (m' + 1)
            (twoFactorMidUnit n₀ r_max n_K) ≤
            twoFactorPot n₀ r_max n_K (n' + 1) (r' + 1) (m' + 1) ∧
          let B₂_1₀ := leftOrthogElimColBDFL (step2₀.2.castDim hn1_eq rfl) RoundEnv.zero
          let B₁'₀ := (inner1₀.2.2.castDim hr1_eq rfl).zeroFirstCol
          B₂_1₀.IsNonneg ∧ B₂_1₀.IsUnitNormalized ∧ B₂_1₀.PosScaled B₂_1 ∧
          B₂_1.HasZeroFirstColSubdiag ∧
          B₁'₀.IsNonneg ∧ B₁'₀.IsUnitNormalized ∧ B₁'₀.PosScaled B₁' ∧
          B₁'.HasZeroFirstColSubdiag ∧ M_mid.rank = M_in.rank ∧
          ∀ i : Fin (min n₀ n_K), SVRelApprox N_s μ ((M_in.toEuclideanLin).singularValues i)
            ((M_mid.toEuclideanLin).singularValues i) := by
  have hAB_cn := (B₂.isTotallyNonnegRect (hps₂.isNonneg hB₂₀)).mul
    (B₁.isTotallyNonnegRect (hps₁.isNonneg hB₁₀))
  have hspec1 := deleteZeroInnerRowsColBDFL_spec hμ0 hμ1 (r' + 1) (r' + 1) le_rfl (hρ.sub 1)
    hB₂₀ hB₂₀_u hps₂ hB₁₀ hB₁₀_u hps₁ (fun i hi ↦ absurd hi (not_le_of_gt i.2))
  let inner1 := deleteZeroInnerRowsColBDFL (r' + 1) (r' + 1) B₂ B₁ (ρ.sub 1)
  rcases hspec1 with ⟨hr1_le_raw, hr1_pos_fn, hr1_eq, h20_nn, h20_u, h10_nn, h10_u, hps_fn,
    h21_nn, _, h11_nn, _, hbar11, hpert1⟩
  have hr1_le : inner1.1 ≤ r' + 1 := hr1_le_raw
  have hr1_pos : 0 < inner1.1 := hr1_pos_fn (Nat.succ_pos r')
  obtain ⟨hps2_1, hps1_1⟩ := hps_fn hr1_eq
  let B₁' := inner1.2.2.zeroFirstCol
  let B₂'' := absorbColElimRightBDFL inner1.2.1 inner1.2.2 (ρ.sub 2)
  let step2 := deleteZeroRowsFromFirstColBDFL (n' + 1) (n' + 1) B₂'' (ρ.sub 3)
  have hn1_le : step2.1 ≤ n' + 1 :=
    deleteZeroRowsFromFirstColBDFL_le (n' + 1) (n' + 1) B₂'' (ρ.sub 3)
  have hsum := twoFactorPot_loop_to_mid (n₀ := n₀) (r_max := r_max) (n_K := n_K)
    (n' := n') (r' := r') (m' := m') (n1 := step2.1) (r2 := inner1.1)
    hn1_le hr1_le hr_max (by omega) (by omega)
  have hle4' := (Nat.le_add_right _ _).trans hsum
  have hle3' := (Nat.le_add_right _ _).trans hle4'
  have hle2' := (Nat.le_add_right _ _).trans hle3'
  have hstep1 := sv_rank_of_minor_pert hμ0 hμ1
    (two_mul_lt_one_of_le hμ0 ((Nat.le_add_right _ _).trans hle2') h2N)
    htn htm (fun q ↦ (hd q).le) he hAB_cn hpert1
  obtain ⟨hB₂''₀_nn, hB₂''₀_u, _, hB₂''_ps, _, _, hpert_abs⟩ :=
    absorbColElimRightBDFL_spec hμ0 hμ1 (hρ.sub 2)
      (BDRep.castDim_isNonneg rfl hr1_eq h20_nn)
      (BDRep.castDim_isUnitNormalized rfl hr1_eq h20_u) hps2_1
      (BDRep.castDim_isNonneg hr1_eq rfl h10_nn) hps1_1 hbar11
  have h1_cn := (inner1.2.1.isTotallyNonnegRect h21_nn).mul
    (inner1.2.2.isTotallyNonnegRect h11_nn)
  have hstep2 := sv_rank_of_minor_pert hμ0 hμ1
    (two_mul_lt_one_of_le hμ0 ((Nat.le_add_left _ _).trans hle2') h2N)
    htn htm (fun q ↦ (hd q).le) he h1_cn hpert_abs
  have hB₁'_nn := inner1.2.2.zeroFirstCol_isNonneg h11_nn
  have hspec2 := deleteZeroRowsFromFirstColBDFL_twoFactor_spec hμ0 hμ1 htm (fun q ↦ (hd q).le) he
    (B₁'.isTotallyNonnegRect hB₁'_nn) (n' + 1) (n' + 1) le_rfl htn (hρ.sub 3)
    hB₂''₀_nn hB₂''₀_u hB₂''_ps (fun i hi ↦ absurd hi (not_le_of_gt i.2))
    (two_mul_lt_one_of_le hμ0 ((Nat.le_add_left _ _).trans hle3') h2N)
  rcases hspec2 with ⟨_, hn1_eq, h220_nn, h220_u, h220_ps_fn, _, _, h22_bar, hsv2_fn⟩
  obtain ⟨hL0_nn, hL0_u, _, hL_ps, _, _, hL_col, _⟩ :=
    leftOrthogElimColBDFL_spec hμ0 hμ1 (hρ.sub 4)
      (BDRep.castDim_isNonneg hn1_eq rfl h220_nn)
      (BDRep.castDim_isUnitNormalized hn1_eq rfl h220_u) (h220_ps_fn hn1_eq) h22_bar
  have hstep4 := leftOrthogElimColBDFL_twoFactor_stage_sv (n₀ := n₀) (n_K := n_K)
    hμ0 hμ1 (hρ.sub 4) (two_mul_lt_one_of_le hμ0 ((Nat.le_add_left _ _).trans hle4') h2N)
    (by omega : t + step2.1 ≤ n₀) htm (fun q ↦ (hd q).le) he
    (BDRep.castDim_isNonneg hn1_eq rfl h220_nn)
    (BDRep.castDim_isUnitNormalized hn1_eq rfl h220_u) (h220_ps_fn hn1_eq) h22_bar
    (B₁'.isTotallyNonnegRect hB₁'_nn)
  have hstep12 := svRelApprox_compose hμ0 (le_refl _) (two_mul_lt_one_of_le hμ0 hle2' h2N)
    hstep1 hstep2
  have hstep123 := svRelApprox_compose hμ0 (le_refl _) (two_mul_lt_one_of_le hμ0 hle3' h2N)
    hstep12 (hsv2_fn (by omega : t + step2.1 ≤ n₀))
  have hstep1234 := svRelApprox_compose hμ0 (le_refl _) (two_mul_lt_one_of_le hμ0 hle4' h2N)
    hstep123 hstep4
  exact ⟨hn1_le, hr1_le, hr1_pos, hr1_eq, hn1_eq, _, hsum, hL0_nn, hL0_u, hL_ps, hL_col,
    BDRep.zeroFirstCol_isNonneg (BDRep.castDim_isNonneg hr1_eq rfl h10_nn),
    BDRep.zeroFirstCol_isUnitNormalized (BDRep.castDim_isUnitNormalized hr1_eq rfl h10_u),
    hps1_1.zeroFirstCol, inner1.2.2.zeroFirstCol_hasZeroFirstColSubdiag hbar11, hstep1234⟩

end TwoFactorFLHelpers

/-! ### 4. Floating-Point Two-Factor Deflation Accuracy Proofs -/

section TwoFactorDeflationFLSpec

private lemma compose_defl_out {n₀ n_K N₁ N₂ N : ℕ} {μ : ℝ}
    {M₁ M₂ : Matrix (Fin n₀) (Fin n_K) ℝ} {out : DeflationFLOutput n₀ n_K}
    (hμ0 : 0 ≤ μ) (hsum : N₁ + N₂ ≤ N) (h2N : 2 * (N : ℝ) * μ < 1)
    (h12 : M₂.rank = M₁.rank ∧ ∀ i : Fin (min n₀ n_K), SVRelApprox N₁ μ
      ((M₁.toEuclideanLin).singularValues i) ((M₂.toEuclideanLin).singularValues i))
    (hout : (∀ p, 0 < out.d p) ∧ (∀ p, 0 ≤ out.e p) ∧ out.rBar = M₂.rank ∧
      ∀ i : Fin (min n₀ n_K), SVRelApprox N₂ μ ((M₂.toEuclideanLin).singularValues i)
        ((out.stageMatrix.toEuclideanLin).singularValues i)) :
    (∀ p, 0 < out.d p) ∧ (∀ p, 0 ≤ out.e p) ∧ out.rBar = M₁.rank ∧
      ∀ i : Fin (min n₀ n_K), SVRelApprox N μ ((M₁.toEuclideanLin).singularValues i)
        ((out.stageMatrix.toEuclideanLin).singularValues i) :=
  ⟨hout.1, hout.2.1, hout.2.2.1.trans h12.1,
    (svRelApprox_compose hμ0 hsum h2N h12
      ⟨(out.stageMatrix_rank hout.1 hout.2.1).trans hout.2.2.1, hout.2.2.2⟩).2⟩

private def BranchSpec (n₀ r_max n_K : ℕ) (μ : ℝ) (N : ℕ) : Prop :=
  ∀ (t lim n1 r3 m3 : ℕ), 3 * lim = N → ∀ (hbound : n1 + r3 + m3 ≤ lim)
    (htn1 : t + n1 ≤ n₀) (htm3 : t + m3 ≤ n_K), t + r3 ≤ r_max → t + 1 ≤ n_K →
    ∀ (B₂₀ B₂ : BDRep n1 r3 ℝ) (B₁₀ B₁ : BDRep r3 m3 ℝ) (d e : Fin t → ℝ) (ρ : RoundEnv),
    ρ.BoundedBy μ →
    2 * ((twoFactorPotWith n₀ r_max n_K n1 r3 m3 (twoFactorBranchUnit n₀ r_max n_K) : ℕ) : ℝ) *
      μ < 1 →
    B₂₀.IsNonneg → B₂₀.IsUnitNormalized → B₂₀.PosScaled B₂ →
    B₂.HasZeroFirstColSubdiag → (0 < n1 → B₂.HasZeroFirstRowSuperdiagFrom 1) →
    B₁₀.IsNonneg → B₁₀.IsUnitNormalized → B₁₀.PosScaled B₁ →
    B₁.HasZeroFirstColSubdiag → (0 < r3 → B₁.HasUnitFirstRowBarFrom 2) →
    (∀ p, 0 < d p) → (∀ p, 0 ≤ e p) →
    let M_in := deflateStageMatrix n₀ n_K t n1 m3 htn1 htm3 d e (B₂.eval * B₁.eval)
    let out := twoFactorDeflateBranchFL t lim n1 r3 m3 hbound htn1 htm3 B₂ B₁ d e ρ
    (∀ p, 0 < out.d p) ∧ (∀ p, 0 ≤ out.e p) ∧ out.rBar = M_in.rank ∧
      ∀ i : Fin (min n₀ n_K),
        SVRelApprox (twoFactorPotWith n₀ r_max n_K n1 r3 m3 (twoFactorBranchUnit n₀ r_max n_K)) μ
          ((M_in.toEuclideanLin).singularValues i)
          ((out.stageMatrix.toEuclideanLin).singularValues i)

private def MidSpec (n₀ r_max n_K : ℕ) (μ : ℝ) (N : ℕ) : Prop :=
  ∀ (t lim n1 r2 m' : ℕ), 3 * lim + 1 = N → ∀ (hbound : n1 + r2 + m' ≤ lim)
    (htn1 : t + n1 ≤ n₀) (htm : t + m' ≤ n_K), t + r2 ≤ r_max → 0 < r2 → t + 1 ≤ n_K →
    ∀ (B₂₀ B₂ : BDRep n1 r2 ℝ) (B₁₀ B₁ : BDRep r2 m' ℝ) (d e : Fin t → ℝ) (ρ : RoundEnv),
    ρ.BoundedBy μ →
    2 * ((twoFactorPotWith n₀ r_max n_K n1 r2 m' (twoFactorMidUnit n₀ r_max n_K) : ℕ) : ℝ) *
      μ < 1 →
    B₂₀.IsNonneg → B₂₀.IsUnitNormalized → B₂₀.PosScaled B₂ → B₂.HasZeroFirstColSubdiag →
    B₁₀.IsNonneg → B₁₀.IsUnitNormalized → B₁₀.PosScaled B₁ → B₁.HasZeroFirstColSubdiag →
    (∀ p, 0 < d p) → (∀ p, 0 ≤ e p) → (∀ ht : 0 < t, m' = 0 → e ⟨t - 1, by omega⟩ = 0) →
    let M_in := deflateStageMatrix n₀ n_K t n1 m' htn1 htm d e (B₂.eval * B₁.eval)
    let out := twoFactorDeflateMidFL t lim n1 r2 m' hbound htn1 htm B₂ B₁ d e ρ
    (∀ p, 0 < out.d p) ∧ (∀ p, 0 ≤ out.e p) ∧ out.rBar = M_in.rank ∧
      ∀ i : Fin (min n₀ n_K),
        SVRelApprox (twoFactorPotWith n₀ r_max n_K n1 r2 m' (twoFactorMidUnit n₀ r_max n_K)) μ
          ((M_in.toEuclideanLin).singularValues i)
          ((out.stageMatrix.toEuclideanLin).singularValues i)

private def LoopSpec (n₀ r_max n_K : ℕ) (μ : ℝ) (N : ℕ) : Prop :=
  ∀ (t n' r' m' : ℕ), 3 * (n' + r' + m') + 2 = N →
    ∀ (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K), t + r' ≤ r_max →
    ∀ (B₂₀ B₂ : BDRep n' r' ℝ) (B₁₀ B₁ : BDRep r' m' ℝ) (d e : Fin t → ℝ) (ρ : RoundEnv),
    ρ.BoundedBy μ → 2 * ((twoFactorPot n₀ r_max n_K n' r' m' : ℕ) : ℝ) * μ < 1 →
    B₂₀.IsNonneg → B₂₀.IsUnitNormalized → B₂₀.PosScaled B₂ →
    B₁₀.IsNonneg → B₁₀.IsUnitNormalized → B₁₀.PosScaled B₁ →
    (∀ p, 0 < d p) → (∀ p, 0 ≤ e p) → (∀ ht : 0 < t, m' = 0 → e ⟨t - 1, by omega⟩ = 0) →
    let M_in := deflateStageMatrix n₀ n_K t n' m' htn htm d e (B₂.eval * B₁.eval)
    let out := twoFactorDeflateLoopFL t n' r' m' htn htm B₂ B₁ d e ρ
    (∀ p, 0 < out.d p) ∧ (∀ p, 0 ≤ out.e p) ∧ out.rBar = M_in.rank ∧
      ∀ i : Fin (min n₀ n_K), SVRelApprox (twoFactorPot n₀ r_max n_K n' r' m') μ
        ((M_in.toEuclideanLin).singularValues i) ((out.stageMatrix.toEuclideanLin).singularValues i)

private lemma branch_step {n₀ r_max n_K N : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (ih : ∀ m < N, BranchSpec n₀ r_max n_K μ m ∧ MidSpec n₀ r_max n_K μ m ∧
      LoopSpec n₀ r_max n_K μ m) : BranchSpec n₀ r_max n_K μ N := by
  intro t lim n1 r3 m3 hN hbound htn1 htm3 htr ht_chase B₂₀ B₂ B₁₀ B₁ d e ρ hρ h2N
    hB₂₀ hB₂₀_u hps₂ hcol₂ hrow₂ hB₁₀ hB₁₀_u hps₁ hcol₁ hrow₁ hd he
  have hB₂_nn := hps₂.isNonneg hB₂₀
  have hB₁_u := hps₁.sameSign.isUnitNormalized hB₁₀_u
  have hAB_cn := (B₂.isTotallyNonnegRect hB₂_nn).mul
    (B₁.isTotallyNonnegRect (hps₁.isNonneg hB₁₀))
  cases n1 with
  | zero =>
    rw [twoFactorDeflateBranchFL]
    exact chased_done_spec hμ0 hμ1 (hρ.sub 0) (twoFactorPot_base_chase (by omega)) h2N
      htn1 htm3 ht_chase d e (B₂.eval * B₁.eval) hd he hAB_cn (Or.inl rfl)
  | succ n'' =>
    cases r3 with
    | zero =>
      rw [twoFactorDeflateBranchFL]
      exact chased_done_spec hμ0 hμ1 (hρ.sub 0) (twoFactorPot_base_chase (by omega)) h2N
        htn1 htm3 ht_chase d e (B₂.eval * B₁.eval) hd he hAB_cn
        (Or.inr (Or.inr (by ext i j; simp [Matrix.mul_apply])))
    | succ r'' =>
      cases m3 with
      | zero =>
        rw [twoFactorDeflateBranchFL]
        exact chased_done_spec hμ0 hμ1 (hρ.sub 0) (twoFactorPot_base_chase (by omega)) h2N
          htn1 htm3 ht_chase d e (B₂.eval * B₁.eval) hd he hAB_cn (Or.inr (Or.inl rfl))
      | succ m'' =>
        rw [twoFactorDeflateBranchFL]
        by_cases h01 : if hm'' : 0 < m'' then
            B₁.gBar 0 ⟨1, Nat.succ_lt_succ hm''⟩ = 0 else False
        · rw [dite_eq_left h01]
          have hm'' : 0 < m'' := by
            by_contra hnot; rw [dite_eq_right hnot] at h01; exact h01
          have hg01 : B₁.gBar 0 ⟨1, Nat.succ_lt_succ hm''⟩ = 0 := by rwa [dite_eq_left hm''] at h01
          have hsum := twoFactorPot_branch_h01 (n₀ := n₀) (r_max := r_max) (n_K := n_K)
            (t := t) (n'' := n'') (r'' := r'') (m'' := m'') htr (by omega)
          obtain ⟨⟨hdH, heH, heH_last⟩, hdel0_nn, hdel0_u, hdel_ps, hrank12, hsv12⟩ :=
            branch_h01_step hμ0 hμ1 hρ htn1 htm3 ht_chase
              (two_mul_lt_one_of_le hμ0 ((Nat.le_add_right _ _).trans hsum) h2N)
              hB₂₀ hps₂ hB₁₀ hB₁₀_u hps₁ d e hd he hm'' hg01
          let chase := chaseZeroColFL t d e (ρ.sub 1)
          have hrec := (ih _ (by omega)).2.2 t (n'' + 1) (r'' + 1) m'' rfl htn1 (by omega) htr
            B₂₀ B₂ (deleteColBDFL (0 : Fin (m'' + 1)) B₁₀ RoundEnv.zero)
            (deleteColBDFL (0 : Fin (m'' + 1)) B₁ (ρ.sub 2)) chase.1 chase.2 (ρ.sub 3) (hρ.sub 3)
            (two_mul_lt_one_of_le hμ0 ((Nat.le_add_left _ _).trans hsum) h2N)
            hB₂₀ hB₂₀_u hps₂ hdel0_nn hdel0_u hdel_ps hdH heH (fun ht _ ↦ heH_last ht)
          exact compose_defl_out hμ0 hsum h2N ⟨hrank12, hsv12⟩ hrec
        · rw [dite_eq_right h01]
          have hrow₁' := hrow₁ (Nat.succ_pos r'')
          have hbar1₁ : B₁.HasUnitFirstRowBarFrom 1 := by
            rw [BDRep.hasUnitFirstRowBarFrom_def]; intro i j hi hj
            rcases eq_or_lt_of_le hj with h1 | h2
            · have hm'' : 0 < m'' := by have := j.2; omega
              have hne : B₁.gBar 0 ⟨1, Nat.succ_lt_succ hm''⟩ ≠ 0 := fun hz ↦
                h01 (by rw [dite_eq_left hm'']; exact hz)
              rw [show i = 0 from Fin.ext hi,
                show j = ⟨1, Nat.succ_lt_succ hm''⟩ from Fin.ext h1.symm]
              exact (hB₁_u 0 ⟨1, Nat.succ_lt_succ hm''⟩ (by dsimp; omega)).resolve_left hne
            · exact (BDRep.hasUnitFirstRowBarFrom_def 2 B₁).mp hrow₁' i j hi h2
          let B₁' := rightOrthogElimRowAfterSecondBDFL B₁ (ρ.sub 4)
          obtain ⟨hB₁'₀_nn, hB₁'₀_u, _, hB₁'_ps, hB₁'_nn, _, _⟩ :=
            rightOrthogElimRowAfterSecondBDFL_spec hμ0 hμ1 (hρ.sub 4) hB₁₀ hB₁₀_u hps₁ hbar1₁
          have hcol₁' := rightOrthogElimRowAfterSecondBDFL_hasZeroFirstColSubdiag hcol₁ (ρ.sub 4)
          have hsup₁ := rightOrthogElimRowAfterSecondBDFL_firstRow_superdiag hbar1₁ (ρ.sub 4)
          have hbar1₁' : ∀ hm : 0 < m'', B₁'.gBar 0 ⟨1, Nat.succ_lt_succ hm⟩ = 1 := fun hm ↦
            (BDRep.hasUnitFirstRowBarFrom_def 1 B₁').mp hsup₁.2 0 ⟨1, Nat.succ_lt_succ hm⟩
              rfl le_rfl
          have hsum_dpos := twoFactorPot_branch_dpos (n₀ := n₀) (r_max := r_max) (n_K := n_K)
            (n'' := n'') (r'' := r'') (m'' := m'') (by omega) (by omega)
          have hstep1 := rightOrthogElimRowAfterSecondBDFL_twoFactor_stage_sv hμ0 hμ1 (hρ.sub 4)
            (two_mul_lt_one_of_le hμ0 ((Nat.le_add_right _ _).trans
              ((Nat.le_add_right _ _).trans hsum_dpos)) h2N)
            htn1 htm3 (fun q ↦ (hd q).le) he hB₁₀ hB₁₀_u hps₁ hbar1₁
            (B₂.isTotallyNonnegRect hB₂_nn)
          have hpeel := twoFactor_peelTopLeft_eval B₂ B₁' hcol₂ (hrow₂ (Nat.succ_pos n''))
            hcol₁' hsup₁.1 hbar1₁'
          let d_new := flMul (B₂.g 0 0) (B₁'.g 0 0) ((ρ.sub 6).pert 0)
          dsimp only
          by_cases hd0 : d_new = 0
          · rw [ite_eq_left hd0]
            have hsum := twoFactorPot_branch_d0 (n₀ := n₀) (r_max := r_max) (n_K := n_K)
              (t := t) (n'' := n'') (r'' := r'') (m'' := m'') htr (by omega)
            obtain ⟨⟨hdH, heH, heH_last⟩, hrank2, hsv2⟩ := branch_d0_step hμ0 hμ1 hρ htn1 htm3
              ht_chase (two_mul_lt_one_of_le hμ0 ((Nat.le_add_left _ _).trans
                ((Nat.le_add_right _ _).trans hsum)) h2N) hB₂_nn hB₁'_nn d e hd he hpeel hd0
            have hstep12 := svRelApprox_compose hμ0 (le_refl _)
              (two_mul_lt_one_of_le hμ0 ((Nat.le_add_right _ _).trans hsum) h2N)
              hstep1 ⟨hrank2, hsv2⟩
            let chase := chaseZeroColFL t d e (ρ.sub 5)
            have hrec := (ih _ (by omega)).2.2 t n'' r'' m'' rfl (by omega) (by omega) (by omega)
              B₂₀.peelTopLeft B₂.peelTopLeft
              (rightOrthogElimRowAfterSecondBDFL B₁₀ RoundEnv.zero).peelTopLeft B₁'.peelTopLeft
              chase.1 chase.2 (ρ.sub 8) (hρ.sub 8)
              (two_mul_lt_one_of_le hμ0 ((Nat.le_add_left _ _).trans hsum) h2N)
              (B₂₀.peelTopLeft_isNonneg hB₂₀) (B₂₀.peelTopLeft_isUnitNormalized hB₂₀_u)
              hps₂.peelTopLeft (BDRep.peelTopLeft_isNonneg hB₁'₀_nn)
              (BDRep.peelTopLeft_isUnitNormalized hB₁'₀_u) hB₁'_ps.peelTopLeft
              hdH heH (fun ht _ ↦ heH_last ht)
            exact compose_defl_out hμ0 hsum h2N hstep12 hrec
          · rw [ite_eq_right hd0]
            obtain ⟨hd_new_pos, he_new_nn, he_new_zero, hrank2, hsv2⟩ := branch_dpos_step hμ0 hμ1
              hρ htn1 htm3 (two_mul_lt_one_of_le hμ0 ((Nat.le_add_left _ _).trans
                ((Nat.le_add_right _ _).trans hsum_dpos)) h2N)
              hB₂_nn hB₁'_nn d e hd he hpeel hd0
            have hstep12 := svRelApprox_compose hμ0 (le_refl _)
              (two_mul_lt_one_of_le hμ0 ((Nat.le_add_right _ _).trans hsum_dpos) h2N)
              hstep1 ⟨hrank2, hsv2⟩
            let e_new := if hm : 0 < m'' then
              flMul d_new (B₁'.g 0 ⟨1, Nat.succ_lt_succ hm⟩) ((ρ.sub 7).pert 0) else 0
            have hrec := (ih _ (by omega)).2.2 (t + 1) n'' r'' m'' rfl (by omega) (by omega)
              (by omega) B₂₀.peelTopLeft B₂.peelTopLeft
              (rightOrthogElimRowAfterSecondBDFL B₁₀ RoundEnv.zero).peelTopLeft B₁'.peelTopLeft
              (Fin.snoc d d_new) (Fin.snoc e e_new) (ρ.sub 8) (hρ.sub 8)
              (two_mul_lt_one_of_le hμ0 ((Nat.le_add_left _ _).trans hsum_dpos) h2N)
              (B₂₀.peelTopLeft_isNonneg hB₂₀) (B₂₀.peelTopLeft_isUnitNormalized hB₂₀_u)
              hps₂.peelTopLeft (BDRep.peelTopLeft_isNonneg hB₁'₀_nn)
              (BDRep.peelTopLeft_isUnitNormalized hB₁'₀_u) hB₁'_ps.peelTopLeft
              (fun p ↦ Fin.lastCases (by rw [Fin.snoc_last]; exact hd_new_pos)
                (fun q ↦ by rw [Fin.snoc_castSucc]; exact hd q) p)
              (fun p ↦ Fin.lastCases (by rw [Fin.snoc_last]; exact he_new_nn)
                (fun q ↦ by rw [Fin.snoc_castSucc]; exact he q) p)
              (fun _ hm0 ↦ by
                rw [show (⟨(t + 1) - 1, (by omega : (t + 1) - 1 < t + 1)⟩ : Fin (t + 1)) =
                  Fin.last t from Fin.ext (by simp), Fin.snoc_last]; exact he_new_zero hm0)
            exact compose_defl_out hμ0 hsum_dpos h2N hstep12 hrec

private lemma mid_step {n₀ r_max n_K N : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (ih : ∀ m < N, BranchSpec n₀ r_max n_K μ m ∧ MidSpec n₀ r_max n_K μ m ∧
      LoopSpec n₀ r_max n_K μ m) : MidSpec n₀ r_max n_K μ N := by
  intro t lim n1 r2 m' hN hbound htn1 htm htr hr2_pos ht_chase B₂₀ B₂ B₁₀ B₁ d e ρ hρ h2N
    hB₂₀ hB₂₀_u hps₂ hcol₂ hB₁₀ hB₁₀_u hps₁ hcol₁ hd he hterm
  have hAB_cn := (B₂.isTotallyNonnegRect (hps₂.isNonneg hB₂₀)).mul
    (B₁.isTotallyNonnegRect (hps₁.isNonneg hB₁₀))
  rw [twoFactorDeflateMidFL]
  by_cases hn1 : n1 = 0
  · rw [dite_eq_left hn1]; subst hn1
    exact chased_done_spec hμ0 hμ1 (hρ.sub 0) (twoFactorPot_base_chase (by omega)) h2N
      htn1 htm ht_chase d e (B₂.eval * B₁.eval) hd he hAB_cn (Or.inl rfl)
  · rw [dite_eq_right hn1]
    have hspec3 := deleteZeroInnerColsRowBD2FL_spec hμ0 hμ1 r2 r2 le_rfl (hρ.sub 1)
      hB₂₀ hB₂₀_u hps₂ hcol₂ hB₁₀ hB₁₀_u hps₁ hcol₁ (fun j hj ↦ absurd hj (not_le_of_gt j.2))
    let inner3 := deleteZeroInnerColsRowBD2FL r2 r2 B₂ B₁ (ρ.sub 1)
    let inner3₀ := deleteZeroInnerColsRowBD2FL r2 r2 B₂₀ B₁₀ RoundEnv.zero
    rcases hspec3 with ⟨hr3_le_raw, hr3_pos_fn, hr3_eq, h20_nn, h20_u, h10_nn, h10_u, hps_fn,
      _, h2_u, h2_col, h2_bar, _, _, h1_col, hpert3⟩
    have hr3_le : inner3.1 ≤ r2 := hr3_le_raw
    have hr3_pos : 0 < inner3.1 := hr3_pos_fn hr2_pos
    obtain ⟨hps2_3, hps1_3⟩ := hps_fn hr3_eq
    have h2N1 := two_mul_lt_one_of_le hμ0 (twoFactorPot_mid_del_le (n₀ := n₀) (r_max := r_max)
      (n_K := n_K) (r3 := inner3.1) (by omega) (by omega) (by omega)) h2N
    have hstep1 := sv_rank_of_minor_pert hμ0 hμ1 h2N1 htn1 htm (fun q ↦ (hd q).le) he hAB_cn hpert3
    by_cases hr01 : if hr3 : 2 ≤ inner3.1 then inner3.2.1.gBar ⟨0, Nat.pos_of_ne_zero hn1⟩
        ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hr3⟩ = 0 else False
    · rw [dite_eq_left hr01]
      have hr3 : 2 ≤ inner3.1 := by
        by_contra hnot; rw [dite_eq_right hnot] at hr01; exact hr01
      have hg01 : inner3.2.1.gBar ⟨0, Nat.pos_of_ne_zero hn1⟩
          ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hr3⟩ = 0 := by rwa [dite_eq_left hr3] at hr01
      have hsum := twoFactorPot_mid_to_hr01 (n₀ := n₀) (r_max := r_max) (n_K := n_K)
        (n1 := n1) (r2 := r2) (r3 := inner3.1) (m' := m') hr3 hr3_le (by omega)
        (by omega) (by omega)
      let idx0 : Fin inner3.1 := ⟨0, by omega⟩
      have hcol0 : ∀ i : Fin n1, inner3.2.1.eval i idx0 = 0 := fun i ↦
        inner3.2.1.eval_col_eq_zero_of_gBar_firstRow_eq_zero
          (k := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hr3⟩) le_rfl (fun _ ↦ hg01) i
      obtain ⟨hd20_nn, hd20_u, hd2_ps, hd10_nn, hd10_u, hd1_ps, hrank2, hsv2⟩ :=
        innerDelete_hr01_step hμ0 hμ1 hρ htn1 htm
          (two_mul_lt_one_of_le hμ0 ((Nat.le_add_left _ _).trans
            ((Nat.le_add_right _ _).trans hsum)) h2N) (fun q ↦ (hd q).le) he idx0
          (BDRep.castDim_isNonneg rfl hr3_eq h20_nn)
          (BDRep.castDim_isUnitNormalized rfl hr3_eq h20_u) hps2_3
          (BDRep.castDim_isNonneg hr3_eq rfl h10_nn)
          (BDRep.castDim_isUnitNormalized hr3_eq rfl h10_u) hps1_3 hcol0
      have hstep12 := svRelApprox_compose hμ0 (le_refl _)
        (two_mul_lt_one_of_le hμ0 ((Nat.le_add_right _ _).trans hsum) h2N) hstep1 ⟨hrank2, hsv2⟩
      dsimp only
      have hrec := (ih _ (by omega)).2.2 t n1 (inner3.1 - 1) m' rfl htn1 htm (by omega)
        _ (deleteColBDFL idx0 inner3.2.1 (ρ.sub 2)) _ (deleteRowBDFL idx0 inner3.2.2 (ρ.sub 3))
        d e (ρ.sub 4) (hρ.sub 4) (two_mul_lt_one_of_le hμ0 ((Nat.le_add_left _ _).trans hsum) h2N)
        hd20_nn hd20_u hd2_ps hd10_nn hd10_u hd1_ps hd he hterm
      exact compose_defl_out hμ0 hsum h2N hstep12 hrec
    · rw [dite_eq_right hr01]
      have hbar1₂ : inner3.2.1.HasUnitFirstRowBarFrom 1 := by
        rw [BDRep.hasUnitFirstRowBarFrom_def]; intro i j hi hj
        rcases eq_or_lt_of_le hj with h1 | h2
        · have hr3 : 2 ≤ inner3.1 := by have := j.2; omega
          have hne : inner3.2.1.gBar ⟨0, Nat.pos_of_ne_zero hn1⟩
              ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hr3⟩ ≠ 0 := fun hz ↦
            hr01 (by rw [dite_eq_left hr3]; exact hz)
          rw [show i = ⟨0, Nat.pos_of_ne_zero hn1⟩ from Fin.ext hi,
            show j = ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hr3⟩ from Fin.ext h1.symm]
          exact (h2_u _ _ (by dsimp; omega)).resolve_left hne
        · exact (BDRep.hasUnitFirstRowBarFrom_def 2 _).mp h2_bar i j hi h2
      obtain ⟨hm3_le, hm3_eq, N_s, hsum, h20''_nn, h20''_u, h2''_ps, h2''_col, h2''_row,
          h40_nn, h40_u, h40_ps, h4_col, h4_bar, hrank123, hsv123⟩ :=
        mid_branch_step hμ0 hμ1 hρ htn1 htm hr3_le (by omega)
          (inner3₀.2.1.castDim rfl hr3_eq) inner3.2.1
          (inner3₀.2.2.castDim hr3_eq rfl) inner3.2.2
          (BDRep.castDim_isNonneg rfl hr3_eq h20_nn)
          (BDRep.castDim_isUnitNormalized rfl hr3_eq h20_u) hps2_3 h2_col hbar1₂
          (BDRep.castDim_isNonneg hr3_eq rfl h10_nn)
          (BDRep.castDim_isUnitNormalized hr3_eq rfl h10_u) hps1_3 h1_col d e hd he h2N hstep1
      have hrec := (ih _ (by omega)).1 t lim n1 inner3.1 _ rfl (by omega) htn1 (by omega)
        (by omega) ht_chase ((inner3₀.2.1.castDim rfl hr3_eq).zeroFirstRowFrom 1)
        (inner3.2.1.zeroFirstRowFrom 1)
        ((deleteZeroColsFromFirstRowBDFL m' m' _ RoundEnv.zero).2.castDim rfl hm3_eq) _ d e
        (ρ.sub 7) (hρ.sub 7) (two_mul_lt_one_of_le hμ0 ((Nat.le_add_left _ _).trans hsum) h2N)
        h20''_nn h20''_u h2''_ps h2''_col (fun _ ↦ h2''_row)
        h40_nn h40_u h40_ps h4_col (fun _ ↦ h4_bar) hd he
      exact compose_defl_out hμ0 hsum h2N ⟨hrank123, hsv123⟩ hrec

private lemma loop_step {n₀ r_max n_K N : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (ih : ∀ m < N, BranchSpec n₀ r_max n_K μ m ∧ MidSpec n₀ r_max n_K μ m ∧
      LoopSpec n₀ r_max n_K μ m) : LoopSpec n₀ r_max n_K μ N := by
  intro t n' r' m' hN htn htm htr B₂₀ B₂ B₁₀ B₁ d e ρ hρ h2N
    hB₂₀ hB₂₀_u hps₂ hB₁₀ hB₁₀_u hps₁ hd he hterm
  have hAB_cn := (B₂.isTotallyNonnegRect (hps₂.isNonneg hB₂₀)).mul
    (B₁.isTotallyNonnegRect (hps₁.isNonneg hB₁₀))
  rcases n' with _ | n'
  · rcases m' with _ | m'
    · rw [twoFactorDeflateLoopFL]
      exact unchased_done_spec hμ0 h2N htn htm d e _ hd he (fun ht ↦ hterm ht rfl) (Or.inl rfl)
    · rw [twoFactorDeflateLoopFL]
      exact chased_done_spec hμ0 hμ1 (hρ.sub 0) (twoFactorPot_loop_chase (by omega)) h2N
        htn htm (by omega) d e _ hd he hAB_cn (Or.inl rfl)
  · rcases m' with _ | m'
    · rw [twoFactorDeflateLoopFL]
      exact unchased_done_spec hμ0 h2N htn htm d e _ hd he (fun ht ↦ hterm ht rfl) (Or.inr rfl)
    · rcases r' with _ | r'
      · rw [twoFactorDeflateLoopFL]
        exact chased_done_spec hμ0 hμ1 (hρ.sub 0) (twoFactorPot_loop_chase (by omega)) h2N
          htn htm (by omega) d e _ hd he hAB_cn
          (Or.inr (Or.inr (by ext i j; simp [Matrix.mul_apply])))
      · rw [twoFactorDeflateLoopFL]
        obtain ⟨hn1_le_raw, hr1_le_raw, hr1_pos, hr1_eq, hn1_eq, N_s, hsum, hL0_nn, hL0_u, hL_ps,
            hL_col, h1'0_nn, h1'0_u, h1'_ps, h1'_col, hrank1234, hsv1234⟩ :=
          loop_to_mid_step (r_max := r_max) hμ0 hμ1 hρ htn htm (by omega) B₂₀ B₂ B₁₀ B₁
            hB₂₀ hB₂₀_u hps₂ hB₁₀ hB₁₀_u hps₁ d e hd he h2N
        let inner1 := deleteZeroInnerRowsColBDFL (r' + 1) (r' + 1) B₂ B₁ (ρ.sub 1)
        let inner1₀ := deleteZeroInnerRowsColBDFL (r' + 1) (r' + 1) B₂₀ B₁₀ RoundEnv.zero
        let step2 := deleteZeroRowsFromFirstColBDFL (n' + 1) (n' + 1)
          (absorbColElimRightBDFL inner1.2.1 inner1.2.2 (ρ.sub 2)) (ρ.sub 3)
        have hn1_le : step2.1 ≤ n' + 1 := hn1_le_raw
        have hr1_le : inner1.1 ≤ r' + 1 := hr1_le_raw
        have hrec := (ih _ (by omega)).2.1 t (n' + 1 + (r' + 1) + (m' + 1)) step2.1 inner1.1
          (m' + 1) rfl (by omega) (by omega) htm (by omega) hr1_pos (by omega)
          (leftOrthogElimColBDFL ((deleteZeroRowsFromFirstColBDFL (n' + 1) (n' + 1) _
            RoundEnv.zero).2.castDim hn1_eq rfl) RoundEnv.zero)
          (leftOrthogElimColBDFL step2.2 (ρ.sub 4))
          ((inner1₀.2.2.castDim hr1_eq rfl).zeroFirstCol) inner1.2.2.zeroFirstCol d e (ρ.sub 5)
          (hρ.sub 5) (two_mul_lt_one_of_le hμ0 ((Nat.le_add_left _ _).trans hsum) h2N)
          hL0_nn hL0_u hL_ps hL_col h1'0_nn h1'0_u h1'_ps h1'_col hd he
          (fun _ hm0 ↦ False.elim (Nat.succ_ne_zero m' hm0))
        exact compose_defl_out hμ0 hsum h2N ⟨hrank1234, hsv1234⟩ hrec

private lemma twoFactorDeflateAllFL_spec (n₀ r_max n_K : ℕ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    ∀ N, BranchSpec n₀ r_max n_K μ N ∧ MidSpec n₀ r_max n_K μ N ∧ LoopSpec n₀ r_max n_K μ N :=
  fun N ↦ Nat.strongRecOn N fun _ ih ↦
    ⟨branch_step hμ0 hμ1 ih, mid_step hμ0 hμ1 ih, loop_step hμ0 hμ1 ih⟩

private lemma twoFactorDeflateLoopFL_spec {n₀ r_max n_K : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (t n' r' m' : ℕ) (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K) (htr : t + r' ≤ r_max)
    (B₂₀ B₂ : BDRep n' r' ℝ) (B₁₀ B₁ : BDRep r' m' ℝ) (d e : Fin t → ℝ) (ρ : RoundEnv)
    (hρ : ρ.BoundedBy μ) (h2N : 2 * ((twoFactorPot n₀ r_max n_K n' r' m' : ℕ) : ℝ) * μ < 1)
    (hB₂₀ : B₂₀.IsNonneg) (hB₂₀_u : B₂₀.IsUnitNormalized) (hps₂ : B₂₀.PosScaled B₂)
    (hB₁₀ : B₁₀.IsNonneg) (hB₁₀_u : B₁₀.IsUnitNormalized) (hps₁ : B₁₀.PosScaled B₁)
    (hd : ∀ p, 0 < d p) (he : ∀ p, 0 ≤ e p)
    (hterm : ∀ ht : 0 < t, m' = 0 → e ⟨t - 1, by omega⟩ = 0) :
    let M_in := deflateStageMatrix n₀ n_K t n' m' htn htm d e (B₂.eval * B₁.eval)
    let out := twoFactorDeflateLoopFL t n' r' m' htn htm B₂ B₁ d e ρ
    (∀ p, 0 < out.d p) ∧ (∀ p, 0 ≤ out.e p) ∧ out.rBar = M_in.rank ∧
      ∀ i : Fin (min n₀ n_K), SVRelApprox (twoFactorPot n₀ r_max n_K n' r' m') μ
        ((M_in.toEuclideanLin).singularValues i)
        ((out.stageMatrix.toEuclideanLin).singularValues i) :=
  (twoFactorDeflateAllFL_spec n₀ r_max n_K hμ0 hμ1 _).2.2 t n' r' m' rfl htn htm htr
    B₂₀ B₂ B₁₀ B₁ d e ρ hρ h2N hB₂₀ hB₂₀_u hps₂ hB₁₀ hB₁₀_u hps₁ hd he hterm

/-- Explicit `9000 * max (n₀² r) (n_K² r)` upper bound on the initial two-factor potential
`twoFactorPot n₀ r n_K n₀ r n_K` whenever `1 ≤ r ≤ min n₀ n_K`. -/
theorem twoFactorDeflatePot_le {n₀ r n_K : ℕ} (hr_pos : 0 < r) (hr0 : r ≤ n₀) (hrK : r ≤ n_K) :
    twoFactorPot n₀ r n_K n₀ r n_K ≤ 9000 * max (n₀ ^ 2 * r) (n_K ^ 2 * r) := by
  let m := max n₀ n_K
  let M := m ^ 2 * r
  have hm0 : n₀ ≤ m := le_max_left n₀ n_K
  have hmK : n_K ≤ m := le_max_right n₀ n_K
  have hm_pos : 0 < m := lt_of_lt_of_le hr_pos (le_trans hr0 hm0)
  have hrm : r ≤ m := le_trans hr0 hm0
  have hM_eq : M = max (n₀ ^ 2 * r) (n_K ^ 2 * r) := by
    dsimp only [M, m]; rcases le_total n₀ n_K with h | h
    · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_right r (Nat.pow_le_pow_left h 2))]
    · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_right r (Nat.pow_le_pow_left h 2))]
  have hmr_le : m * r ≤ M := by
    dsimp only [M]; rw [sq]; exact Nat.mul_le_mul_right r (Nat.le_mul_of_pos_left m hm_pos)
  have hr1_le : r + 1 ≤ 2 * r := by omega
  have hS_le : n₀ + n_K + 2 ≤ 4 * m := by omega
  have hunit_mul_m : twoFactorLoopUnit n₀ r n_K * m ≤ 2410 * M := by
    have ha : (n₀ + n_K + 2) * (r + 1) * m ≤ 8 * M :=
      (Nat.mul_le_mul_right m (Nat.mul_le_mul hS_le hr1_le)).trans_eq (by dsimp only [M]; ring)
    have hb : r * r * m ≤ M :=
      (Nat.mul_le_mul_right m (Nat.mul_le_mul_right r hrm)).trans_eq (by dsimp only [M]; ring)
    have hc : m ≤ M := (Nat.le_mul_of_pos_right m hr_pos).trans hmr_le
    dsimp only [twoFactorLoopUnit]
    rw [show (300 * (n₀ + n_K + 2) * (r + 1) + 8 * r * r + 2) * m =
      300 * ((n₀ + n_K + 2) * (r + 1) * m) + 8 * (r * r * m) + 2 * m by ring]
    linarith
  have hunit_le : twoFactorLoopUnit n₀ r n_K ≤ 2410 * M :=
    (Nat.le_mul_of_pos_right _ hm_pos).trans hunit_mul_m
  have hn0_term : 60 * n₀ * (r + 1) * n₀ ≤ 120 * M :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 60 hm0) hr1_le) hm0).trans_eq
      (by dsimp only [M]; ring)
  have hnK_term : 60 * n_K * (r + 1) * n_K ≤ 120 * M :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 60 hmK) hr1_le) hmK).trans_eq
      (by dsimp only [M]; ring)
  have hr_pre : 60 * r * (n₀ + n_K + 2) * r ≤ 240 * M :=
    (Nat.mul_le_mul_right r (Nat.mul_le_mul (Nat.mul_le_mul_left 60 (le_trans hrK hmK))
      hS_le)).trans_eq (by dsimp only [M]; ring)
  have hunit_mul_r : twoFactorLoopUnit n₀ r n_K * r ≤ 2410 * M :=
    (Nat.mul_le_mul_left _ hrm).trans hunit_mul_m
  have hunit_mul_nK : twoFactorLoopUnit n₀ r n_K * n_K ≤ 2410 * M :=
    (Nat.mul_le_mul_left _ hmK).trans hunit_mul_m
  have h8r2 : 8 * r * r ≤ 8 * M := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left 8 ((Nat.mul_le_mul_right r hrm).trans hmr_le)
  rw [← hM_eq, twoFactorPot_def]; simp only [Nat.add_mul]; linarith

/-- **Full floating-point specification of `twoFactorDeflateFL`.** Under
`2 * (9000 * max (n₀² r) (n_K² r)) * μ < 1`, `twoFactorDeflateFL B₂ B₁ ρ` returns strictly
positive `d`, nonnegative `e`, exact rank `out.rBar = (B₂.eval * B₁.eval).rank`, and singular
values within `SVRelApprox (9000 * max (n₀² r) (n_K² r)) μ` of `B₂.eval * B₁.eval`. -/
theorem twoFactorDeflateFL_spec {n₀ r n_K : ℕ} (hr0 : r ≤ n₀) (hrK : r ≤ n_K)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) {ρ : RoundEnv} (hρ : ρ.BoundedBy μ)
    (h2N : 2 * ((9000 * max (n₀ ^ 2 * r) (n_K ^ 2 * r) : ℕ) : ℝ) * μ < 1)
    {B₂₀ B₂ : BDRep n₀ r ℝ} {B₁₀ B₁ : BDRep r n_K ℝ}
    (hB₂₀ : B₂₀.IsNonneg) (hB₂₀_u : B₂₀.IsUnitNormalized) (hps₂ : B₂₀.PosScaled B₂)
    (hB₁₀ : B₁₀.IsNonneg) (hB₁₀_u : B₁₀.IsUnitNormalized) (hps₁ : B₁₀.PosScaled B₁) :
    let out := twoFactorDeflateFL B₂ B₁ ρ
    (∀ p, 0 < out.d p) ∧ (∀ p, 0 ≤ out.e p) ∧ out.rBar = (B₂.eval * B₁.eval).rank ∧
      ∀ i : Fin (min n₀ n_K),
        SVRelApprox (9000 * max (n₀ ^ 2 * r) (n_K ^ 2 * r)) μ
          (((B₂.eval * B₁.eval).toEuclideanLin).singularValues i)
          ((out.stageMatrix.toEuclideanLin).singularValues i) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hprod0 : B₂.eval * B₁.eval = 0 := by ext i j; simp [Matrix.mul_apply]
    have hout_eq : twoFactorDeflateFL B₂ B₁ ρ =
        ⟨0, Nat.zero_le n₀, Nat.zero_le n_K, Fin.elim0, Fin.elim0⟩ := by
      dsimp only [twoFactorDeflateFL]
      cases n₀ <;> cases n_K <;> simp [twoFactorDeflateLoopFL, chaseZeroColFL_zero]
    rw [hout_eq, hprod0]
    have hstage0 : (⟨0, Nat.zero_le n₀, Nat.zero_le n_K, Fin.elim0,
        Fin.elim0⟩ : DeflationFLOutput n₀ n_K).stageMatrix = 0 := by
      ext i j; simp [DeflationFLOutput.stageMatrix_def, deflateStageMatrix_apply]
    refine ⟨fun p ↦ Fin.elim0 p, fun p ↦ Fin.elim0 p, by simp, fun i ↦ ?_⟩
    rw [hstage0]; exact (SVRelApprox.refl μ _).mono (Nat.zero_le _) hμ0 h2N
  · have hpot_le := twoFactorDeflatePot_le hr_pos hr0 hrK
    have hspec := twoFactorDeflateLoopFL_spec (n₀ := n₀) (r_max := r) (n_K := n_K)
      hμ0 hμ1 0 n₀ r n_K (by omega) (by omega) (by omega) B₂₀ B₂ B₁₀ B₁ Fin.elim0 Fin.elim0
      ρ hρ (two_mul_lt_one_of_le hμ0 hpot_le h2N) hB₂₀ hB₂₀_u hps₂ hB₁₀ hB₁₀_u hps₁
      (fun p ↦ Fin.elim0 p) (fun p ↦ Fin.elim0 p) (fun ht _ ↦ False.elim (Nat.not_lt_zero 0 ht))
    dsimp only at hspec; rw [deflateStageMatrix_zero] at hspec
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, fun i ↦ (hspec.2.2.2 i).mono hpot_le hμ0 h2N⟩

end TwoFactorDeflationFLSpec

/-! ### 5. Floating-Point Algorithm 2 Periodic Deflation -/

section PeriodicDeflationFL

/-- **Floating-point Algorithm 2 periodic deflation (`periodicDeflateFL`).** Splits `P` at the
minimum-dimension index `T = minDimCutIndex dims K`, condenses `B₂ = P.leftSplitBDRepFL T` and
`B₁ = P.rightSplitBDRepFL T`, and applies `twoFactorDeflateFL`. -/
def periodicDeflateFL {K : ℕ} {dims : ℕ → ℕ} (P : BidiagProd K dims ℝ) (ρ : RoundEnv) :
    DeflationFLOutput (dims 0) (dims K) :=
  let T := minDimCutIndex dims K
  have hT : T ≤ K := (minDimCutIndex_spec dims K).1
  let B₂ := P.leftSplitBDRepFL T (ρ.sub 0)
  let B₁ := P.rightSplitBDRepFL T hT (ρ.sub 1)
  twoFactorDeflateFL B₂ B₁ (ρ.sub 2)

/-- **Full floating-point accuracy and rank theorem for Algorithm 2 (`periodicDeflateFL`).**
Whenever `P.IsNonneg`, `T = minDimCutIndex dims K`, `r = dims T`, `C = r * P.totalPairs +
max (dims 0 ^ 2 * r) (dims K ^ 2 * r)`, and `2 * (9000 * C) * μ < 1`, `periodicDeflateFL P ρ`
produces strictly positive `d`, nonnegative `e`, exact matrix rank `out.rBar = P.eval.rank`, and
singular values within `SVRelApprox (9000 * C) μ` of `P.eval`. -/
theorem periodicDeflateFL_spec {K : ℕ} {dims : ℕ → ℕ} {P : BidiagProd K dims ℝ}
    (hP : P.IsNonneg) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) {ρ : RoundEnv} (hρ : ρ.BoundedBy μ) :
    let T := minDimCutIndex dims K
    let r := dims T
    let C := r * P.totalPairs + max (dims 0 ^ 2 * r) (dims K ^ 2 * r)
    2 * ((9000 * C : ℕ) : ℝ) * μ < 1 →
    let out := periodicDeflateFL P ρ
    (∀ p, 0 < out.d p) ∧ (∀ p, 0 ≤ out.e p) ∧ out.rBar = P.eval.rank ∧
      ∀ i : Fin (min (dims 0) (dims K)),
        SVRelApprox (9000 * C) μ ((P.eval.toEuclideanLin).singularValues i)
          ((out.stageMatrix.toEuclideanLin).singularValues i) := by
  intro T r C h2N
  dsimp only [periodicDeflateFL]
  have hT_spec := minDimCutIndex_spec dims K
  have hT : T ≤ K := hT_spec.1
  have hr0 : r ≤ dims 0 := hT_spec.2 0 (Nat.zero_le K)
  have hrK : r ≤ dims K := hT_spec.2 K le_rfl
  obtain ⟨h20_nn, h20_u, _, h2_ps, _, _⟩ := P.leftSplitBDRepFL_spec hT hP hμ0 hμ1 (hρ.sub 0)
  obtain ⟨h10_nn, h10_u, _, h1_ps, _, _⟩ := P.rightSplitBDRepFL_spec hT hP hμ0 hμ1 (hρ.sub 1)
  let B₂ := P.leftSplitBDRepFL T (ρ.sub 0)
  let B₁ := P.rightSplitBDRepFL T hT (ρ.sub 1)
  have h2N_defl : 2 * ((9000 * max (dims 0 ^ 2 * r) (dims K ^ 2 * r) : ℕ) : ℝ) * μ < 1 :=
    two_mul_lt_one_of_le hμ0 (Nat.mul_le_mul_left 9000 (Nat.le_add_left _ _)) h2N
  obtain ⟨hd_out, he_out, hrank2, hsv2⟩ := twoFactorDeflateFL_spec hr0 hrK hμ0 hμ1 (hρ.sub 2)
    h2N_defl h20_nn h20_u h2_ps h10_nn h10_u h1_ps
  rcases Nat.eq_zero_or_pos r with hr_zero | hr_pos
  · have hP_eval0 : P.eval = 0 := by
      rw [P.eval_eq_leftSplit_mul_rightSplit hT]; ext i j; exact Matrix.mul_apply.trans
        (Finset.sum_eq_zero fun s _ ↦ absurd (Nat.lt_of_lt_of_eq s.2 hr_zero) (Nat.not_lt_zero _))
    have hB_eval0 : B₂.eval * B₁.eval = 0 := by
      ext i j; exact Matrix.mul_apply.trans
        (Finset.sum_eq_zero fun s _ ↦ absurd (Nat.lt_of_lt_of_eq s.2 hr_zero) (Nat.not_lt_zero _))
    refine ⟨hd_out, he_out, by rw [hrank2, hB_eval0, hP_eval0], fun i ↦ ?_⟩
    have hs := hsv2 i
    rwa [hB_eval0, ← hP_eval0, show 9000 * max (dims 0 ^ 2 * r) (dims K ^ 2 * r) = 9000 * C by
      simp [C, hr_zero]] at hs
  · have hsum : P.totalPairs * (121 * (r + 1)) +
        9000 * max (dims 0 ^ 2 * r) (dims K ^ 2 * r) ≤ 9000 * C := by
      have h1 : P.totalPairs * (121 * (r + 1)) ≤ 9000 * (r * P.totalPairs) :=
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 121 (show r + 1 ≤ 2 * r by omega))).trans
          (Nat.le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ (by omega : 242 ≤ 9000)))
      dsimp only [C]; linarith
    have h2N1 : 2 * ((P.totalPairs * (121 * (dims T + 1)) : ℕ) : ℝ) * μ < 1 :=
      two_mul_lt_one_of_le hμ0 (Nat.le_trans (Nat.le_add_right _ _) hsum) h2N
    obtain ⟨_, hrank1, hsv1⟩ :=
      P.splitBDRepFL_minor_sv_spec hT hP hμ0 hμ1 h2N1 (hρ.sub 0) (hρ.sub 1)
    exact compose_defl_out hμ0 hsum h2N ⟨hrank1, hsv1⟩ ⟨hd_out, he_out, hrank2, hsv2⟩

end PeriodicDeflationFL

end
end Papers.arxiv_2510_10502
