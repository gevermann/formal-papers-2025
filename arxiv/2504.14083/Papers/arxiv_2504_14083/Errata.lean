module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sean Molesky, Pengning Chao, Alessio Amaolo, and Alejandro W. Rodriguez,
"Inferring Structure via Duality for Photonic Inverse Design", arXiv:2504.14083 (staged source),
https://arxiv.org/abs/2504.14083. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Papers.arxiv_2504_14083.ScatteringAndSubsetSum
public import Papers.arxiv_2504_14083.SionDuality

import TauCeti.Analysis.Matrix.PosDef

/-!
# Counterexamples and Repaired Formulations for Source Discrepancies

Formal counterexamples demonstrating each statement discrepancy in `arXiv:2504.14083`
(`verlan.tex`), paired with verification of the repaired formulations from `Defs.lean`,
`SchurComplement.lean`, `ScatteringAndSubsetSum.lean`, `SionDuality.lean`, and `VerlanScheme.lean`,
together with a joint `n = 2` non-diagonal complex Hermitian non-vacuity witness.

## Main declarations

- **Dual multiplier cone sign discrepancy (`verlan.tex` lines 269, 279, 353, 411, 445)**:
  - `Optimization.CompactQCQP.literalDualCone`, `Optimization.CompactQCQP.literalDualCone_def`,
    `Optimization.CompactQCQP.mem_literalDualCone_iff`,
    `Optimization.CompactQCQP.errataDualConeQCQP`: literal cone $\bm{A}_{\bm{\phi}} \succeq
    \bm{A}_o$ and a concrete `CompactQCQP (Fin 5) (Fin 1)` counterexample.
  - `Optimization.CompactQCQP.zero_mem_literalDualCone_errataDualConeQCQP`,
    `Optimization.CompactQCQP.not_concaveOn_lagrangian_zero_errataDualConeQCQP`,
    `Optimization.CompactQCQP.literalDualVal_errataDualConeQCQP`,
    `Optimization.CompactQCQP.literalSionVal_errataDualConeQCQP`,
    `Optimization.CompactQCQP.sionVal_eq_dualVal_errataDualConeQCQP`: refutation of concavity
    and Lemma 0 under `literalDualCone` (`0 ≠ 1`), contrasted with `sionVal_eq_dualVal` (`1 = 1`)
    under the corrected `dualCone`.
- **Lemma 2 discrepancies (`verlan.tex` lines 384–385, 394, 405–406)**:
  - `Optimization.CompactQCQP.errataLemma2QCQP`,
    `Optimization.CompactQCQP.errataLemma2QCQP_pinv_not_mem_ker`: dual minimizer at
    $\phi_\star = 1/2$ and Sion maximizer $\tilde{x}_\star = 1$ whose pseudoinverse point
    $x_\star = 2$ lies outside $F_{\bm{\kappa}}$, violating $\tilde{x}_\star - x_\star \in
    \ker \bm{A}_{\bm{\psi}_\star}$ and $\ker \bm{A}_{\bm{\phi}_\star}$.
  - `Optimization.CompactQCQP.errataLemma2KerQCQP`,
    `Optimization.CompactQCQP.errataLemma2KerQCQP_mem_ker_psi_not_ker_phi`: singular dual
    minimizer at $\phi_\star = 1$ satisfying Sharp Lemma 2
    ($\tilde{x}_\star - x_\star \in \ker \bm{A}_{\bm{\psi}_\star}$) while
    $\tilde{x}_\star - x_\star \notin \ker \bm{A}_{\bm{\phi}_\star}$.
- **Constrained dual strict decrease (`verlan.tex` lines 280–284)**:
  - `Optimization.CompactQCQP.errataLemma2QCQP_not_dualFun_lt_add_kappa`,
    `Optimization.CompactQCQP.errataLemma2QCQP_unconstrainedDual_lt`: on `errataLemma2QCQP` at
    $\phi = 1/2$, the unconstrained maximizer $2 \notin F_{\bm{\kappa}}$, yet no $\delta > 0$
    strictly decreases the constrained `dualFun`, whereas
    `exists_unconstrainedDual_lt_of_not_mem_kappaSet` strictly decreases the unconstrained dual.
- **Observation (Oa) (`verlan.tex` lines 485–488)**:
  - `Optimization.CompactQCQP.errataDualConeQCQP_not_isStronglyDual_forall_s`: replacing `obj.s`
    by any linear perturbation `r : EuclideanSpace ℂ (Fin 1)` leaves `primalVal = 0` and
    `(1 : EReal) ≤ dualVal`, so `¬ IsStronglyDual` for every `r`.
- **Schur complement positive semidefiniteness (`verlan.tex` line 643)**:
  - `Optimization.CompactQCQP.schur_fromBlocks_posSemidef_not_posDef`: `fromBlocks 1 0 0 0` is
    positive semidefinite while `0 - 0ᴴ * 1⁻¹ * 0` is not positive definite (contrast with
    `Matrix.posSemidef_fromBlocks_iff_schur₁₁`).
- **Lemma 3 Remark (`verlan.tex` lines 439–440)**:
  - `Optimization.CompactQCQP.errata_lemma3_remark_counterexample`: `Fin 2 × Fin 1` counterexample
    with `0 ∈ interior kappaSet` and `0 < c_φ ∨ s_φ ≠ 0` on unit recession directions where
    uniform positivity fails because `0 ∉ feasibleSet`.
- **Observation (Oc) constant-sign discrepancy (`verlan.tex` line 496)**:
  - `Optimization.CompactQCQP.errataObsOcQCQP`,
    `Optimization.CompactQCQP.errataObsOcQCQP_scattering_not_feasible`: `Fin 2 × Fin 2` scattering
    witness with `∀ j, (con j).c ≤ 0` and `(X_full⁻¹ - G₀) *ᵥ x = s` yet `x ∉ feasibleSet`.
- **Eq. `\label{matCns}` missing factor of `2` (`verlan.tex` line 142)**:
  - `Optimization.CompactQCQP.errata_matCns_factor_two`: invertible `Fin 2` scattering solution
    where the recast RHS vanishes while the literal factor-`1` LHS is `-2 ≠ 0`.
- **Lagrangian constant term `c_o` (`verlan.tex` line 241, eq. `\label{Lform}`)**:
  - `Optimization.CompactQCQP.errataLagrangianConstQCQP`,
    `Optimization.CompactQCQP.errataLagrangianConstQCQP_literal_lt_primalVal`: unit-disk QCQP with
    `obj.c = 1` where omitting `c_o` in `\label{Lform}` drops the dual infimum to `0 < 1`.
- **Scrape boundary condition `s_o - A_o x ≠ 0` (`verlan.tex` line 549)**:
  - `Optimization.CompactQCQP.errata_verlan_boundary_interior_max`: unit-disk QCQP where
    `∀ x ∈ P.sionSet, ‖A_o x‖ ≤ ‖s_o‖` holds and `x = 0` maximizes `P.obj.eval` on `P.sionSet`,
    yet `0 ∉ frontier P.sionSet`.
- **Joint intended-domain non-vacuity witness (`n = 2`, non-diagonal Hermitian)**:
  - `Optimization.CompactQCQP.nonDiagScatteringSource`,
    `Optimization.CompactQCQP.nonDiagScatteringU`, `Optimization.CompactQCQP.nonDiagObjA`,
    `Optimization.CompactQCQP.nonDiagQ₀`, `Optimization.CompactQCQP.nonDiagQ₁`,
    `Optimization.CompactQCQP.nonDiagWitnessQCQP`,
    `Optimization.CompactQCQP.nonDiagWitnessQCQP_nonVacuous`: concrete `Fin 2 × Fin 2` scattering
    QCQP with complex non-real off-diagonal entries, `obj.A ≠ 0`, nonempty `feasibleSet`,
    `strictDualCone`, and `sionSet`, and `sionVal = dualVal`.

## Source correspondence

- `arXiv:2504.14083` (`verlan.tex`): lines 142, 241, 269, 279, 280–284, 353, 384–385, 394,
  405–406, 411, 429, 439–440, 445, 485–488, 496, 549, 643.

## Formalization Notes

- This module collects verified formal counterexamples and non-vacuity witnesses documenting the
  statement discrepancies itemized in `Defs.lean`, `SchurComplement.lean`,
  `ScatteringAndSubsetSum.lean`, `SionDuality.lean`, and `VerlanScheme.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2504_14083

open Set
open scoped ComplexOrder _root_.Matrix MatrixOrder

noncomputable section

namespace Optimization

namespace CompactQCQP

/-! ### 1. Dual multiplier cone sign discrepancy (`verlan.tex` lines 269, 279, 353, 411, 445) -/

section DualConeErrata

variable {J n : Type*} [Fintype J] [Fintype n]

/-- Dual multiplier cone using the reversed quadratic sign condition
$\{\bm{\phi} \ge \bm{0} \mid \bm{A}_o \preceq \bm{A}_{\bm{\phi}}\}$ rather than
$\bm{A}_o + \bm{A}_{\bm{\phi}} \succeq \bm{0}$. -/
def literalDualCone (P : CompactQCQP J n) : Set (J → ℝ) :=
  {φ | (∀ j, 0 ≤ φ j) ∧ P.obj.A ≤ (P.compositeQuad φ).A}

/-- Definitional unfolding of `CompactQCQP.literalDualCone`. -/
lemma literalDualCone_def (P : CompactQCQP J n) :
    P.literalDualCone = {φ | (∀ j, 0 ≤ φ j) ∧ P.obj.A ≤ (P.compositeQuad φ).A} := rfl

@[simp, grind =]
lemma mem_literalDualCone_iff (P : CompactQCQP J n) (φ : J → ℝ) :
    φ ∈ P.literalDualCone ↔ (∀ j, 0 ≤ φ j) ∧ P.obj.A ≤ (P.compositeQuad φ).A := .rfl

end DualConeErrata

private lemma fin1_eval_normSq (q : ComplexQuad (Fin 1)) (hA : q.A = -1) (hs : q.s = 0)
    (hc : q.c = 0) (x : EuclideanSpace ℂ (Fin 1)) :
    q.eval x = (x.ofLp 0).re ^ 2 + (x.ofLp 0).im ^ 2 := by
  rw [ComplexQuad.eval_def, hs, hA, hc, WithLp.ofLp_zero, star_zero, zero_dotProduct,
    Complex.zero_re, mul_zero, zero_sub, add_zero, Matrix.neg_mulVec, Matrix.one_mulVec,
    dotProduct_neg, Complex.neg_re, neg_neg, dotProduct, Fin.sum_univ_one, Pi.star_apply,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma fin1_eval_ball (q : ComplexQuad (Fin 1)) (hA : q.A = 1) (hs : q.s = 0)
    (hc : q.c = 1) (x : EuclideanSpace ℂ (Fin 1)) :
    q.eval x = 1 - ((x.ofLp 0).re ^ 2 + (x.ofLp 0).im ^ 2) := by
  rw [ComplexQuad.eval_def, hs, hA, hc, WithLp.ofLp_zero, star_zero, zero_dotProduct,
    Complex.zero_re, mul_zero, zero_sub, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one,
    Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma fin1_eval_linear (q : ComplexQuad (Fin 1)) (hA : q.A = 0) (hc : q.c = 0)
    (x : EuclideanSpace ℂ (Fin 1)) :
    q.eval x = 2 * (star (q.s.ofLp 0) * x.ofLp 0).re := by
  rw [ComplexQuad.eval_def, hA, hc, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re,
    sub_zero, add_zero, dotProduct, Fin.sum_univ_one, Pi.star_apply]

/-- Concrete `CompactQCQP (Fin 5) (Fin 1)` witness refuting concavity of `lagrangian 0` and
minimax equality under `literalDualCone`, as well as unconditional strong duality under arbitrary
linear objective perturbations. -/
def errataDualConeQCQP : CompactQCQP (Fin 5) (Fin 1) where
  obj := ⟨0, -1, Matrix.isHermitian_one.neg, 0⟩
  con := ![
    ⟨0, 1, Matrix.isHermitian_one, 1⟩,
    ⟨WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℂ)), 0, Matrix.isHermitian_zero, 0⟩,
    ⟨WithLp.toLp 2 (fun _ ↦ (-1 / 2 : ℂ)), 0, Matrix.isHermitian_zero, 0⟩,
    ⟨WithLp.toLp 2 (fun _ ↦ (Complex.I / 2 : ℂ)), 0, Matrix.isHermitian_zero, 0⟩,
    ⟨WithLp.toLp 2 (fun _ ↦ (-Complex.I / 2 : ℂ)), 0, Matrix.isHermitian_zero, 0⟩
  ]
  κ := ![1, 0, 0, 0, 0]
  κ_nonneg j := by fin_cases j <;> norm_num
  feasible_nonempty := ⟨0, Set.mem_iInter.mpr fun j ↦ by
    fin_cases j <;> simp [ComplexQuad.mem_feasibleSet_iff, ComplexQuad.eval_def]⟩
  compact_kappa := ComplexQuad.isCompact_feasibleSet_of_posDef (by
    rw [ComplexQuad.A_sum]
    simp only [Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ComplexQuad.A_smul, one_smul, zero_smul, add_zero]
    exact Matrix.PosDef.one)

private lemma errataDualConeQCQP_kappaQuad_eq :
    errataDualConeQCQP.kappaQuad = errataDualConeQCQP.con 0 := by
  rw [kappaQuad_def, compositeQuad_def]
  simp only [Fin.sum_univ_five, Fin.isValue, errataDualConeQCQP, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, one_smul, zero_smul, add_zero]

private lemma errataDualConeQCQP_mem_kappaSet_iff (x : EuclideanSpace ℂ (Fin 1)) :
    x ∈ errataDualConeQCQP.kappaSet ↔ (x.ofLp 0).re ^ 2 + (x.ofLp 0).im ^ 2 ≤ 1 := by
  rw [mem_kappaSet_iff, errataDualConeQCQP_kappaQuad_eq,
    fin1_eval_ball _ rfl rfl rfl]
  constructor <;> intro h <;> linarith

private lemma errataDualConeQCQP_con_eval_1 (x : EuclideanSpace ℂ (Fin 1)) :
    (errataDualConeQCQP.con 1).eval x = (x.ofLp 0).re := by
  rw [fin1_eval_linear _ rfl rfl]
  simp [errataDualConeQCQP, Complex.mul_re]

private lemma errataDualConeQCQP_con_eval_2 (x : EuclideanSpace ℂ (Fin 1)) :
    (errataDualConeQCQP.con 2).eval x = -(x.ofLp 0).re := by
  rw [fin1_eval_linear _ rfl rfl]
  simp [errataDualConeQCQP, Complex.mul_re]
  ring

private lemma errataDualConeQCQP_con_eval_3 (x : EuclideanSpace ℂ (Fin 1)) :
    (errataDualConeQCQP.con 3).eval x = (x.ofLp 0).im := by
  rw [fin1_eval_linear _ rfl rfl]
  simp [errataDualConeQCQP, Complex.mul_re]
  ring

private lemma errataDualConeQCQP_con_eval_4 (x : EuclideanSpace ℂ (Fin 1)) :
    (errataDualConeQCQP.con 4).eval x = -(x.ofLp 0).im := by
  rw [fin1_eval_linear _ rfl rfl]
  simp [errataDualConeQCQP, Complex.mul_re]

private lemma errataDualConeQCQP_lagrangian_eq (φ : Fin 5 → ℝ) (x : EuclideanSpace ℂ (Fin 1)) :
    errataDualConeQCQP.lagrangian φ x =
      (x.ofLp 0).re ^ 2 + (x.ofLp 0).im ^ 2 +
        φ 0 * (1 - ((x.ofLp 0).re ^ 2 + (x.ofLp 0).im ^ 2)) +
        (φ 1 - φ 2) * (x.ofLp 0).re + (φ 3 - φ 4) * (x.ofLp 0).im := by
  rw [lagrangian_def, Fin.sum_univ_five, fin1_eval_normSq _ rfl rfl rfl,
    fin1_eval_ball _ rfl rfl rfl, errataDualConeQCQP_con_eval_1, errataDualConeQCQP_con_eval_2,
    errataDualConeQCQP_con_eval_3, errataDualConeQCQP_con_eval_4]
  ring

private lemma errataDualConeQCQP_compositeQuad_A (φ : Fin 5 → ℝ) :
    (errataDualConeQCQP.compositeQuad φ).A = φ 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  rw [A_compositeQuad, Fin.sum_univ_five]
  simp [errataDualConeQCQP]

/-- Zero belongs to `errataDualConeQCQP.literalDualCone`. -/
theorem zero_mem_literalDualCone_errataDualConeQCQP :
    (0 : Fin 5 → ℝ) ∈ errataDualConeQCQP.literalDualCone := by
  rw [mem_literalDualCone_iff]
  refine ⟨fun _ ↦ le_rfl, ?_⟩
  rw [Matrix.le_iff, compositeQuad_zero, ComplexQuad.A_zero, zero_sub, errataDualConeQCQP]
  simp only [neg_neg, Matrix.PosSemidef.one]

/-- Although `0 ∈ errataDualConeQCQP.literalDualCone`, `errataDualConeQCQP.lagrangian 0` is not
concave on `errataDualConeQCQP.kappaSet`. -/
theorem not_concaveOn_lagrangian_zero_errataDualConeQCQP :
    ¬ ConcaveOn ℝ errataDualConeQCQP.kappaSet (errataDualConeQCQP.lagrangian 0) := by
  intro hconc
  let x₁ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
  let x₂ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℂ))
  have hx₁ : x₁ ∈ errataDualConeQCQP.kappaSet := by
    rw [errataDualConeQCQP_mem_kappaSet_iff]; simp [x₁]
  have hx₂ : x₂ ∈ errataDualConeQCQP.kappaSet := by
    rw [errataDualConeQCQP_mem_kappaSet_iff]; simp [x₂]
  have hmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = 0 := by
    ext i; simp [x₁, x₂, Complex.real_smul]
  have hineq := hconc.2 hx₁ hx₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [hmid] at hineq
  have h0 : errataDualConeQCQP.lagrangian 0 0 = 0 := by
    rw [errataDualConeQCQP_lagrangian_eq]; simp
  have h1 : errataDualConeQCQP.lagrangian 0 x₁ = 1 := by
    rw [errataDualConeQCQP_lagrangian_eq]; simp [x₁]
  have h2 : errataDualConeQCQP.lagrangian 0 x₂ = 1 := by
    rw [errataDualConeQCQP_lagrangian_eq]; simp [x₂]
  simp only [smul_eq_mul, h0, h1, h2] at hineq
  linarith

/-- Under `literalDualCone`, the dual program value of `errataDualConeQCQP` equals `1`. -/
theorem literalDualVal_errataDualConeQCQP :
    (⨅ φ ∈ errataDualConeQCQP.literalDualCone,
      (errataDualConeQCQP.dualFun φ : EReal)) = 1 := by
  refine le_antisymm ?_ (le_iInf₂ fun φ hφ ↦ EReal.coe_le_coe_iff.mpr ?_)
  · have h0_le : errataDualConeQCQP.dualFun 0 ≤ 1 := by
      rw [dualFun_def]
      refine csSup_le (errataDualConeQCQP.kappaSet_nonempty.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [errataDualConeQCQP_mem_kappaSet_iff] at hx
      rw [errataDualConeQCQP_lagrangian_eq]
      simpa using hx
    exact iInf₂_le_of_le 0 zero_mem_literalDualCone_errataDualConeQCQP
      (EReal.coe_le_coe_iff.mpr h0_le)
  · by_cases h12 : φ 2 ≤ φ 1
    · let x₁ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
      have hx₁ : x₁ ∈ errataDualConeQCQP.kappaSet := by
        rw [errataDualConeQCQP_mem_kappaSet_iff]; simp [x₁]
      have hlag : 1 ≤ errataDualConeQCQP.lagrangian φ x₁ := by
        rw [errataDualConeQCQP_lagrangian_eq]
        simp only [x₁, Complex.one_re, Complex.one_im]
        linarith
      exact hlag.trans (errataDualConeQCQP.le_dualFun φ hx₁)
    · let x₂ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℂ))
      have hx₂ : x₂ ∈ errataDualConeQCQP.kappaSet := by
        rw [errataDualConeQCQP_mem_kappaSet_iff]; simp [x₂]
      have hlag : 1 ≤ errataDualConeQCQP.lagrangian φ x₂ := by
        rw [errataDualConeQCQP_lagrangian_eq]
        simp only [x₂, Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im]
        linarith
      exact hlag.trans (errataDualConeQCQP.le_dualFun φ hx₂)

private lemma biInf_ereal_eq_bot_of_unbounded {α : Type*} {s : Set α} {f : α → ℝ}
    (h : ∀ r : ℝ, ∃ x ∈ s, f x < r) : (⨅ x ∈ s, (f x : EReal)) = ⊥ := by
  rw [eq_bot_iff, le_bot_iff, iInf_eq_bot]
  intro b hb
  induction b using EReal.rec with
  | bot => exact absurd hb (lt_irrefl _)
  | coe r => obtain ⟨x, hx, hlt⟩ := h r; exact ⟨x, by simp [hx, EReal.coe_lt_coe_iff.mpr hlt]⟩
  | top => obtain ⟨x, hx, _⟩ := h 0; exact ⟨x, by simp [hx, EReal.coe_lt_top]⟩

private lemma errataDualConeQCQP_exists_con_neg_of_ne_zero {x : EuclideanSpace ℂ (Fin 1)}
    (hx : x ≠ 0) :
    ∃ j : Fin 5, j ≠ 0 ∧ (errataDualConeQCQP.con j).eval x < 0 := by
  have hx0 : x.ofLp 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
  by_cases hre : (x.ofLp 0).re = 0
  · have him : (x.ofLp 0).im ≠ 0 := fun him ↦ hx0 (Complex.ext hre him)
    rcases lt_or_gt_of_ne him with him_neg | him_pos
    · exact ⟨3, by decide, by rw [errataDualConeQCQP_con_eval_3]; exact him_neg⟩
    · exact ⟨4, by decide, by rw [errataDualConeQCQP_con_eval_4]; linarith⟩
  · rcases lt_or_gt_of_ne hre with hre_neg | hre_pos
    · exact ⟨1, by decide, by rw [errataDualConeQCQP_con_eval_1]; exact hre_neg⟩
    · exact ⟨2, by decide, by rw [errataDualConeQCQP_con_eval_2]; linarith⟩

/-- Under `literalDualCone`, the Sion program value of `errataDualConeQCQP` equals `0`, whereas
`literalDualVal_errataDualConeQCQP` equals `1`, breaking minimax equality under `literalDualCone`.
-/
theorem literalSionVal_errataDualConeQCQP :
    (⨆ x ∈ errataDualConeQCQP.kappaSet, ⨅ φ ∈ errataDualConeQCQP.literalDualCone,
      (errataDualConeQCQP.lagrangian φ x : EReal)) = 0 := by
  refine le_antisymm (iSup₂_le fun x _ ↦ ?_) ?_
  · by_cases hx : x = 0
    · subst hx
      refine iInf₂_le_of_le 0 zero_mem_literalDualCone_errataDualConeQCQP ?_
      rw [errataDualConeQCQP_lagrangian_eq]
      simp
    · obtain ⟨j, hj0, hjneg⟩ := errataDualConeQCQP_exists_con_neg_of_ne_zero hx
      have hbot : (⨅ φ ∈ errataDualConeQCQP.literalDualCone,
          (errataDualConeQCQP.lagrangian φ x : EReal)) = ⊥ := by
        refine biInf_ereal_eq_bot_of_unbounded fun r ↦ ?_
        let t : ℝ := max 0 ((r - errataDualConeQCQP.obj.eval x - 1) /
          (errataDualConeQCQP.con j).eval x)
        let φ : Fin 5 → ℝ := fun k ↦ if k = j then t else 0
        have ht_nonneg : 0 ≤ t := le_max_left _ _
        have hφ_mem : φ ∈ errataDualConeQCQP.literalDualCone := by
          rw [mem_literalDualCone_iff]
          refine ⟨fun k ↦ by by_cases hk : k = j <;> simp [φ, hk, ht_nonneg], ?_⟩
          rw [Matrix.le_iff, errataDualConeQCQP_compositeQuad_A]
          have hφ0 : φ 0 = 0 := by simp [φ, hj0.symm]
          rw [hφ0, zero_smul, zero_sub]
          change (-errataDualConeQCQP.obj.A).PosSemidef
          simp [errataDualConeQCQP, Matrix.PosSemidef.one]
        refine ⟨φ, hφ_mem, ?_⟩
        rw [lagrangian_def, Finset.sum_eq_single j (fun k _ hkj ↦ by simp [φ, hkj])
          (fun hjmem ↦ absurd (Finset.mem_univ j) hjmem)]
        have hφj : φ j = t := by simp [φ]
        rw [hφj]
        have hmul : t * (errataDualConeQCQP.con j).eval x ≤
            r - errataDualConeQCQP.obj.eval x - 1 :=
          (mul_le_mul_of_nonpos_right (le_max_right _ _) hjneg.le).trans_eq
            (div_mul_cancel₀ _ hjneg.ne)
        linarith
      rw [hbot]
      exact bot_le
  · have h0_mem : (0 : EuclideanSpace ℂ (Fin 1)) ∈ errataDualConeQCQP.kappaSet := by
      rw [errataDualConeQCQP_mem_kappaSet_iff]; simp
    refine le_iSup₂_of_le 0 h0_mem (le_iInf₂ fun φ hφ ↦ EReal.coe_le_coe_iff.mpr ?_)
    rw [errataDualConeQCQP_lagrangian_eq]
    simpa using hφ.1 0

/-- Under the corrected `dualCone` ($\bm{A}_o + \bm{A}_{\bm{\phi}} \succeq \bm{0}$),
`errataDualConeQCQP` satisfies `sionVal = 1` and `dualVal = 1` via `sionVal_eq_dualVal`. -/
theorem sionVal_eq_dualVal_errataDualConeQCQP :
    errataDualConeQCQP.sionVal = 1 ∧ errataDualConeQCQP.dualVal = 1 := by
  have hdual_mem : ∀ φ ∈ errataDualConeQCQP.dualCone, 1 ≤ φ 0 := by
    intro φ hφ
    rw [mem_dualCone_iff, errataDualConeQCQP_compositeQuad_A] at hφ
    have hre : 0 ≤ (star (fun _ : Fin 1 ↦ (1 : ℂ)) ⬝ᵥ
        (errataDualConeQCQP.obj.A + φ 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ
          (fun _ ↦ (1 : ℂ))).re :=
      hφ.2.re_dotProduct_nonneg (fun _ ↦ (1 : ℂ))
    have hA : errataDualConeQCQP.obj.A = -1 := rfl
    rw [hA, Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.neg_mulVec,
      Matrix.one_mulVec, dotProduct_neg, Complex.neg_re] at hre
    have hsm : (φ 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ (fun _ ↦ (1 : ℂ)) =
        (φ 0 : ℂ) • (fun _ ↦ (1 : ℂ)) := by
      ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]
    rw [hsm, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at hre
    simp only [dotProduct, Fin.sum_univ_one, Pi.star_apply, star_one, mul_one, Complex.one_re,
      mul_one] at hre
    linarith
  have hsion0 : errataDualConeQCQP.sionFun 0 = 1 := by
    rw [sionFun_def]
    refine le_antisymm ?_ (le_iInf₂ fun φ hφ ↦ EReal.coe_le_coe_iff.mpr ?_)
    · let φ₁ : Fin 5 → ℝ := ![1, 0, 0, 0, 0]
      have hφ₁ : φ₁ ∈ errataDualConeQCQP.dualCone := by
        rw [mem_dualCone_iff, errataDualConeQCQP_compositeQuad_A]
        refine ⟨fun j ↦ by fin_cases j <;> norm_num [φ₁], ?_⟩
        have hA : errataDualConeQCQP.obj.A = -1 := rfl
        have hφ0 : φ₁ 0 = 1 := rfl
        rw [hA, hφ0, one_smul, neg_add_cancel]
        exact Matrix.PosSemidef.zero
      refine iInf₂_le_of_le φ₁ hφ₁ ?_
      rw [errataDualConeQCQP_lagrangian_eq]
      simp [φ₁]
    · rw [errataDualConeQCQP_lagrangian_eq]
      simpa using hdual_mem φ hφ
  have hsion_val : errataDualConeQCQP.sionVal = 1 := by
    rw [sionVal_def]
    refine le_antisymm (iSup₂_le fun x _ ↦ ?_) ?_
    · by_cases hx : x = 0
      · subst hx; exact hsion0.le
      · obtain ⟨j, hj0, hjneg⟩ := errataDualConeQCQP_exists_con_neg_of_ne_zero hx
        have hbot : errataDualConeQCQP.sionFun x = ⊥ := by
          rw [sionFun_def]
          refine biInf_ereal_eq_bot_of_unbounded fun r ↦ ?_
          let t : ℝ := max 0 ((r - 2) / (errataDualConeQCQP.con j).eval x)
          let φ : Fin 5 → ℝ := fun k ↦ if k = 0 then 1 else if k = j then t else 0
          have ht_nonneg : 0 ≤ t := le_max_left _ _
          have hφ_mem : φ ∈ errataDualConeQCQP.dualCone := by
            rw [mem_dualCone_iff, errataDualConeQCQP_compositeQuad_A]
            refine ⟨fun k ↦ ?_, ?_⟩
            · by_cases hk0 : k = 0
              · simp [φ, hk0]
              · by_cases hkj : k = j
                · subst hkj; simp [φ, hk0, ht_nonneg]
                · simp [φ, hk0, hkj]
            · have hA : errataDualConeQCQP.obj.A = -1 := rfl
              have hφ0 : φ 0 = 1 := by simp [φ]
              rw [hA, hφ0, one_smul, neg_add_cancel]
              exact Matrix.PosSemidef.zero
          refine ⟨φ, hφ_mem, ?_⟩
          have hlag_eval : errataDualConeQCQP.lagrangian φ x =
              1 + t * (errataDualConeQCQP.con j).eval x := by
            rw [errataDualConeQCQP_lagrangian_eq]
            rcases (by fin_cases j <;> simp :
                j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
            · exact absurd rfl hj0
            · rw [errataDualConeQCQP_con_eval_1]; simp only [φ]; norm_num
            · rw [errataDualConeQCQP_con_eval_2]; simp only [φ]; norm_num
            · rw [errataDualConeQCQP_con_eval_3]; simp only [φ]; norm_num
            · rw [errataDualConeQCQP_con_eval_4]; simp only [φ]; norm_num
          have hmul : t * (errataDualConeQCQP.con j).eval x ≤ r - 2 :=
            (mul_le_mul_of_nonpos_right (le_max_right _ _) hjneg.le).trans_eq
              (div_mul_cancel₀ _ hjneg.ne)
          rw [hlag_eval]
          linarith
        rw [hbot]; exact bot_le
    · have h0_mem : (0 : EuclideanSpace ℂ (Fin 1)) ∈ errataDualConeQCQP.kappaSet := by
        rw [errataDualConeQCQP_mem_kappaSet_iff]; simp
      exact le_iSup₂_of_le 0 h0_mem hsion0.ge
  exact ⟨hsion_val, errataDualConeQCQP.sionVal_eq_dualVal.symm.trans hsion_val⟩

/-! ### 2. Lemma 2 discrepancies (`verlan.tex` lines 384–385, 394, 405–406) -/

/-- Concrete `CompactQCQP (Fin 1) (Fin 1)` witness with linear objective `2 * Re(x 0)` and
unit-disk constraint `1 - |x 0|^2 ≥ 0`. -/
def errataLemma2QCQP : CompactQCQP (Fin 1) (Fin 1) where
  obj := ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℂ)), 0, Matrix.isHermitian_zero, 0⟩
  con := fun _ ↦ ⟨0, 1, Matrix.isHermitian_one, 1⟩
  κ := fun _ ↦ 1
  κ_nonneg _ := zero_le_one
  feasible_nonempty := ⟨0, Set.mem_iInter.mpr fun _ ↦ by
    simp [ComplexQuad.mem_feasibleSet_iff, ComplexQuad.eval_def]⟩
  compact_kappa := ComplexQuad.isCompact_feasibleSet_of_posDef (by
    rw [ComplexQuad.A_sum]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_smul]
    exact Matrix.PosDef.one)

private lemma errataLemma2QCQP_kappaQuad_eq :
    errataLemma2QCQP.kappaQuad = errataLemma2QCQP.con 0 := by
  rw [kappaQuad_def, compositeQuad_def]
  simp [errataLemma2QCQP]

private lemma errataLemma2QCQP_mem_kappaSet_iff (x : EuclideanSpace ℂ (Fin 1)) :
    x ∈ errataLemma2QCQP.kappaSet ↔ (x.ofLp 0).re ^ 2 + (x.ofLp 0).im ^ 2 ≤ 1 := by
  rw [mem_kappaSet_iff, errataLemma2QCQP_kappaQuad_eq, fin1_eval_ball _ rfl rfl rfl]
  constructor <;> intro h <;> linarith

private lemma errataLemma2QCQP_obj_eval (x : EuclideanSpace ℂ (Fin 1)) :
    errataLemma2QCQP.obj.eval x = 2 * (x.ofLp 0).re := by
  rw [fin1_eval_linear _ rfl rfl]
  simp [errataLemma2QCQP]

private lemma errataLemma2QCQP_lagrangian_eq (φ : Fin 1 → ℝ) (x : EuclideanSpace ℂ (Fin 1)) :
    errataLemma2QCQP.lagrangian φ x =
      2 * (x.ofLp 0).re + φ 0 * (1 - ((x.ofLp 0).re ^ 2 + (x.ofLp 0).im ^ 2)) := by
  rw [lagrangian_def, Fin.sum_univ_one, errataLemma2QCQP_obj_eval,
    fin1_eval_ball _ rfl rfl rfl]

private lemma errataLemma2QCQP_two_le_dualFun (φ : Fin 1 → ℝ) :
    2 ≤ errataLemma2QCQP.dualFun φ := by
  let x₁ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
  have hx₁ : x₁ ∈ errataLemma2QCQP.kappaSet := by
    rw [errataLemma2QCQP_mem_kappaSet_iff]; simp [x₁]
  have hlag : errataLemma2QCQP.lagrangian φ x₁ = 2 := by
    rw [errataLemma2QCQP_lagrangian_eq]; simp [x₁]
  exact hlag ▸ errataLemma2QCQP.le_dualFun φ hx₁

private lemma errataLemma2QCQP_dualFun_half :
    errataLemma2QCQP.dualFun (fun _ ↦ (1 / 2 : ℝ)) = 2 := by
  refine le_antisymm ?_ (errataLemma2QCQP_two_le_dualFun _)
  rw [dualFun_def]
  refine csSup_le (errataLemma2QCQP.kappaSet_nonempty.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [errataLemma2QCQP_mem_kappaSet_iff] at hx
  rw [errataLemma2QCQP_lagrangian_eq]
  have hre : (x.ofLp 0).re ≤ 1 := by nlinarith [sq_nonneg (x.ofLp 0).im]
  nlinarith [sq_nonneg (x.ofLp 0).im]

/-- On `errataLemma2QCQP`, `φStar = fun _ ↦ 1 / 2` minimizes `dualFun` on `dualCone` and
`xTilde = 1` maximizes `sionFun` on `kappaSet`, yet `pinvDualPrimal φStar = 2 ∉ kappaSet`, so
`(xTilde - pinvDualPrimal φStar).ofLp` lies in neither `ker (A_o + A_{φStar})` nor `ker A_{φStar}`
when `pinvDualPrimal φStar ∈ kappaSet` fails. -/
theorem errataLemma2QCQP_pinv_not_mem_ker :
    let φStar : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let xTilde : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
    φStar ∈ errataLemma2QCQP.dualCone ∧
      IsMinOn errataLemma2QCQP.dualFun errataLemma2QCQP.dualCone φStar ∧
      xTilde ∈ errataLemma2QCQP.kappaSet ∧
      IsMaxOn errataLemma2QCQP.sionFun errataLemma2QCQP.kappaSet xTilde ∧
      errataLemma2QCQP.pinvDualPrimal φStar = WithLp.toLp 2 (fun _ ↦ (2 : ℂ)) ∧
      errataLemma2QCQP.pinvDualPrimal φStar ∉ errataLemma2QCQP.kappaSet ∧
      (xTilde - errataLemma2QCQP.pinvDualPrimal φStar).ofLp ∉
        LinearMap.ker (errataLemma2QCQP.obj.A +
          (errataLemma2QCQP.compositeQuad φStar).A).mulVecLin ∧
      (xTilde - errataLemma2QCQP.pinvDualPrimal φStar).ofLp ∉
        LinearMap.ker (errataLemma2QCQP.compositeQuad φStar).A.mulVecLin := by
  intro φStar xTilde
  have hAφR : (errataLemma2QCQP.compositeQuad φStar).A =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [A_compositeQuad, Fin.sum_univ_one]
    simp [errataLemma2QCQP, φStar]
  have hAφ : (errataLemma2QCQP.compositeQuad φStar).A =
      (1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hAφR]; ext i j; simp [Complex.real_smul]
  have hAψR : errataLemma2QCQP.obj.A + (errataLemma2QCQP.compositeQuad φStar).A =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have h0 : errataLemma2QCQP.obj.A = 0 := rfl
    rw [h0, zero_add, hAφR]
  have hAψ : errataLemma2QCQP.obj.A + (errataLemma2QCQP.compositeQuad φStar).A =
      (1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have h0 : errataLemma2QCQP.obj.A = 0 := rfl
    rw [h0, zero_add, hAφ]
  have hunit : IsUnit ((1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    refine ⟨⟨(1 / 2 : ℂ) • 1, (2 : ℂ) • 1, ?_, ?_⟩, rfl⟩ <;>
      (ext i j; fin_cases i; fin_cases j; norm_num)
  have hinv : ((1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ =
      (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; norm_num
  have hφ_mem : φStar ∈ errataLemma2QCQP.dualCone := by
    rw [mem_dualCone_iff, hAψR]
    exact ⟨fun _ ↦ by norm_num [φStar],
      Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)⟩
  have hφ_min : IsMinOn errataLemma2QCQP.dualFun errataLemma2QCQP.dualCone φStar :=
    fun φ _ ↦ errataLemma2QCQP_dualFun_half ▸ errataLemma2QCQP_two_le_dualFun φ
  have hxTilde_mem : xTilde ∈ errataLemma2QCQP.kappaSet := by
    rw [errataLemma2QCQP_mem_kappaSet_iff]; simp [xTilde]
  have hxTilde_max : IsMaxOn errataLemma2QCQP.sionFun errataLemma2QCQP.kappaSet xTilde := by
    intro x hx
    change errataLemma2QCQP.sionFun x ≤ errataLemma2QCQP.sionFun xTilde
    rw [errataLemma2QCQP_mem_kappaSet_iff] at hx
    have hre : (x.ofLp 0).re ≤ 1 := by nlinarith [sq_nonneg (x.ofLp 0).im]
    calc errataLemma2QCQP.sionFun x
        ≤ (errataLemma2QCQP.lagrangian (0 : Fin 1 → ℝ) x : EReal) := by
          rw [sionFun_def]
          exact iInf₂_le (0 : Fin 1 → ℝ)
            ⟨fun _ ↦ le_rfl, by simp [errataLemma2QCQP, Matrix.PosSemidef.zero]⟩
      _ ≤ errataLemma2QCQP.sionFun xTilde := by
          rw [sionFun_def]
          refine le_iInf₂ fun φ hφ ↦ EReal.coe_le_coe_iff.mpr ?_
          rw [errataLemma2QCQP_lagrangian_eq, errataLemma2QCQP_lagrangian_eq]
          simp only [xTilde, Complex.one_re, Complex.one_im]
          have h0 : (0 : Fin 1 → ℝ) 0 = 0 := rfl
          rw [h0]
          linarith
  have hpinv : errataLemma2QCQP.pinvDualPrimal φStar = WithLp.toLp 2 (fun _ ↦ (2 : ℂ)) := by
    rw [pinvDualPrimal_def, hAψ, Matrix.IsUnit.pinv_eq_inv hunit, hinv]
    have hs : (errataLemma2QCQP.obj.s + (errataLemma2QCQP.compositeQuad φStar).s).ofLp =
        fun _ ↦ (1 : ℂ) := by
      rw [s_compositeQuad, Fin.sum_univ_one]
      ext i; simp [errataLemma2QCQP]
    rw [hs]
    ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct]
  have hpinv_not : errataLemma2QCQP.pinvDualPrimal φStar ∉ errataLemma2QCQP.kappaSet := by
    rw [hpinv, errataLemma2QCQP_mem_kappaSet_iff]
    norm_num
  have hnot_ker_psi : (xTilde - errataLemma2QCQP.pinvDualPrimal φStar).ofLp ∉
      LinearMap.ker (errataLemma2QCQP.obj.A +
        (errataLemma2QCQP.compositeQuad φStar).A).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hAψ, hpinv]
    intro h0
    have hval := congrFun h0 0
    simp [xTilde, Matrix.mulVec, dotProduct] at hval
    norm_num at hval
  have hnot_ker_phi : (xTilde - errataLemma2QCQP.pinvDualPrimal φStar).ofLp ∉
      LinearMap.ker (errataLemma2QCQP.compositeQuad φStar).A.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hAφ, hpinv]
    intro h0
    have hval := congrFun h0 0
    simp [xTilde, Matrix.mulVec, dotProduct] at hval
    norm_num at hval
  exact ⟨hφ_mem, hφ_min, hxTilde_mem, hxTilde_max, hpinv, hpinv_not, hnot_ker_psi, hnot_ker_phi⟩

/-- Concrete `CompactQCQP (Fin 1) (Fin 1)` witness with `obj.eval x = |x 0|^2` and
`con 0 = 1 - |x 0|^2`, separating $\ker \bm{A}_{\bm{\psi}_\star}$ from
$\ker \bm{A}_{\bm{\phi}_\star}$ at the dual minimizer $\phi_\star = 1$. -/
def errataLemma2KerQCQP : CompactQCQP (Fin 1) (Fin 1) where
  obj := ⟨0, -1, Matrix.isHermitian_one.neg, 0⟩
  con := fun _ ↦ ⟨0, 1, Matrix.isHermitian_one, 1⟩
  κ := fun _ ↦ 1
  κ_nonneg _ := zero_le_one
  feasible_nonempty := ⟨0, Set.mem_iInter.mpr fun _ ↦ by
    simp [ComplexQuad.mem_feasibleSet_iff, ComplexQuad.eval_def]⟩
  compact_kappa := ComplexQuad.isCompact_feasibleSet_of_posDef (by
    rw [ComplexQuad.A_sum]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_smul]
    exact Matrix.PosDef.one)

private lemma errataLemma2KerQCQP_kappaQuad_eq :
    errataLemma2KerQCQP.kappaQuad = errataLemma2KerQCQP.con 0 := by
  rw [kappaQuad_def, compositeQuad_def]
  simp [errataLemma2KerQCQP]

private lemma errataLemma2KerQCQP_mem_kappaSet_iff (x : EuclideanSpace ℂ (Fin 1)) :
    x ∈ errataLemma2KerQCQP.kappaSet ↔ (x.ofLp 0).re ^ 2 + (x.ofLp 0).im ^ 2 ≤ 1 := by
  rw [mem_kappaSet_iff, errataLemma2KerQCQP_kappaQuad_eq, fin1_eval_ball _ rfl rfl rfl]
  constructor <;> intro h <;> linarith

private lemma errataLemma2KerQCQP_lagrangian_eq (φ : Fin 1 → ℝ) (x : EuclideanSpace ℂ (Fin 1)) :
    errataLemma2KerQCQP.lagrangian φ x =
      (x.ofLp 0).re ^ 2 + (x.ofLp 0).im ^ 2 +
        φ 0 * (1 - ((x.ofLp 0).re ^ 2 + (x.ofLp 0).im ^ 2)) := by
  rw [lagrangian_def, Fin.sum_univ_one, fin1_eval_normSq _ rfl rfl rfl,
    fin1_eval_ball _ rfl rfl rfl]

/-- On `errataLemma2KerQCQP` at `φStar = 1` and `xTilde = 1`, all kernel-alignment hypotheses
hold and `(xTilde - pinvDualPrimal φStar).ofLp ∈ ker A_{ψStar}`
(`sub_mem_ker_of_isMaxOn_lagrangian`), while `(xTilde - pinvDualPrimal φStar).ofLp ∉ ker A_{φStar}`,
showing that kernel containment requires `A_o + A_{φStar}` rather than `A_{φStar}` alone. -/
theorem errataLemma2KerQCQP_mem_ker_psi_not_ker_phi :
    let φStar : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
    let xTilde : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
    φStar ∈ errataLemma2KerQCQP.dualCone ∧
      IsMinOn errataLemma2KerQCQP.dualFun errataLemma2KerQCQP.dualCone φStar ∧
      xTilde ∈ errataLemma2KerQCQP.kappaSet ∧
      IsMaxOn errataLemma2KerQCQP.sionFun errataLemma2KerQCQP.kappaSet xTilde ∧
      errataLemma2KerQCQP.pinvDualPrimal φStar = 0 ∧
      errataLemma2KerQCQP.pinvDualPrimal φStar ∈ errataLemma2KerQCQP.kappaSet ∧
      IsMaxOn (errataLemma2KerQCQP.lagrangian φStar) errataLemma2KerQCQP.kappaSet
        (errataLemma2KerQCQP.pinvDualPrimal φStar) ∧
      (xTilde - errataLemma2KerQCQP.pinvDualPrimal φStar).ofLp ∈
        LinearMap.ker (errataLemma2KerQCQP.obj.A +
          (errataLemma2KerQCQP.compositeQuad φStar).A).mulVecLin ∧
      (xTilde - errataLemma2KerQCQP.pinvDualPrimal φStar).ofLp ∉
        LinearMap.ker (errataLemma2KerQCQP.compositeQuad φStar).A.mulVecLin := by
  intro φStar xTilde
  have hAφ : (errataLemma2KerQCQP.compositeQuad φStar).A = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [A_compositeQuad, Fin.sum_univ_one]
    simp [errataLemma2KerQCQP, φStar]
  have hAψ : errataLemma2KerQCQP.obj.A + (errataLemma2KerQCQP.compositeQuad φStar).A = 0 := by
    have h0 : errataLemma2KerQCQP.obj.A = -1 := rfl
    rw [h0, hAφ, neg_add_cancel]
  have hφ_mem : φStar ∈ errataLemma2KerQCQP.dualCone := by
    rw [mem_dualCone_iff, hAψ]
    exact ⟨fun _ ↦ by norm_num [φStar], Matrix.PosSemidef.zero⟩
  have hlag1 : ∀ x, errataLemma2KerQCQP.lagrangian φStar x = 1 := fun x ↦ by
    rw [errataLemma2KerQCQP_lagrangian_eq]; simp [φStar]
  have hdual1 : errataLemma2KerQCQP.dualFun φStar = 1 := by
    rw [dualFun_def]
    refine le_antisymm (csSup_le (errataLemma2KerQCQP.kappaSet_nonempty.image _) ?_) ?_
    · rintro _ ⟨x, _, rfl⟩; dsimp only; rw [hlag1]
    · have h0_mem : (0 : EuclideanSpace ℂ (Fin 1)) ∈ errataLemma2KerQCQP.kappaSet := by
        rw [errataLemma2KerQCQP_mem_kappaSet_iff]; simp
      exact (hlag1 0).symm ▸ le_csSup
        ((errataLemma2KerQCQP.isCompact_kappaSet.image
          (errataLemma2KerQCQP.continuous_lagrangian.comp
            (continuous_const.prodMk continuous_id))).bddAbove) ⟨0, h0_mem, rfl⟩
  have hφ_min : IsMinOn errataLemma2KerQCQP.dualFun errataLemma2KerQCQP.dualCone φStar := by
    intro φ hφ
    rw [hdual1]
    have hx_mem : xTilde ∈ errataLemma2KerQCQP.kappaSet := by
      rw [errataLemma2KerQCQP_mem_kappaSet_iff]; simp [xTilde]
    have hlagx : errataLemma2KerQCQP.lagrangian φ xTilde = 1 := by
      rw [errataLemma2KerQCQP_lagrangian_eq]; simp [xTilde]
    exact hlagx ▸ errataLemma2KerQCQP.le_dualFun φ hx_mem
  have hxTilde_mem : xTilde ∈ errataLemma2KerQCQP.kappaSet := by
    rw [errataLemma2KerQCQP_mem_kappaSet_iff]; simp [xTilde]
  have hxTilde_max : IsMaxOn errataLemma2KerQCQP.sionFun errataLemma2KerQCQP.kappaSet xTilde := by
    intro x _
    change errataLemma2KerQCQP.sionFun x ≤ errataLemma2KerQCQP.sionFun xTilde
    calc errataLemma2KerQCQP.sionFun x
        ≤ (errataLemma2KerQCQP.lagrangian φStar x : EReal) := by
          rw [sionFun_def]; exact iInf₂_le φStar hφ_mem
      _ ≤ errataLemma2KerQCQP.sionFun xTilde := by
          rw [hlag1 x, sionFun_def]
          refine le_iInf₂ fun φ _ ↦ EReal.coe_le_coe_iff.mpr ?_
          rw [errataLemma2KerQCQP_lagrangian_eq]; simp [xTilde]
  have hpinv : errataLemma2KerQCQP.pinvDualPrimal φStar = 0 := by
    rw [pinvDualPrimal_def, hAψ, Matrix.pinv_zero, Matrix.zero_mulVec]
    rfl
  have hpinv_mem : errataLemma2KerQCQP.pinvDualPrimal φStar ∈ errataLemma2KerQCQP.kappaSet := by
    rw [hpinv, errataLemma2KerQCQP_mem_kappaSet_iff]; simp
  have hpinv_max : IsMaxOn (errataLemma2KerQCQP.lagrangian φStar)
      errataLemma2KerQCQP.kappaSet (errataLemma2KerQCQP.pinvDualPrimal φStar) := by
    intro x _
    change errataLemma2KerQCQP.lagrangian φStar x ≤
      errataLemma2KerQCQP.lagrangian φStar (errataLemma2KerQCQP.pinvDualPrimal φStar)
    rw [hlag1, hlag1]
  have hmem_ker_psi := errataLemma2KerQCQP.sub_mem_ker_of_isMaxOn_lagrangian hφ_mem hφ_min
    hxTilde_mem hxTilde_max hpinv_mem hpinv_max
  have hnot_ker_phi : (xTilde - errataLemma2KerQCQP.pinvDualPrimal φStar).ofLp ∉
      LinearMap.ker (errataLemma2KerQCQP.compositeQuad φStar).A.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hAφ, Matrix.one_mulVec, hpinv, sub_zero]
    intro h0
    have hval := congrFun h0 0
    simp [xTilde] at hval
  exact ⟨hφ_mem, hφ_min, hxTilde_mem, hxTilde_max, hpinv, hpinv_mem, hpinv_max,
    hmem_ker_psi, hnot_ker_phi⟩

/-! ### 3. Constrained dual strict decrease (`verlan.tex` lines 280–284) -/

/-- On `errataLemma2QCQP` at `φ = fun _ ↦ 1 / 2`, the unconstrained maximizer `2` lies outside
`kappaSet`, yet no `δ > 0` strictly decreases the constrained dual `dualFun (φ + δ • κ)`. -/
theorem errataLemma2QCQP_not_dualFun_lt_add_kappa :
    let φ : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let xUnconstrained : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 : ℂ))
    φ ∈ errataLemma2QCQP.strictDualCone ∧
      WithLp.toLp 2 ((errataLemma2QCQP.obj.A + (errataLemma2QCQP.compositeQuad φ).A)⁻¹ *ᵥ
        (errataLemma2QCQP.obj.s + (errataLemma2QCQP.compositeQuad φ).s).ofLp) =
        xUnconstrained ∧
      xUnconstrained ∉ errataLemma2QCQP.kappaSet ∧
      ∀ δ : ℝ, 0 < δ → ¬ (errataLemma2QCQP.dualFun (φ + δ • errataLemma2QCQP.κ) <
        errataLemma2QCQP.dualFun φ) := by
  intro φ xUnconstrained
  have hAψR : errataLemma2QCQP.obj.A + (errataLemma2QCQP.compositeQuad φ).A =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have h0 : errataLemma2QCQP.obj.A = 0 := rfl
    rw [h0, zero_add, A_compositeQuad, Fin.sum_univ_one]
    simp [errataLemma2QCQP, φ]
  have hAψ : errataLemma2QCQP.obj.A + (errataLemma2QCQP.compositeQuad φ).A =
      (1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hAψR]; ext i j; simp [Complex.real_smul]
  have hstrict : φ ∈ errataLemma2QCQP.strictDualCone := by
    rw [mem_strictDualCone_iff, hAψR]
    exact ⟨fun _ ↦ by norm_num [φ],
      Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)⟩
  have hinv : ((1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ =
      (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; norm_num
  have hxU : WithLp.toLp 2 ((errataLemma2QCQP.obj.A + (errataLemma2QCQP.compositeQuad φ).A)⁻¹ *ᵥ
      (errataLemma2QCQP.obj.s + (errataLemma2QCQP.compositeQuad φ).s).ofLp) =
      xUnconstrained := by
    rw [hAψ, hinv]
    have hs : (errataLemma2QCQP.obj.s + (errataLemma2QCQP.compositeQuad φ).s).ofLp =
        fun _ ↦ (1 : ℂ) := by
      rw [s_compositeQuad, Fin.sum_univ_one]; ext i; simp [errataLemma2QCQP]
    rw [hs]
    ext i; fin_cases i; simp [xUnconstrained, Matrix.mulVec, dotProduct]
  have hnot_mem : xUnconstrained ∉ errataLemma2QCQP.kappaSet := by
    rw [errataLemma2QCQP_mem_kappaSet_iff]; norm_num [xUnconstrained]
  have hnot_lt : ∀ δ : ℝ, 0 < δ →
      ¬ (errataLemma2QCQP.dualFun (φ + δ • errataLemma2QCQP.κ) <
        errataLemma2QCQP.dualFun φ) := by
    intro δ _
    rw [errataLemma2QCQP_dualFun_half]
    exact not_lt.mpr (errataLemma2QCQP_two_le_dualFun _)
  exact ⟨hstrict, hxU, hnot_mem, hnot_lt⟩

/-- By contrast with `errataLemma2QCQP_not_dualFun_lt_add_kappa`,
`exists_unconstrainedDual_lt_of_not_mem_kappaSet` provides a step `δ > 0` strictly decreasing the
unconstrained dual at `φ = fun _ ↦ 1 / 2`. -/
theorem errataLemma2QCQP_unconstrainedDual_lt :
    let φ : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    ∃ δ : ℝ, 0 < δ ∧ φ + δ • errataLemma2QCQP.κ ∈ errataLemma2QCQP.strictDualCone ∧
      (⨆ x : EuclideanSpace ℂ (Fin 1),
        (errataLemma2QCQP.lagrangian (φ + δ • errataLemma2QCQP.κ) x : EReal)) <
      ⨆ x : EuclideanSpace ℂ (Fin 1), (errataLemma2QCQP.lagrangian φ x : EReal) := by
  intro φ
  obtain ⟨hstrict, hxU, hnot_mem, _⟩ := errataLemma2QCQP_not_dualFun_lt_add_kappa
  exact errataLemma2QCQP.exists_unconstrainedDual_lt_of_not_mem_kappaSet hstrict
    (by rw [hxU]; exact hnot_mem)

/-! ### 4. Observation (Oa) counterexample (`verlan.tex` lines 485–488) -/

/-- For every linear objective perturbation `r : EuclideanSpace ℂ (Fin 1)`, replacing `obj.s` in
`errataDualConeQCQP` by `r` preserves `primalVal = 0` and `(1 : EReal) ≤ dualVal`, so no choice
of `r` makes the perturbed program strongly dual when `obj.A` is indefinite and
`feasibleSet ∩ frontier kappaSet = ∅`. -/
theorem errataDualConeQCQP_not_isStronglyDual_forall_s :
    (0 : EuclideanSpace ℂ (Fin 1)) ∈ interior errataDualConeQCQP.kappaSet ∧
    errataDualConeQCQP.feasibleSet ∩ frontier errataDualConeQCQP.kappaSet = ∅ ∧
    ∀ r : EuclideanSpace ℂ (Fin 1),
      let P : CompactQCQP (Fin 5) (Fin 1) :=
        { errataDualConeQCQP with
          obj := ⟨r, errataDualConeQCQP.obj.A, errataDualConeQCQP.obj.isHermitian,
            errataDualConeQCQP.obj.c⟩ }
      P.primalVal = 0 ∧ (1 : EReal) ≤ P.dualVal ∧ ¬ P.IsStronglyDual := by
  have hint : (0 : EuclideanSpace ℂ (Fin 1)) ∈ interior errataDualConeQCQP.kappaSet :=
    errataDualConeQCQP.zero_mem_interior_kappaSet_of_c_pos (by
      rw [errataDualConeQCQP_kappaQuad_eq]; simp [errataDualConeQCQP])
  have hfeas_eq : errataDualConeQCQP.feasibleSet = {0} := by
    ext x
    rw [mem_feasibleSet_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · by_contra hx0
      obtain ⟨j, _, hjneg⟩ := errataDualConeQCQP_exists_con_neg_of_ne_zero hx0
      exact (hx j).not_gt hjneg
    · subst hx
      intro j
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
        rfl | rfl | rfl | rfl | rfl
      · rw [fin1_eval_ball _ rfl rfl rfl]; norm_num
      · rw [errataDualConeQCQP_con_eval_1]; simp
      · rw [errataDualConeQCQP_con_eval_2]; simp
      · rw [errataDualConeQCQP_con_eval_3]; simp
      · rw [errataDualConeQCQP_con_eval_4]; simp
  have hdisj : errataDualConeQCQP.feasibleSet ∩ frontier errataDualConeQCQP.kappaSet = ∅ := by
    rw [hfeas_eq, Set.singleton_inter_eq_empty]
    intro hfront
    exact hfront.2 hint
  refine ⟨hint, hdisj, fun r ↦ ?_⟩
  intro P
  have hP_feas : P.feasibleSet = {0} := by
    rw [← hfeas_eq]; ext x; simp [P, mem_feasibleSet_iff]
  have hP_eval0 : P.obj.eval 0 = 0 := by
    simp [P, ComplexQuad.eval_def, errataDualConeQCQP]
  have hP_primal : P.primalVal = 0 := by
    rw [primalVal_def, hP_feas]
    simp [hP_eval0]
  have hP_dual : (1 : EReal) ≤ P.dualVal := by
    rw [dualVal_def]
    refine le_iInf₂ fun φ hφ ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [mem_dualCone_iff] at hφ
    have hA_comp : (P.compositeQuad φ).A = φ 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      have hcon : P.con = errataDualConeQCQP.con := rfl
      rw [A_compositeQuad, hcon, ← errataDualConeQCQP.A_compositeQuad,
        errataDualConeQCQP_compositeQuad_A]
    have hre : 0 ≤ (star (fun _ : Fin 1 ↦ (1 : ℂ)) ⬝ᵥ
        (P.obj.A + (P.compositeQuad φ).A) *ᵥ (fun _ ↦ (1 : ℂ))).re :=
      hφ.2.re_dotProduct_nonneg (fun _ ↦ (1 : ℂ))
    have hPA : P.obj.A = -1 := rfl
    rw [hPA, hA_comp, Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.neg_mulVec,
      Matrix.one_mulVec, dotProduct_neg, Complex.neg_re] at hre
    have hsm : (φ 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ (fun _ ↦ (1 : ℂ)) =
        (φ 0 : ℂ) • (fun _ ↦ (1 : ℂ)) := by
      ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]
    rw [hsm, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at hre
    simp only [dotProduct, Fin.sum_univ_one, Pi.star_apply, star_one, mul_one, Complex.one_re,
      mul_one] at hre
    have hφ0 : 1 ≤ φ 0 := by linarith
    have h0_mem : (0 : EuclideanSpace ℂ (Fin 1)) ∈ P.kappaSet := by
      rw [mem_kappaSet_iff, kappaQuad_def, compositeQuad_def]
      have hκ : P.κ = errataDualConeQCQP.κ := rfl
      have hcon : P.con = errataDualConeQCQP.con := rfl
      rw [hκ, hcon, ← errataDualConeQCQP.compositeQuad_def, ← errataDualConeQCQP.kappaQuad_def,
        ← errataDualConeQCQP.mem_kappaSet_iff, errataDualConeQCQP_mem_kappaSet_iff]
      simp
    have hlag0 : P.lagrangian φ 0 = φ 0 := by
      rw [lagrangian_def, hP_eval0, zero_add, Fin.sum_univ_five]
      have hc0 : (P.con 0).eval 0 = 1 := by
        change (errataDualConeQCQP.con 0).eval 0 = 1
        rw [fin1_eval_ball _ rfl rfl rfl]; simp
      have hc1 : (P.con 1).eval 0 = 0 := by
        change (errataDualConeQCQP.con 1).eval 0 = 0
        rw [errataDualConeQCQP_con_eval_1]; simp
      have hc2 : (P.con 2).eval 0 = 0 := by
        change (errataDualConeQCQP.con 2).eval 0 = 0
        rw [errataDualConeQCQP_con_eval_2]; simp
      have hc3 : (P.con 3).eval 0 = 0 := by
        change (errataDualConeQCQP.con 3).eval 0 = 0
        rw [errataDualConeQCQP_con_eval_3]; simp
      have hc4 : (P.con 4).eval 0 = 0 := by
        change (errataDualConeQCQP.con 4).eval 0 = 0
        rw [errataDualConeQCQP_con_eval_4]; simp
      simp [hc0, hc1, hc2, hc3, hc4]
    exact hφ0.trans (hlag0 ▸ P.le_dualFun φ h0_mem)
  have hnot : ¬ P.IsStronglyDual := by
    rw [isStronglyDual_iff, hP_primal]
    intro heq
    rw [heq] at hP_dual
    exact (EReal.coe_lt_coe_iff.mpr zero_lt_one).not_ge hP_dual
  exact ⟨hP_primal, hP_dual, hnot⟩

/-! ### 5. Schur complement positive semidefiniteness (`verlan.tex` line 643) -/

/-- Counterexample showing positive definiteness of the Schur complement is strictly stronger
than positive semidefiniteness of the block matrix: for `A = 1`, `B = 0`, `D = 0`,
`fromBlocks A B Bᴴ D` is positive semidefinite (via `Matrix.posSemidef_fromBlocks_iff_schur₁₁`),
whereas `D - Bᴴ * A⁻¹ * B` is not positive definite. -/
theorem schur_fromBlocks_posSemidef_not_posDef :
    let A : Matrix (Fin 1) (Fin 1) ℂ := 1
    let B : Matrix (Fin 1) (Fin 1) ℂ := 0
    let D : Matrix (Fin 1) (Fin 1) ℂ := 0
    (Matrix.fromBlocks A B Bᴴ D).PosSemidef ∧ ¬ (D - Bᴴ * A⁻¹ * B).PosDef := by
  intro A B D
  have hschur : (D - Bᴴ * A⁻¹ * B).PosSemidef := by
    simp [B, D, Matrix.PosSemidef.zero]
  refine ⟨(Matrix.posSemidef_fromBlocks_iff_schur₁₁ Matrix.PosDef.one).mpr hschur, fun hpd ↦ ?_⟩
  have hpos := hpd.re_dotProduct_pos (x := fun _ ↦ (1 : ℂ)) fun h ↦ one_ne_zero (congrFun h 0)
  simp [B, D] at hpos

/-! ### 6. Lemma 3 Remark (`verlan.tex` lines 439–440) -/

/-- Sharpness counterexample showing `0 ∈ P.feasibleSet` cannot be omitted from the uniform
positive-margin criterion: there exists a `Fin 2 × Fin 1` QCQP with `0 ∈ interior kappaSet`,
`0 < kappaQuad.c`, and `0 < (compositeQuad φ).c ∨ (compositeQuad φ).s ≠ 0` on all unit recession
directions, yet `0 ∉ feasibleSet` and no uniform `δ > 0` bounds
`sSup ((compositeQuad φ).eval '' kappaSet)` from below. -/
theorem errata_lemma3_remark_counterexample :
    ∃ P : CompactQCQP (Fin 2) (Fin 1),
      (0 : EuclideanSpace ℂ (Fin 1)) ∈ interior P.kappaSet ∧
      0 < P.kappaQuad.c ∧
      (0 : EuclideanSpace ℂ (Fin 1)) ∉ P.feasibleSet ∧
      (∀ φ ∈ P.recessionCone, ‖WithLp.toLp 2 φ‖ = 1 →
        0 < (P.compositeQuad φ).c ∨ (P.compositeQuad φ).s ≠ 0) ∧
      ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ φ ∈ P.recessionCone, ‖WithLp.toLp 2 φ‖ = 1 →
        δ < sSup ((P.compositeQuad φ).eval '' P.kappaSet) := by
  obtain ⟨P, hint, hc, hrec, hno⟩ := not_exists_delta_of_zero_not_mem_feasibleSet
  exact ⟨P, hint, hc, fun h0 ↦ hno (P.exists_delta_of_zero_mem_interior_kappaSet hint h0 hrec),
    hrec, hno⟩

/-! ### 7. Observation (Oc) constant-sign discrepancy (`verlan.tex` line 496) -/

/-- Concrete `CompactQCQP (Fin 2) (Fin 2)` witness with Hermitian scattering constraints and
`∀ j, (con j).c ≤ 0`, showing that `(X_full⁻¹ - G₀) *ᵥ x = s` need not imply `x ∈ feasibleSet`
without `0 ≤ (con j).c`. -/
def errataObsOcQCQP : CompactQCQP (Fin 2) (Fin 2) where
  obj := 0
  con
    | 0 => ComplexQuad.ofScattering (WithLp.toLp 2 ![1, 1]) 1 1 0
    | 1 => ComplexQuad.ofScattering (WithLp.toLp 2 ![1, 1]) (Matrix.diagonal ![4, -4]) 1 (-1 / 4)
  κ := ![1, 0]
  κ_nonneg j := by fin_cases j <;> norm_num
  feasible_nonempty := ⟨WithLp.toLp 2 ![(1 / 2 : ℂ), 0], Set.mem_iInter.mpr fun j ↦ by
    fin_cases j <;> simp [ComplexQuad.mem_feasibleSet_iff, ComplexQuad.eval_ofScattering,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num⟩
  compact_kappa := ComplexQuad.isCompact_feasibleSet_of_posDef (by
    rw [ComplexQuad.A_sum, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, zero_smul,
      ComplexQuad.A_ofScattering, Matrix.one_mul, Matrix.hermSymm_def, Matrix.conjTranspose_one]
    convert Matrix.PosDef.smul (Matrix.PosDef.one (R := ℂ) (n := Fin 2))
      (by norm_num : (0 : ℝ) < 2) using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> norm_num)

/-- On `errataObsOcQCQP` (`X_full⁻¹ = 2 • 1`, `G₀ = 1`, `s = ![1, 1]`), every constraint satisfies
`(con j).c ≤ 0` and `(X_full⁻¹ - G₀) *ᵥ x = s` holds at `x = ![1, 1]`, yet constraint `1` evaluates
to `-1/4 < 0` so `x ∉ feasibleSet`. -/
theorem errataObsOcQCQP_scattering_not_feasible :
    let s : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let X_full_inv : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • 1
    let G₀ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
    errataObsOcQCQP.IsScatteringProgram s (X_full_inv - G₀) ∧
      (∀ j, (errataObsOcQCQP.con j).c ≤ 0) ∧
      (X_full_inv - G₀) *ᵥ x.ofLp = s.ofLp ∧
      x ∉ errataObsOcQCQP.feasibleSet := by
  intro s X_full_inv G₀ x
  have hU : X_full_inv - G₀ = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X_full_inv, G₀] <;> norm_num
  have hscat : errataObsOcQCQP.IsScatteringProgram s (X_full_inv - G₀) := by
    rw [isScatteringProgram_iff, hU]
    intro j
    rw [ComplexQuad.isScatteringConstraint_iff]
    fin_cases j
    · exact Or.inr ⟨1, rfl⟩
    · exact Or.inr ⟨Matrix.diagonal ![4, -4], rfl⟩
  have hc : ∀ j, (errataObsOcQCQP.con j).c ≤ 0 := fun j ↦ by
    fin_cases j
    · simp [errataObsOcQCQP]
    · simp [errataObsOcQCQP]; norm_num
  have hsol : (X_full_inv - G₀) *ᵥ x.ofLp = s.ofLp := by
    rw [hU, Matrix.one_mulVec]
  have hnot : x ∉ errataObsOcQCQP.feasibleSet := by
    intro hx
    have h1 := (mem_feasibleSet_iff _ x).mp hx 1
    change 0 ≤ (ComplexQuad.ofScattering s (Matrix.diagonal ![4, -4]) 1 (-1 / 4)).eval x at h1
    rw [ComplexQuad.eval_ofScattering] at h1
    simp only [s, x, Matrix.mul_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.hermSymm_apply, Matrix.diagonal_apply, Fin.isValue] at h1
    norm_num at h1
  exact ⟨hscat, hc, hsol, hnot⟩

/-! ### 8. Joint intended-domain non-vacuity witness (`n = 2`, non-diagonal Hermitian) -/

/-- Source vector for the non-diagonal `Fin 2` scattering witness. -/
def nonDiagScatteringSource : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- Non-diagonal positive-definite Hermitian system matrix with complex non-real off-diagonal
entries `± i`. -/
def nonDiagScatteringU : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (2 : ℂ) else if i = 0 then Complex.I else -Complex.I

private lemma nonDiagScatteringU_isHermitian : nonDiagScatteringU.IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [nonDiagScatteringU]

private lemma nonDiagScatteringU_posDef : nonDiagScatteringU.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos nonDiagScatteringU_isHermitian fun v hv ↦ ?_
  rw [RCLike.pos_iff]
  refine ⟨?_, nonDiagScatteringU_isHermitian.im_star_dotProduct_mulVec_self v⟩
  have hre : (star v ⬝ᵥ nonDiagScatteringU *ᵥ v).re =
      (v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2 +
        ((v 0).re - (v 1).im) ^ 2 + ((v 0).im + (v 1).re) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, nonDiagScatteringU,
      Matrix.of_apply, Pi.star_apply, Complex.star_def, Complex.add_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    norm_num
    ring
  change 0 < (star v ⬝ᵥ nonDiagScatteringU *ᵥ v).re
  rw [hre]
  have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! h
    exact hv (by ext i; fin_cases i <;> simp [h.1, h.2])
  rcases hv01 with h0 | h1
  · have hpos : 0 < (v 0).re ^ 2 + (v 0).im ^ 2 := by
      by_contra! hle
      have hre0 : (v 0).re = 0 := by nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im]
      have him0 : (v 0).im = 0 := by nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im]
      exact h0 (Complex.ext hre0 him0)
    linarith [sq_nonneg (v 1).re, sq_nonneg (v 1).im, sq_nonneg ((v 0).re - (v 1).im),
      sq_nonneg ((v 0).im + (v 1).re)]
  · have hpos : 0 < (v 1).re ^ 2 + (v 1).im ^ 2 := by
      by_contra! hle
      have hre1 : (v 1).re = 0 := by nlinarith [sq_nonneg (v 1).re, sq_nonneg (v 1).im]
      have him1 : (v 1).im = 0 := by nlinarith [sq_nonneg (v 1).re, sq_nonneg (v 1).im]
      exact h1 (Complex.ext hre1 him1)
    linarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im, sq_nonneg ((v 0).re - (v 1).im),
      sq_nonneg ((v 0).im + (v 1).re)]

/-- Objective quadratic matrix for `nonDiagWitnessQCQP`, with complex non-real off-diagonal
entries `± i`. -/
def nonDiagObjA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (if i = 0 then (1 : ℂ) else (-1 : ℂ))
    else if i = 0 then Complex.I else -Complex.I

private lemma nonDiagObjA_isHermitian : nonDiagObjA.IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [nonDiagObjA]

/-- First witness operator for `nonDiagWitnessQCQP`. -/
def nonDiagQ₀ : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • 1

/-- Second witness operator for `nonDiagWitnessQCQP`. -/
def nonDiagQ₁ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then (1 : ℂ) else (-2 : ℂ)) else 0

private lemma nonDiag_con0_A_eq :
    (ComplexQuad.ofScattering nonDiagScatteringSource nonDiagQ₀ nonDiagScatteringU 1).A =
      nonDiagScatteringU := by
  rw [ComplexQuad.A_ofScattering, Matrix.hermSymm_def, nonDiagQ₀, Matrix.smul_mul, Matrix.one_mul,
    Matrix.conjTranspose_smul, nonDiagScatteringU_isHermitian.eq]
  have hstar : star (1 / 2 : ℂ) = 1 / 2 := by rw [star_div₀, star_one, star_ofNat]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hstar]
  ring

/-- Concrete non-diagonal `CompactQCQP (Fin 2) (Fin 2)` witness with complex non-real
off-diagonal entries in `obj.A`, `(con 0).A`, and `(con 1).A`, satisfying `IsScatteringProgram`.
-/
def nonDiagWitnessQCQP : CompactQCQP (Fin 2) (Fin 2) where
  obj := ⟨WithLp.toLp 2 ![1, 0], nonDiagObjA, by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [nonDiagObjA], 0⟩
  con := fun j ↦
    if j = 0 then ComplexQuad.ofScattering nonDiagScatteringSource nonDiagQ₀ nonDiagScatteringU 1
    else ComplexQuad.ofScattering nonDiagScatteringSource nonDiagQ₁ nonDiagScatteringU 0
  κ := ![1, 0]
  κ_nonneg j := by fin_cases j <;> norm_num
  feasible_nonempty := ⟨0, Set.mem_iInter.mpr fun j ↦ by
    fin_cases j <;> simp [ComplexQuad.mem_feasibleSet_iff, ComplexQuad.eval_ofScattering]⟩
  compact_kappa := ComplexQuad.isCompact_feasibleSet_of_posDef (by
    rw [ComplexQuad.A_sum, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero,
      zero_smul, one_smul, ComplexQuad.A_zero, add_zero]
    rw [nonDiag_con0_A_eq]
    exact nonDiagScatteringU_posDef)

private lemma nonDiagWitnessQCQP_obj_A : nonDiagWitnessQCQP.obj.A = nonDiagObjA := rfl

private lemma nonDiagWitnessQCQP_con_0 :
    nonDiagWitnessQCQP.con 0 =
      ComplexQuad.ofScattering nonDiagScatteringSource nonDiagQ₀ nonDiagScatteringU 1 := rfl

private lemma nonDiagWitnessQCQP_con_1 :
    nonDiagWitnessQCQP.con 1 =
      ComplexQuad.ofScattering nonDiagScatteringSource nonDiagQ₁ nonDiagScatteringU 0 := rfl

/-- Non-vacuity and strong-duality / minimax verification on the `n = 2` non-diagonal Hermitian
scattering witness `nonDiagWitnessQCQP`. -/
theorem nonDiagWitnessQCQP_nonVacuous :
    nonDiagWitnessQCQP.obj.A ≠ 0 ∧
    (nonDiagWitnessQCQP.obj.A 0 1).im ≠ 0 ∧
    ((nonDiagWitnessQCQP.con 0).A 0 1).im ≠ 0 ∧
    ((nonDiagWitnessQCQP.con 1).A 0 1).im ≠ 0 ∧
    nonDiagWitnessQCQP.IsScatteringProgram nonDiagScatteringSource nonDiagScatteringU ∧
    WithLp.toLp 2 ![(1 / 2 : ℂ), 0] ∈ nonDiagWitnessQCQP.feasibleSet ∧
    nonDiagWitnessQCQP.feasibleSet.Nonempty ∧
    ![(2 : ℝ), 0] ∈ nonDiagWitnessQCQP.strictDualCone ∧
    nonDiagWitnessQCQP.strictDualCone.Nonempty ∧
    nonDiagWitnessQCQP.sionSet.Nonempty ∧
    nonDiagWitnessQCQP.sionVal = nonDiagWitnessQCQP.dualVal := by
  have hobj_ne : nonDiagWitnessQCQP.obj.A ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    rw [nonDiagWitnessQCQP_obj_A] at h00
    simp [nonDiagObjA] at h00
  have hobj_im : (nonDiagWitnessQCQP.obj.A 0 1).im ≠ 0 := by
    rw [nonDiagWitnessQCQP_obj_A]
    simp [nonDiagObjA]
  have hcon0_im : ((nonDiagWitnessQCQP.con 0).A 0 1).im ≠ 0 := by
    rw [nonDiagWitnessQCQP_con_0, nonDiag_con0_A_eq]
    simp [nonDiagScatteringU]
  have hcon1_im : ((nonDiagWitnessQCQP.con 1).A 0 1).im ≠ 0 := by
    rw [nonDiagWitnessQCQP_con_1, ComplexQuad.A_ofScattering, Matrix.hermSymm_apply]
    simp [nonDiagQ₁, nonDiagScatteringU, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hscat :
      nonDiagWitnessQCQP.IsScatteringProgram nonDiagScatteringSource nonDiagScatteringU := by
    rw [isScatteringProgram_iff]
    intro j
    rw [ComplexQuad.isScatteringConstraint_iff]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · exact Or.inr ⟨nonDiagQ₀, nonDiagWitnessQCQP_con_0⟩
    · exact Or.inr ⟨nonDiagQ₁, nonDiagWitnessQCQP_con_1⟩
  let xFeas : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℂ), 0]
  have hxFeas : xFeas ∈ nonDiagWitnessQCQP.feasibleSet := by
    rw [mem_feasibleSet_iff]
    intro j
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · rw [nonDiagWitnessQCQP_con_0, ComplexQuad.eval_ofScattering, Matrix.hermSymm_def]
      simp [xFeas, nonDiagScatteringSource, nonDiagQ₀, nonDiagScatteringU,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    · rw [nonDiagWitnessQCQP_con_1, ComplexQuad.eval_ofScattering, Matrix.hermSymm_def]
      simp [xFeas, nonDiagScatteringSource, nonDiagQ₁, nonDiagScatteringU,
        Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
      norm_num
  let φStrict : Fin 2 → ℝ := ![2, 0]
  have hφStrict : φStrict ∈ nonDiagWitnessQCQP.strictDualCone := by
    rw [mem_strictDualCone_iff]
    refine ⟨fun j ↦ by fin_cases j <;> norm_num [φStrict], ?_⟩
    have hA_eq : nonDiagWitnessQCQP.obj.A + (nonDiagWitnessQCQP.compositeQuad φStrict).A =
        Matrix.of fun i j : Fin 2 ↦
          if i = j then (if i = 0 then (5 : ℂ) else (3 : ℂ))
          else if i = 0 then 3 * Complex.I else -3 * Complex.I := by
      rw [A_compositeQuad, Fin.sum_univ_two, nonDiagWitnessQCQP_obj_A,
        nonDiagWitnessQCQP_con_0, nonDiag_con0_A_eq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [nonDiagObjA, φStrict, Complex.real_smul, nonDiagScatteringU]; ring)
    rw [hA_eq]
    have hHerm : (Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then (5 : ℂ) else (3 : ℂ))
        else if i = 0 then 3 * Complex.I else -3 * Complex.I).IsHermitian := by
      refine Matrix.IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
    rw [RCLike.pos_iff]
    refine ⟨?_, hHerm.im_star_dotProduct_mulVec_self v⟩
    have hre : (star v ⬝ᵥ (Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then (5 : ℂ) else (3 : ℂ))
        else if i = 0 then 3 * Complex.I else -3 * Complex.I) *ᵥ v).re =
        2 * ((v 0).re ^ 2 + (v 0).im ^ 2) +
          3 * (((v 0).re - (v 1).im) ^ 2 + ((v 0).im + (v 1).re) ^ 2) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Pi.star_apply, Complex.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
      norm_num
      ring
    change 0 < (star v ⬝ᵥ (Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then (5 : ℂ) else (3 : ℂ))
        else if i = 0 then 3 * Complex.I else -3 * Complex.I) *ᵥ v).re
    rw [hre]
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> simp [hv0, h1])
      have hpos : 0 < (v 1).re ^ 2 + (v 1).im ^ 2 := by
        by_contra! hle
        have hre1 : (v 1).re = 0 := by nlinarith [sq_nonneg (v 1).re, sq_nonneg (v 1).im]
        have him1 : (v 1).im = 0 := by nlinarith [sq_nonneg (v 1).re, sq_nonneg (v 1).im]
        exact hv1 (Complex.ext hre1 him1)
      simp only [hv0, Complex.zero_re, Complex.zero_im, zero_sub, zero_add, neg_sq,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero]
      linarith
    · have hpos : 0 < (v 0).re ^ 2 + (v 0).im ^ 2 := by
        by_contra! hle
        have hre0 : (v 0).re = 0 := by nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im]
        have him0 : (v 0).im = 0 := by nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im]
        exact hv0 (Complex.ext hre0 him0)
      nlinarith [sq_nonneg ((v 0).re - (v 1).im), sq_nonneg ((v 0).im + (v 1).re)]
  have hsion_ne : nonDiagWitnessQCQP.sionSet.Nonempty :=
    nonDiagWitnessQCQP.feasibleSet_nonempty.mono
      (nonDiagWitnessQCQP.feasibleSet_subset_convexHullFeasible.trans
        nonDiagWitnessQCQP.convexHullFeasible_subset_sionSet)
  exact ⟨hobj_ne, hobj_im, hcon0_im, hcon1_im, hscat, hxFeas, ⟨xFeas, hxFeas⟩,
    hφStrict, ⟨φStrict, hφStrict⟩, hsion_ne, nonDiagWitnessQCQP.sionVal_eq_dualVal⟩

/-! ### 8. Eq. `\label{matCns}` missing factor of `2` (`verlan.tex` line 142) -/

/-- On a genuine invertible `Fin 2` scattering solution `(1 - G₀ * X_full) *ᵥ x = e_i` with
`Q = 1`, `X_full = 1`, `G₀ = 0`, `e_i = ![1, 1]`, and `x = ![1, 1]`, the symmetrized recast RHS
vanishes (`0 = 0`), while the literal factor-`1` LHS of `verlan.tex` line 142 evaluates to
`-2 ≠ 0` (contrast with `Optimization.inferredScattering_recast`). -/
theorem errata_matCns_factor_two :
    let G₀ : Matrix (Fin 2) (Fin 2) ℂ := 0
    let X_full : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℂ := 1
    let e_i : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
    IsUnit X_full ∧
      IsUnit (Matrix.inferredScattering G₀ e_i x) ∧
      (1 - G₀ * X_full) *ᵥ x.ofLp = e_i.ofLp ∧
      (star x.ofLp ⬝ᵥ Q *ᵥ e_i.ofLp).re -
          (star x.ofLp ⬝ᵥ Matrix.hermSymm (Q * (X_full⁻¹ - G₀)) *ᵥ x.ofLp).re ≠
        - (star x.ofLp ⬝ᵥ Matrix.hermSymm
            (Q * (X_full⁻¹ - Matrix.inferredScatteringInv G₀ e_i x)) *ᵥ x.ofLp).re := by
  intro G₀ X_full Q e_i x
  have hinf : Matrix.inferredScattering G₀ e_i x = 1 := by
    ext i j
    rw [Matrix.inferredScattering_apply]
    fin_cases i <;> fin_cases j <;> simp [G₀, e_i, x, Matrix.mulVec]
  have hinf_inv : Matrix.inferredScatteringInv G₀ e_i x = 1 := by
    ext i j
    rw [Matrix.inferredScatteringInv_apply]
    fin_cases i <;> fin_cases j <;> simp [G₀, e_i, x, Matrix.mulVec]
  refine ⟨isUnit_one, hinf ▸ isUnit_one, ?_, ?_⟩
  · simp [G₀, X_full, e_i, x]
  · rw [hinf_inv]
    simp [G₀, X_full, Q, e_i, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### 9. Lagrangian constant term `c_o` (`verlan.tex` line 241, eq. `\label{Lform}`) -/

/-- Concrete `CompactQCQP (Fin 1) (Fin 1)` with `obj.c = 1`, `obj.s = 0`, `obj.A = 0`, and
unit-disk constraint `1 - |x|^2 ≥ 0` (`IsScatteringProgram 0 1`), where omitting `P.obj.c` from
the Lagrangian yields dual value `0 < 1 = P.primalVal`. -/
def errataLagrangianConstQCQP : CompactQCQP (Fin 1) (Fin 1) where
  obj := ⟨0, 0, Matrix.isHermitian_zero, 1⟩
  con := fun _ ↦ ⟨0, 1, Matrix.isHermitian_one, 1⟩
  κ := fun _ ↦ 1
  κ_nonneg _ := zero_le_one
  feasible_nonempty := ⟨0, Set.mem_iInter.mpr fun _ ↦ by
    simp [ComplexQuad.mem_feasibleSet_iff, ComplexQuad.eval_def]⟩
  compact_kappa := ComplexQuad.isCompact_feasibleSet_of_posDef (by
    rw [ComplexQuad.A_sum]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_smul]
    exact Matrix.PosDef.one)

/-- Omitting `P.obj.c` from the Lagrangian at `verlan.tex` line 241 lowers the dual infimum on
`errataLagrangianConstQCQP` to `≤ 0 < 1 = errataLagrangianConstQCQP.primalVal`. -/
theorem errataLagrangianConstQCQP_literal_lt_primalVal :
    errataLagrangianConstQCQP.IsScatteringProgram 0 1 ∧
      errataLagrangianConstQCQP.primalVal = (1 : EReal) ∧
      (⨅ (φ : Fin 1 → ℝ) (_ : φ ∈ errataLagrangianConstQCQP.dualCone),
        (⨆ (x : EuclideanSpace ℂ (Fin 1)) (_ : x ∈ errataLagrangianConstQCQP.kappaSet),
          ((2 * (star errataLagrangianConstQCQP.obj.s.ofLp ⬝ᵥ x.ofLp).re -
              (star x.ofLp ⬝ᵥ errataLagrangianConstQCQP.obj.A *ᵥ x.ofLp).re +
              (errataLagrangianConstQCQP.compositeQuad φ).eval x : ℝ) : EReal))) <
        errataLagrangianConstQCQP.primalVal := by
  have hscat : errataLagrangianConstQCQP.IsScatteringProgram 0 1 := by
    rw [isScatteringProgram_iff]
    intro _
    rw [ComplexQuad.isScatteringConstraint_iff]
    refine Or.inr ⟨(1 / 2 : ℂ) • 1, ?_⟩
    rw [ComplexQuad.ofScattering_def]
    refine ComplexQuad.ext (by ext i; simp [errataLagrangianConstQCQP]) ?_ rfl
    ext i j
    fin_cases i; fin_cases j
    simp [errataLagrangianConstQCQP, Matrix.hermSymm_apply]
    norm_num
  have hprimal : errataLagrangianConstQCQP.primalVal = (1 : EReal) := by
    rw [primalVal_def]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun x _ ↦ ?_
      simp [errataLagrangianConstQCQP, ComplexQuad.eval_def]
    · obtain ⟨x₀, hx₀⟩ := errataLagrangianConstQCQP.feasibleSet_nonempty
      refine le_iSup₂_of_le x₀ hx₀ ?_
      simp [errataLagrangianConstQCQP, ComplexQuad.eval_def]
  have h0_dual : (0 : Fin 1 → ℝ) ∈ errataLagrangianConstQCQP.dualCone := by
    rw [mem_dualCone_iff]
    refine ⟨fun _ ↦ le_rfl, ?_⟩
    simp [errataLagrangianConstQCQP, Matrix.PosSemidef.zero]
  have hlit_le :
      (⨅ (φ : Fin 1 → ℝ) (_ : φ ∈ errataLagrangianConstQCQP.dualCone),
        (⨆ (x : EuclideanSpace ℂ (Fin 1)) (_ : x ∈ errataLagrangianConstQCQP.kappaSet),
          ((2 * (star errataLagrangianConstQCQP.obj.s.ofLp ⬝ᵥ x.ofLp).re -
              (star x.ofLp ⬝ᵥ errataLagrangianConstQCQP.obj.A *ᵥ x.ofLp).re +
              (errataLagrangianConstQCQP.compositeQuad φ).eval x : ℝ) : EReal))) ≤ 0 := by
    refine iInf₂_le_of_le 0 h0_dual ?_
    refine iSup₂_le fun x _ ↦ ?_
    simp [errataLagrangianConstQCQP, ComplexQuad.eval_def]
  exact ⟨hscat, hprimal, hlit_le.trans_lt (by rw [hprimal]; norm_num)⟩

/-! ### 10. Scrape boundary condition `s_o - A_o x ≠ 0` (`verlan.tex` line 549) -/

/-- On the unit-disk QCQP `errataLagrangianConstQCQP` (`IsScatteringProgram 0 1`), the literal
norm condition `∀ x ∈ P.sionSet, ‖A_o x‖ ≤ ‖s_o‖` holds everywhere, and `0 ∈ P.sionSet`
maximizes `P.obj.eval` on `P.sionSet`, yet `0 ∉ frontier P.sionSet` because `s_o - A_o 0 = 0`
(contrast with `CompactQCQP.mem_frontier_sionSet_of_isMaxOn_obj`). -/
theorem errata_verlan_boundary_interior_max :
    let P := errataLagrangianConstQCQP
    P.IsScatteringProgram 0 1 ∧
      (∀ x ∈ P.sionSet, ‖WithLp.toLp 2 (P.obj.A *ᵥ x.ofLp)‖ ≤ ‖P.obj.s‖) ∧
      (0 : EuclideanSpace ℂ (Fin 1)) ∈ P.sionSet ∧
      IsMaxOn P.obj.eval P.sionSet 0 ∧
      (0 : EuclideanSpace ℂ (Fin 1)) ∉ frontier P.sionSet := by
  intro P
  have hscat : P.IsScatteringProgram 0 1 := errataLagrangianConstQCQP_literal_lt_primalVal.1
  have hnorm : ∀ x ∈ P.sionSet, ‖WithLp.toLp 2 (P.obj.A *ᵥ x.ofLp)‖ ≤ ‖P.obj.s‖ := by
    intro x _
    simp [P, errataLagrangianConstQCQP]
  have hball_sub : Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1 ⊆ P.feasibleSet := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [mem_feasibleSet_iff]
    intro _
    change 0 ≤ (errataLagrangianConstQCQP.con 0).eval x
    rw [fin1_eval_ball _ rfl rfl rfl]
    have hnorm1 : ‖x.ofLp 0‖ < 1 := by
      have h0 : ‖x.ofLp 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
      exact h0.trans_lt hx
    have hsq : (x.ofLp 0).re ^ 2 + (x.ofLp 0).im ^ 2 < 1 := by
      have hn : (x.ofLp 0).re ^ 2 + (x.ofLp 0).im ^ 2 = ‖x.ofLp 0‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hn]
      nlinarith [norm_nonneg (x.ofLp 0)]
    linarith
  have hball_sion : Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1 ⊆ P.sionSet :=
    hball_sub.trans (P.feasibleSet_subset_convexHullFeasible.trans
      P.convexHullFeasible_subset_sionSet)
  have h0_mem : (0 : EuclideanSpace ℂ (Fin 1)) ∈ P.sionSet :=
    hball_sion (Metric.mem_ball_self zero_lt_one)
  have hmax : IsMaxOn P.obj.eval P.sionSet 0 := by
    intro x _
    simp [P, errataLagrangianConstQCQP, ComplexQuad.eval_def]
  have h0_int : (0 : EuclideanSpace ℂ (Fin 1)) ∈ interior P.sionSet :=
    interior_maximal hball_sion Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)
  exact ⟨hscat, hnorm, h0_mem, hmax, fun hf ↦ hf.2 h0_int⟩

end CompactQCQP

end Optimization

end

end Papers.arxiv_2504_14083
