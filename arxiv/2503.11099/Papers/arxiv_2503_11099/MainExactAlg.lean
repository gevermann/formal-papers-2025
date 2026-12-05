module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Bhattacharyya, Weiming Feng, Piyush
   Srivastava, "Approximating the Total Variation Distance between Gaussians", arXiv:2503.11099
   (v1), https://arxiv.org/abs/2503.11099v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2503_11099.DiscreteProductDet
public import Papers.arxiv_2503_11099.DiscreteProductIS
public import Papers.arxiv_2503_11099.DiscreteProductRand
public import Papers.arxiv_2503_11099.GaussianDiscretization
public import Papers.arxiv_2503_11099.GaussianSupportReduction
public import Papers.arxiv_2503_11099.GaussianTVBounds
public import Papers.arxiv_2503_11099.Preliminaries

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exact-Diagonalization Multivariate Gaussian TV Approximation Algorithms

Synthesis of the deterministic and randomized multivariate Gaussian total variation distance
approximation algorithms in the Real-RAM model with exact matrix diagonalizations from
`arXiv:2503.11099v1`
(*Approximating the Total Variation Distance between Gaussians* by Arnab Bhattacharyya, Weiming
Feng, and Piyush Srivastava).

## Main declarations

* `IsMultGaussianTVApprox`: multiplicative `(1 ± ε)` approximation predicate for `\multnormtv{}`.
* `MultGaussianReduceOut`, `multGaussianReductionPrefix`, `multGaussianReductionPrefix_spec`:
  deterministic Real-RAM support, diagonalization, and discretization prefix combining Gram–Schmidt
  support reduction (`psdSupportReduceProg`), exact product diagonalization
  (`exactProductReduceProg`), and coordinate discretization
  (`diagGaussianReductionProg`).
* `multGaussianTVDetProg`, `multGaussianTVDetProg_spec`: complete deterministic Real-RAM algorithm
  and runtime bound for `\multnormtv{}`.
* `multGaussianTVRandProg`, `multGaussianTVRandProg_spec`: complete randomized Real-RAM algorithm
  with success probability `≥ 1 - δ` and arithmetic/randomness bounds for `\multnormtv{}`.

## Source correspondence

* `arXiv:2503.11099v1` (`ms.tex`), Section 1.1 (`Our Contribution`, lines 178–231):
  `\label{prob:TV}`, `\label{thm-gauss-rand}`.
* Section 4 (`The Final Algorithm`, lines 1003–1015): composition of `\label{lem:product}`,
  `\label{lem:reduction}` with `\label{lem:alg1}` and `\label{lem:alg2}`.

## Formalization Notes

* None in the theorems of this module.
-/

public section

noncomputable section

open scoped ENNReal NNReal Real Matrix MatrixOrder RealInnerProductSpace
open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2503_11099

/-! ### 1. Problem Specification (`prob:TV`) and Deterministic Real-RAM `bind` Helpers -/

section ProblemAndBindHelpers

/-- Multiplicative `(1 ± ε)` approximation predicate for `\multnormtv{}` (`\label{prob:TV}`,
`ms.tex:178–189`): `z` lies in `[(1 - ε) * D, (1 + ε) * D]`, where
`D = probTVDist (multivariateGaussian (WithLp.toLp 2 μ₁) S₁)
(multivariateGaussian (WithLp.toLp 2 μ₂) S₂)`. -/
def IsMultGaussianTVApprox {n : ℕ} (μ₁ μ₂ : Fin n → ℝ)
    (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ) (ε z : ℝ) : Prop :=
  let D := probTVDist (multivariateGaussian (WithLp.toLp 2 μ₁) S₁)
    (multivariateGaussian (WithLp.toLp 2 μ₂) S₂)
  (1 - ε) * D ≤ z ∧ z ≤ (1 + ε) * D

/-- Definitional unfolding of `IsMultGaussianTVApprox`. -/
lemma isMultGaussianTVApprox_def {n : ℕ} (μ₁ μ₂ : Fin n → ℝ)
    (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ) (ε z : ℝ) :
    IsMultGaussianTVApprox μ₁ μ₂ S₁ S₂ ε z =
      (let D := probTVDist (multivariateGaussian (WithLp.toLp 2 μ₁) S₁)
        (multivariateGaussian (WithLp.toLp 2 μ₂) S₂)
      (1 - ε) * D ≤ z ∧ z ≤ (1 + ε) * D) := by rfl

/-- Equivalence characterization of `IsMultGaussianTVApprox`. -/
@[grind =] lemma isMultGaussianTVApprox_iff {n : ℕ} {μ₁ μ₂ : Fin n → ℝ}
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} {ε z : ℝ} :
    IsMultGaussianTVApprox μ₁ μ₂ S₁ S₂ ε z ↔
      (1 - ε) * probTVDist (multivariateGaussian (WithLp.toLp 2 μ₁) S₁)
          (multivariateGaussian (WithLp.toLp 2 μ₂) S₂) ≤ z ∧
        z ≤ (1 + ε) * probTVDist (multivariateGaussian (WithLp.toLp 2 μ₁) S₁)
          (multivariateGaussian (WithLp.toLp 2 μ₂) S₂) := by rfl

/-- Determinism of `p.bind f` when `p` is deterministic and `f p.runDet` is deterministic. -/
lemma isDeterministic_bind_of_det {α β : Type*} {p : RealRAMProg α}
    (hp : p.IsDeterministic) {f : α → RealRAMProg β} (hf : (f p.runDet).IsDeterministic) :
    (p.bind f).IsDeterministic := by
  induction p with
  | pure a => exact hf
  | op1 op x k ih => exact ih (evalUnaryOp op x) hp hf
  | op2 op x y k ih => exact ih (evalBinaryOp op x y) hp hf
  | diag A hA k ih => exact ih (exactEigenData A hA) hp hf
  | bernoulli _ _ _ => exact False.elim hp

/-- Diagonalization size list of `p.bind f` when `p` is deterministic. -/
lemma diagSizes_bind_of_det {α β : Type*} {p : RealRAMProg α} (hp : p.IsDeterministic)
    (f : α → RealRAMProg β) :
    (p.bind f).diagSizes = p.diagSizes ++ (f p.runDet).diagSizes := by
  induction p with
  | pure a => rfl
  | op1 op x k ih => exact ih (evalUnaryOp op x) hp
  | op2 op x y k ih => exact ih (evalBinaryOp op x y) hp
  | diag A hA k ih => exact congrArg (List.cons _) (ih (exactEigenData A hA) hp)
  | bernoulli _ _ _ => exact False.elim hp

/-- Exact arithmetic cost additivity of `p.bind f` when `p` is deterministic. -/
lemma arithCost_bind_of_det {α β : Type*} {p : RealRAMProg α} (hp : p.IsDeterministic)
    (f : α → RealRAMProg β) :
    (p.bind f).arithCost = p.arithCost + (f p.runDet).arithCost := by
  induction p with
  | pure a => rw [RealRAMProg.arithCost_pure, Nat.zero_add]; rfl
  | op1 op x k ih =>
      exact (congrArg (1 + ·) (ih (evalUnaryOp op x) hp)).trans (Nat.add_assoc _ _ _).symm
  | op2 op x y k ih =>
      exact (congrArg (1 + ·) (ih (evalBinaryOp op x y) hp)).trans (Nat.add_assoc _ _ _).symm
  | diag A hA k ih => exact ih (exactEigenData A hA) hp
  | bernoulli _ _ _ => exact False.elim hp

private lemma randomCost_bind_of_det {α β : Type*} {p : RealRAMProg α} (hp : p.IsDeterministic)
    (f : α → RealRAMProg β) :
    (p.bind f).randomCost = p.randomCost + (f p.runDet).randomCost := by
  induction p with
  | pure a => rw [RealRAMProg.randomCost_pure, Nat.zero_add]; rfl
  | op1 op x k ih => exact ih (evalUnaryOp op x) hp
  | op2 op x y k ih => exact ih (evalBinaryOp op x y) hp
  | diag A hA k ih => exact ih (exactEigenData A hA) hp
  | bernoulli _ _ _ => exact False.elim hp

private lemma randomCost_eq_zero_of_det {α : Type*} {p : RealRAMProg α} (hp : p.IsDeterministic) :
    p.randomCost = 0 := by
  induction p with
  | pure _ => rfl
  | op1 op x k ih => exact ih (evalUnaryOp op x) hp
  | op2 op x y k ih => exact ih (evalBinaryOp op x y) hp
  | diag A hA k ih => exact ih (exactEigenData A hA) hp
  | bernoulli _ _ _ => exact False.elim hp

private lemma prob_bind_of_det {α β : Type*} {p : RealRAMProg α} (hp : p.IsDeterministic)
    (f : α → RealRAMProg β) (Q : β → Prop) :
    (p.bind f).prob Q = (f p.runDet).prob Q := by
  induction p with
  | pure a => rfl
  | op1 op x k ih => exact ih (evalUnaryOp op x) hp
  | op2 op x y k ih => exact ih (evalBinaryOp op x y) hp
  | diag A hA k ih => exact ih (exactEigenData A hA) hp
  | bernoulli _ _ _ => exact False.elim hp

private lemma mul_rel_approx_three {D D₁ z ε : ℝ} (hD : 0 ≤ D) (hε0 : 0 < ε) (hε1 : ε < 1)
    (h₁ : |D₁ - D| ≤ (ε / 3) * D) (h₂ : (1 - ε / 2) * D₁ ≤ z ∧ z ≤ (1 + ε / 2) * D₁) :
    (1 - ε) * D ≤ z ∧ z ≤ (1 + ε) * D := by
  have h1 : (1 - ε / 3) * D ≤ D₁ := by linarith [(abs_le.mp h₁).1]
  have h2 : D₁ ≤ (1 + ε / 3) * D := by linarith [(abs_le.mp h₁).2]
  have hlow : (1 - ε) * D ≤ (1 - ε / 2) * ((1 - ε / 3) * D) := by
    nlinarith [sq_nonneg ε]
  have hhigh : (1 + ε / 2) * ((1 + ε / 3) * D) ≤ (1 + ε) * D := by
    have hsq : ε ^ 2 * D ≤ ε * D := mul_le_mul_of_nonneg_right (by nlinarith) hD
    nlinarith
  have hlo' : (1 - ε / 2) * ((1 - ε / 3) * D) ≤ (1 - ε / 2) * D₁ :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have hhi' : (1 + ε / 2) * D₁ ≤ (1 + ε / 2) * ((1 + ε / 3) * D) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  exact ⟨hlow.trans (hlo'.trans h₂.1), (h₂.2.trans hhi').trans hhigh⟩

/-- Elementary numerical bound `1 / 2 ≤ log 2`. -/
lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp : Real.exp (1 / 2) ≤ 2 := by
    have : (Real.exp (1 / 2)) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2)]
  exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp

/-- Elementary numerical bound `2 ≤ log 8`. -/
lemma log_eight_ge_two : (2 : ℝ) ≤ Real.log 8 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have hexp : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hexp]
  have h1 : Real.exp 1 ≤ 2.8 := by linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos 1]

end ProblemAndBindHelpers

/-! ### 2. Multivariate Gaussian Reduction Prefix (`lem:product` + `lem:reduction`) -/

section MultivariatePrefix

/-- Output of `multGaussianReductionPrefix`: either an exact total variation distance `v ∈ {0, 1}`
from support/rank reduction or `2 * r` discrete product distributions `(p, q)` on `Fin M` whose
product TV distance approximates `D` within relative error `ε / 3`. -/
inductive MultGaussianReduceOut : Type
  | exactVal (v : ℝ) : MultGaussianReduceOut
  | discreteProd (r M : ℕ) (p q : Fin r → Fin M → ℝ) : MultGaussianReduceOut

private lemma exactProductReduceProg_symmetrize_aux {r : ℕ} (μ₁ μ₂ : Fin r → ℝ)
    {S₁ S₂ : Matrix (Fin r) (Fin r) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (A B : Matrix (Fin r) (Fin r) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (eA : A = S₁) (eB : B = S₂) :
    exactProductReduceProg μ₁ μ₂ A hA B hB =
      exactProductReduceProg μ₁ μ₂ S₁ hS₁.isHermitian S₂ hS₂.isHermitian := by
  subst eA; subst eB; rfl

private lemma exactProductReduceProg_symmetrize {r : ℕ} (μ₁ μ₂ : Fin r → ℝ)
    {S₁ S₂ : Matrix (Fin r) (Fin r) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    exactProductReduceProg μ₁ μ₂ (symmetrizeMatrix S₁) (isHermitian_symmetrizeMatrix S₁)
        (symmetrizeMatrix S₂) (isHermitian_symmetrizeMatrix S₂) =
      exactProductReduceProg μ₁ μ₂ S₁ hS₁.isHermitian S₂ hS₂.isHermitian :=
  exactProductReduceProg_symmetrize_aux μ₁ μ₂ hS₁ hS₂ (symmetrizeMatrix S₁) (symmetrizeMatrix S₂)
    (isHermitian_symmetrizeMatrix S₁) (isHermitian_symmetrizeMatrix S₂)
    (symmetrizeMatrix_eq_self hS₁.isHermitian) (symmetrizeMatrix_eq_self hS₂.isHermitian)

/-- Deterministic Real-RAM reduction prefix from `n`-dimensional positive-semidefinite Gaussians
`(N(μ₁, S₁), N(μ₂, S₂))` to either exact `{0, 1}` TV distance or `2 * r` discrete product
distributions `(P̃_i, Q̃_i)` on `Fin M` (`\label{lem:product}` + `\label{lem:reduction}`). -/
def multGaussianReductionPrefix {n : ℕ} (μ₁ μ₂ : Fin n → ℝ)
    (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) : RealRAMProg MultGaussianReduceOut :=
  (psdSupportReduceProg μ₁ μ₂ S₁ S₂).bind fun
    | .exactVal v => .pure (.exactVal v)
    | .reduced r μ₁' μ₂' S₁' S₂' =>
        (exactProductReduceProg μ₁' μ₂' (symmetrizeMatrix S₁') (isHermitian_symmetrizeMatrix S₁')
          (symmetrizeMatrix S₂') (isHermitian_symmetrizeMatrix S₂')).bind fun (μ_out, S_out) ↦
          (diagGaussianReductionProg μ_out (fun i ↦ S_out i i) ε).map fun ⟨M, p, q⟩ ↦
            .discreteProd r M p q

/-- Exact correctness, diagonalization count, and arithmetic complexity specification of
`multGaussianReductionPrefix` (`\label{lem:product}` + `\label{lem:reduction}`). -/
theorem multGaussianReductionPrefix_spec {n : ℕ} (μ₁ μ₂ : Fin n → ℝ)
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    let D := probTVDist (multivariateGaussian (WithLp.toLp 2 μ₁) S₁)
      (multivariateGaussian (WithLp.toLp 2 μ₂) S₂)
    let pref := multGaussianReductionPrefix μ₁ μ₂ S₁ S₂ ε
    pref.IsDeterministic ∧
    pref.diagSizes.length ≤ 2 ∧
    (∀ s ∈ pref.diagSizes, s ≤ n) ∧
    match pref.runDet with
    | .exactVal v =>
        v = D ∧ (v = 0 ∨ v = 1) ∧ pref.diagSizes = [] ∧ pref.arithCost ≤ 55 * (n + 1) ^ 3
    | .discreteProd r M p q =>
        1 ≤ r ∧ r ≤ n ∧ 1 ≤ M ∧ 0 < D ∧
        (M : ℝ) ≤ 200000 * ((n : ℝ) / ε) * Real.log (2 * (n : ℝ) / (ε * D)) ∧
        (pref.arithCost : ℝ) ≤ 552 * (n : ℝ) ^ 3 +
          10 ^ 16 * ((n : ℝ) ^ 2 / ε) * (Real.log (2 * (n : ℝ) / (ε * D))) ^ 3 ∧
        ∃ (hp : ∀ i : Fin r, IsProbDist (p i)) (hq : ∀ i : Fin r, IsProbDist (q i)),
          |probTVDist (Measure.pi fun i ↦ (hp i).toPMF.toMeasure)
              (Measure.pi fun i ↦ (hq i).toPMF.toMeasure) - D| ≤ (ε / 3) * D := by
  intro D pref
  obtain ⟨hpsd_det, hpsd_dg, hpsd_ac, hpsd_ok⟩ := psdSupportReduceProg_spec μ₁ μ₂ hS₁ hS₂
  set psd := psdSupportReduceProg μ₁ μ₂ S₁ S₂
  cases hres : psd.runDet with
  | exactVal v =>
      rw [hres] at hpsd_ok
      have hdet : pref.IsDeterministic := by
        dsimp only [pref, multGaussianReductionPrefix]
        exact isDeterministic_bind_of_det hpsd_det (by rw [hres]; exact trivial)
      have hdg : pref.diagSizes = [] := by
        dsimp only [pref, multGaussianReductionPrefix]
        rw [diagSizes_bind_of_det hpsd_det, hres]; simpa using hpsd_dg
      have hac : pref.arithCost ≤ 55 * (n + 1) ^ 3 := by
        dsimp only [pref, multGaussianReductionPrefix]
        rw [arithCost_bind_of_det hpsd_det, hres, RealRAMProg.arithCost_pure, Nat.add_zero]
        exact hpsd_ac
      have hrun : pref.runDet = .exactVal v := by
        dsimp only [pref, multGaussianReductionPrefix]
        rw [RealRAMProg.runDet_bind hpsd_det, hres]; rfl
      refine ⟨hdet, by rw [hdg]; simp, fun _ hs ↦ by rw [hdg] at hs; simp at hs, ?_⟩
      change match pref.runDet with
        | .exactVal v => _
        | .discreteProd r M p q => _
      rw [hrun]
      exact ⟨hpsd_ok.1, hpsd_ok.2, hdg, hac⟩
  | reduced r μ₁' μ₂' S₁' S₂' =>
      rw [hres] at hpsd_ok
      obtain ⟨hr1, hrn, hS₁', hS₂', hD'_pos, hD'_eq⟩ := hpsd_ok
      set ex := exactProductReduceProg μ₁' μ₂' (symmetrizeMatrix S₁')
        (isHermitian_symmetrizeMatrix S₁') (symmetrizeMatrix S₂')
        (isHermitian_symmetrizeMatrix S₂')
      have hex_eq : ex = exactProductReduceProg μ₁' μ₂' S₁' hS₁'.isHermitian S₂'
          hS₂'.isHermitian := exactProductReduceProg_symmetrize μ₁' μ₂' hS₁' hS₂'
      obtain ⟨hex_det, hex_dg, hex_ac, _, _, ⟨d, hd_pos, hd_diag⟩, htv_ex⟩ :=
        exactProductReduceProg_spec μ₁' μ₂' hS₁' hS₂'
      rw [← hex_eq] at hex_det hex_dg hex_ac hd_diag htv_ex
      let μ_out := ex.runDet.1
      let S_out := ex.runDet.2
      have hS_out_diag : S_out = Matrix.diagonal (fun i ↦ S_out i i) := by
        dsimp only [S_out]; rw [hd_diag]; ext i j; by_cases hij : i = j <;> simp [hij]
      have hS_out_pos : ∀ i : Fin r, 0 < S_out i i := fun i ↦ by
        have hdiag_i : S_out i i = d i := by
          dsimp only [S_out]; rw [hd_diag, Matrix.diagonal_apply_eq]
        exact hdiag_i ▸ hd_pos i
      have hD_pos : 0 < D := by dsimp only [D]; rw [← hD'_eq]; exact hD'_pos
      have hD_diag_eq : probTVDist
          (multivariateGaussian (WithLp.toLp 2 μ_out) (Matrix.diagonal (fun i ↦ S_out i i)))
          (multivariateGaussian 0 1) = D := by
        rw [← hS_out_diag, ← htv_ex, hD'_eq]
      obtain ⟨hred_det, hred_dg, hred_ac, hM1, hM_le, hp_dist, hq_dist, hred_err⟩ :=
        diagGaussianReductionProg_spec_real hr1 μ_out hS_out_pos hε₀ hε₁ (hD_diag_eq.symm ▸ hD_pos)
      rw [hD_diag_eq] at hred_ac hM_le hred_err
      set red := diagGaussianReductionProg μ_out (fun i ↦ S_out i i) ε
      have hmap_det :
          (red.map fun ⟨M, p, q⟩ ↦ MultGaussianReduceOut.discreteProd r M p q).IsDeterministic :=
        isDeterministic_bind_of_det hred_det trivial
      have hmap_dg :
          (red.map fun ⟨M, p, q⟩ ↦ MultGaussianReduceOut.discreteProd r M p q).diagSizes = [] := by
        change (red.bind _).diagSizes = []
        rw [diagSizes_bind_of_det hred_det, hred_dg]; rfl
      have hcont_det : ((ex.bind fun (μ₀, S₀) ↦
          (diagGaussianReductionProg μ₀ (fun i ↦ S₀ i i) ε).map fun ⟨M, p, q⟩ ↦
            MultGaussianReduceOut.discreteProd r M p q)).IsDeterministic :=
        isDeterministic_bind_of_det hex_det hmap_det
      have hdet : pref.IsDeterministic :=
        isDeterministic_bind_of_det hpsd_det (by rw [hres]; exact hcont_det)
      have hdg_eq : pref.diagSizes = [r, r] := by
        dsimp only [pref, multGaussianReductionPrefix]
        rw [diagSizes_bind_of_det hpsd_det, hres, hpsd_dg, List.nil_append,
          diagSizes_bind_of_det hex_det, hex_dg]
        change [r, r] ++ (red.map _).diagSizes = [r, r]
        rw [hmap_dg, List.append_nil]
      have hdg_len : pref.diagSizes.length ≤ 2 := by simp [hdg_eq]
      have hdg_mem : ∀ s ∈ pref.diagSizes, s ≤ n := fun s hs ↦ by
        rw [hdg_eq] at hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> exact hrn
      have hrun_pref :
          pref.runDet = .discreteProd r red.runDet.1 red.runDet.2.1 red.runDet.2.2 := by
        dsimp only [pref, multGaussianReductionPrefix]
        rw [RealRAMProg.runDet_bind hpsd_det, hres, RealRAMProg.runDet_bind hex_det]
        change (red.bind _).runDet = _
        rw [RealRAMProg.runDet_bind hred_det]; rfl
      have hr_r : (r : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hrn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (hr1.trans hrn)
      have hr1_r : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
      have hD_le1 : D ≤ 1 := probTVDist_le_one _ _
      have hlog_pos : 0 < Real.log (2 * (r : ℝ) / (ε * D)) := by
        have harg : 2 ≤ 2 * (r : ℝ) / (ε * D) := by
          rw [le_div_iff₀ (by positivity)]
          have : ε * D ≤ 1 := by nlinarith
          nlinarith
        exact lt_of_lt_of_le (by linarith [log_two_ge_half]) (Real.log_le_log (by norm_num) harg)
      have hlog_mono : Real.log (2 * (r : ℝ) / (ε * D)) ≤ Real.log (2 * (n : ℝ) / (ε * D)) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) (by positivity))
      have hM_bound : (red.runDet.1 : ℝ) ≤ 200000 * ((n : ℝ) / ε) *
          Real.log (2 * (n : ℝ) / (ε * D)) := by
        refine hM_le.trans ?_
        have hn_fac : 200000 * ((r : ℝ) / ε) ≤ 200000 * ((n : ℝ) / ε) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr_r hε₀.le) (by norm_num)
        exact mul_le_mul hn_fac hlog_mono hlog_pos.le (by positivity)
      have hred_ac_bound : (red.arithCost : ℝ) ≤
          10 ^ 16 * ((n : ℝ) ^ 2 / ε) * (Real.log (2 * (n : ℝ) / (ε * D))) ^ 3 := by
        refine hred_ac.trans ?_
        have hr2_le : 10 ^ 16 * ((r : ℝ) ^ 2 / ε) ≤ 10 ^ 16 * ((n : ℝ) ^ 2 / ε) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by nlinarith) hε₀.le)
            (by positivity)
        exact mul_le_mul hr2_le (pow_le_pow_left₀ hlog_pos.le hlog_mono 3)
          (by positivity) (by positivity)
      have hmap_ac :
          (red.map fun ⟨M, p, q⟩ ↦ MultGaussianReduceOut.discreteProd r M p q).arithCost =
            red.arithCost := by
        change (red.bind _).arithCost = red.arithCost
        rw [arithCost_bind_of_det hred_det, RealRAMProg.arithCost_pure, Nat.add_zero]
      have hac_nat : pref.arithCost ≤ 55 * (n + 1) ^ 3 + 14 * (n + 1) ^ 3 + red.arithCost := by
        dsimp only [pref, multGaussianReductionPrefix]
        rw [arithCost_bind_of_det hpsd_det, hres, arithCost_bind_of_det hex_det]
        change psd.arithCost + (ex.arithCost + (red.map _).arithCost) ≤ _
        rw [hmap_ac]
        have h14 : ex.arithCost ≤ 14 * (n + 1) ^ 3 :=
          hex_ac.trans (Nat.mul_le_mul_left 14 (Nat.pow_le_pow_left (Nat.succ_le_succ hrn) 3))
        omega
      have h552 : ((55 * (n + 1) ^ 3 + 14 * (n + 1) ^ 3 : ℕ) : ℝ) ≤ 552 * (n : ℝ) ^ 3 := by
        push_cast
        have : ((n : ℝ) + 1) ^ 3 ≤ (2 * (n : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 3
        linarith [show (55 + 14 : ℝ) * (2 * (n : ℝ)) ^ 3 = 552 * (n : ℝ) ^ 3 by ring]
      have hac_real : (pref.arithCost : ℝ) ≤ 552 * (n : ℝ) ^ 3 +
          10 ^ 16 * ((n : ℝ) ^ 2 / ε) * (Real.log (2 * (n : ℝ) / (ε * D))) ^ 3 := by
        have hac_r : (pref.arithCost : ℝ) ≤ ((55 * (n + 1) ^ 3 + 14 * (n + 1) ^ 3 : ℕ) : ℝ) +
            (red.arithCost : ℝ) := by exact_mod_cast hac_nat
        linarith
      refine ⟨hdet, hdg_len, hdg_mem, ?_⟩
      change match pref.runDet with
        | .exactVal v => _
        | .discreteProd r M p q => _
      rw [hrun_pref]
      exact ⟨hr1, hrn, hM1, hD_pos, hM_bound, hac_real, hp_dist, hq_dist, hred_err⟩

end MultivariatePrefix

/-! ### 3. Deterministic and Randomized Main Algorithms (`thm-gauss-det`, `thm-gauss-rand`) -/

section MainRealRAMTheorems

/-- Deterministic Real-RAM algorithm solving `\multnormtv{}` (`\label{thm-gauss-det}`,
`ms.tex:216–222`). -/
def multGaussianTVDetProg {n : ℕ} (μ₁ μ₂ : Fin n → ℝ)
    (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) : RealRAMProg ℝ :=
  (multGaussianReductionPrefix μ₁ μ₂ S₁ S₂ ε).bind fun
    | .exactVal v => .pure v
    | .discreteProd _ _ p q => disProdTVDetProg p q (ε / 2)

private lemma log_M_bound_det {n : ℕ} (hn : 1 ≤ n) {ε D M : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hD₀ : 0 < D) (hD₁ : D ≤ 1) (hM1 : 1 ≤ M)
    (hM_le : M ≤ 200000 * ((n : ℝ) / ε) * Real.log (2 * (n : ℝ) / (ε * D))) :
    Real.log M ≤ 32 * (Real.log (2 * (n : ℝ) / ε) + Real.log (Real.log (3 / D))) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  set u := Real.log (2 * (n : ℝ) / ε)
  set v := Real.log (3 / D)
  have hu_ge : (1 / 2 : ℝ) ≤ u := by
    have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) / ε := by rw [le_div_iff₀ hε₀]; nlinarith
    exact log_two_ge_half.trans (Real.log_le_log (by norm_num) h2)
  have hv_gt1 : 1 < v := by
    have h3 : Real.exp 1 < 3 / D := by
      have : (3 : ℝ) ≤ 3 / D := (le_div_iff₀ hD₀).mpr (by linarith)
      linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr h3
  have hlogv_pos : 0 < Real.log v := Real.log_pos hv_gt1
  have hlog_uv : Real.log (2 * (n : ℝ) / (ε * D)) ≤ u + v := by
    have hmul_le : 2 * (n : ℝ) / (ε * D) ≤ (2 * (n : ℝ) / ε) * (3 / D) := by
      rw [show (2 * (n : ℝ) / ε) * (3 / D) = 6 * (n : ℝ) / (ε * D) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact (Real.log_le_log (by positivity) hmul_le).trans_eq
      (Real.log_mul (by positivity) (by positivity))
  have huv_prod : u + v ≤ 3 * u * v := by
    have h1 : u ≤ u * v := le_mul_of_one_le_right (by linarith) hv_gt1.le
    have h2 : v ≤ 2 * u * v := by
      have : 1 ≤ 2 * u := by linarith
      calc v = 1 * v := (one_mul v).symm
        _ ≤ (2 * u) * v := mul_le_mul_of_nonneg_right this (by linarith)
        _ = 2 * u * v := by ring
    linarith
  have hpos_inner : 0 < Real.log (2 * (n : ℝ) / (ε * D)) := by
    have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) / (ε * D) := by
      rw [le_div_iff₀ (by positivity)]
      have : ε * D ≤ 1 := by nlinarith
      nlinarith
    exact lt_of_lt_of_le (by norm_num) (log_two_ge_half.trans (Real.log_le_log (by norm_num) h2))
  have hlog_log : Real.log (Real.log (2 * (n : ℝ) / (ε * D))) ≤ 5 * u + Real.log v := by
    have hle1 : Real.log (Real.log (2 * (n : ℝ) / (ε * D))) ≤ Real.log (3 * u * v) :=
      Real.log_le_log hpos_inner (hlog_uv.trans huv_prod)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by linarith)]
      at hle1
    have hlog3 : Real.log 3 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : (27 / 10 : ℝ) ≤ Real.exp 1 :=
        le_of_lt (lt_of_le_of_lt (by norm_num) Real.exp_one_gt_d9)
      have hpow : (3 : ℝ) ≤ (27 / 10 : ℝ) ^ 2 := by norm_num
      have hexp2 : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      exact hpow.trans ((pow_le_pow_left₀ (by norm_num) he 2).trans_eq hexp2)
    have hlogu : Real.log u ≤ u :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    linarith
  have hlog200k : Real.log 200000 ≤ 13 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he : (27 / 10 : ℝ) ≤ Real.exp 1 :=
      le_of_lt (lt_of_le_of_lt (by norm_num) Real.exp_one_gt_d9)
    have hpow : (200000 : ℝ) ≤ (27 / 10 : ℝ) ^ 13 := by norm_num
    have hexp13 : (Real.exp 1) ^ 13 = Real.exp 13 := by rw [← Real.exp_nat_mul]; norm_num
    exact hpow.trans ((pow_le_pow_left₀ (by norm_num) he 13).trans_eq hexp13)
  have hlog_neps : Real.log ((n : ℝ) / ε) ≤ u :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hε₀.le)
  have hlogM_le : Real.log M ≤
      Real.log 200000 + Real.log ((n : ℝ) / ε) +
        Real.log (Real.log (2 * (n : ℝ) / (ε * D))) := by
    refine (Real.log_le_log (by linarith) hM_le).trans_eq ?_
    rw [Real.log_mul (by positivity) hpos_inner.ne', Real.log_mul (by norm_num) (by positivity)]
  linarith

private lemma log_2n_epsD_ge_half {n : ℕ} (hn : 1 ≤ n) {ε D : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hD₀ : 0 < D) (hD₁ : D ≤ 1) :
    (1 / 2 : ℝ) ≤ Real.log (2 * (n : ℝ) / (ε * D)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) / (ε * D) := by
    rw [le_div_iff₀ (by positivity)]
    have : ε * D ≤ 1 := by nlinarith
    nlinarith
  exact log_two_ge_half.trans (Real.log_le_log (by norm_num) h2)

private lemma n3_le_det_complexity {n : ℕ} (hn : 1 ≤ n) {ε D : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hD₀ : 0 < D) (hD₁ : D ≤ 1) :
    (n : ℝ) ^ 3 ≤ 8 * (((n : ℝ) ^ 3 / ε ^ 2) *
      (Real.log (2 * (n : ℝ) / (ε * D))) ^ 2 *
      (Real.log (2 * (n : ℝ) / ε) + Real.log (Real.log (3 / D)))) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hlog1 := log_2n_epsD_ge_half hn hε₀ hε₁ hD₀ hD₁
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 * (n : ℝ) / ε) := by
    have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) / ε := by rw [le_div_iff₀ hε₀]; nlinarith
    exact log_two_ge_half.trans (Real.log_le_log (by norm_num) h2)
  have hv_gt1 : 1 < Real.log (3 / D) := by
    have h3 : Real.exp 1 < 3 / D := by
      have : (3 : ℝ) ≤ 3 / D := (le_div_iff₀ hD₀).mpr (by linarith)
      linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr h3
  have hlogv : 0 < Real.log (Real.log (3 / D)) := Real.log_pos hv_gt1
  have hinv_eps2 : (1 : ℝ) ≤ 1 / ε ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hε₀)]; nlinarith
  have hsq : (1 / 4 : ℝ) ≤ (Real.log (2 * (n : ℝ) / (ε * D))) ^ 2 := by nlinarith
  have hsum : (1 / 2 : ℝ) ≤ Real.log (2 * (n : ℝ) / ε) + Real.log (Real.log (3 / D)) := by linarith
  have hn3_nn : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
  calc (n : ℝ) ^ 3 = (n : ℝ) ^ 3 * 1 := (mul_one _).symm
    _ ≤ (n : ℝ) ^ 3 * (1 / ε ^ 2) := mul_le_mul_of_nonneg_left hinv_eps2 hn3_nn
    _ = ((n : ℝ) ^ 3 / ε ^ 2) * (8 * (1 / 4) * (1 / 2)) := by ring
    _ ≤ ((n : ℝ) ^ 3 / ε ^ 2) *
          (8 * (Real.log (2 * (n : ℝ) / (ε * D))) ^ 2 *
            (Real.log (2 * (n : ℝ) / ε) + Real.log (Real.log (3 / D)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : (1 / 4 : ℝ) * (1 / 2) ≤ (Real.log (2 * (n : ℝ) / (ε * D))) ^ 2 *
            (Real.log (2 * (n : ℝ) / ε) + Real.log (Real.log (3 / D))) :=
          mul_le_mul hsq hsum (by positivity) (by positivity)
        linarith
    _ = 8 * (((n : ℝ) ^ 3 / ε ^ 2) * (Real.log (2 * (n : ℝ) / (ε * D))) ^ 2 *
          (Real.log (2 * (n : ℝ) / ε) + Real.log (Real.log (3 / D)))) := by ring

/-- Complete Real-RAM specification of `multGaussianTVDetProg` (`\label{thm-gauss-det}`,
`ms.tex:216–222`): for any positive-semidefinite `(S₁, S₂)` and `0 < ε < 1`, the program is
deterministic, executes at most two symmetric diagonalizations of size at most `n`, returns a
`(1 ± ε)` multiplicative approximation to `probTVDist (N(μ₁, S₁)) (N(μ₂, S₂))`, uses at most
`55 * (n + 1)^3` operations when `D = 0`, and uses
`O((n^3 / ε^2) log^2(n / (ε D)) (log(n / ε) + log log(3 / D)) + (n^2 / ε) log^3(n / (ε D)))`
arithmetic operations when `1 ≤ n` and `0 < D`. -/
theorem multGaussianTVDetProg_spec {n : ℕ} (μ₁ μ₂ : Fin n → ℝ)
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    let D := probTVDist (multivariateGaussian (WithLp.toLp 2 μ₁) S₁)
      (multivariateGaussian (WithLp.toLp 2 μ₂) S₂)
    let prog := multGaussianTVDetProg μ₁ μ₂ S₁ S₂ ε
    prog.IsDeterministic ∧
    prog.diagSizes.length ≤ 2 ∧
    (∀ s ∈ prog.diagSizes, s ≤ n) ∧
    IsMultGaussianTVApprox μ₁ μ₂ S₁ S₂ ε prog.runDet ∧
    (D = 0 → prog.arithCost ≤ 55 * (n + 1) ^ 3) ∧
    (1 ≤ n → 0 < D → (prog.arithCost : ℝ) ≤ 10 ^ 16 *
      (((n : ℝ) ^ 3 / ε ^ 2) * (Real.log (2 * (n : ℝ) / (ε * D))) ^ 2 *
          (Real.log (2 * (n : ℝ) / ε) + Real.log (Real.log (3 / D))) +
        ((n : ℝ) ^ 2 / ε) * (Real.log (2 * (n : ℝ) / (ε * D))) ^ 3)) := by
  intro D prog
  obtain ⟨hpref_det, hpref_len, hpref_mem, hpref_out⟩ :=
    multGaussianReductionPrefix_spec μ₁ μ₂ hS₁ hS₂ hε₀ hε₁
  set pref := multGaussianReductionPrefix μ₁ μ₂ S₁ S₂ ε
  cases hrun : pref.runDet with
  | exactVal v =>
      rw [hrun] at hpref_out
      obtain ⟨hv_eq, _, hdg_nil, hac_le⟩ := hpref_out
      have hdet : prog.IsDeterministic := by
        dsimp only [prog, multGaussianTVDetProg]
        exact isDeterministic_bind_of_det hpref_det (by rw [hrun]; exact trivial)
      have hdg : prog.diagSizes = [] := by
        dsimp only [prog, multGaussianTVDetProg]
        rw [diagSizes_bind_of_det hpref_det, hrun]; simpa using hdg_nil
      have hac : prog.arithCost ≤ 55 * (n + 1) ^ 3 := by
        dsimp only [prog, multGaussianTVDetProg]
        rw [arithCost_bind_of_det hpref_det, hrun, RealRAMProg.arithCost_pure, Nat.add_zero]
        exact hac_le
      have hr : prog.runDet = v := by
        dsimp only [prog, multGaussianTVDetProg]
        rw [RealRAMProg.runDet_bind hpref_det, hrun]; rfl
      have happrox : IsMultGaussianTVApprox μ₁ μ₂ S₁ S₂ ε prog.runDet := by
        rw [isMultGaussianTVApprox_iff, hr, hv_eq]
        have hDnn : 0 ≤ D := probTVDist_nonneg _ _
        constructor <;> nlinarith
      refine ⟨hdet, by rw [hdg]; simp, fun _ hs ↦ by rw [hdg] at hs; simp at hs, happrox,
        fun _ ↦ hac, fun hn hD₀ ↦ ?_⟩
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have h55_440 : (prog.arithCost : ℝ) ≤ 440 * (n : ℝ) ^ 3 := by
        have h1 : (prog.arithCost : ℝ) ≤ 55 * ((n : ℝ) + 1) ^ 3 := by exact_mod_cast hac
        have h2 : ((n : ℝ) + 1) ^ 3 ≤ (2 * (n : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 3
        linarith [show 55 * (2 * (n : ℝ)) ^ 3 = 440 * (n : ℝ) ^ 3 by ring]
      have hn3_bd : (n : ℝ) ^ 3 ≤ 8 * (((n : ℝ) ^ 3 / ε ^ 2) *
          (Real.log (2 * (n : ℝ) / (ε * D))) ^ 2 *
          (Real.log (2 * (n : ℝ) / ε) + Real.log (Real.log (3 / D)))) :=
        n3_le_det_complexity hn hε₀ hε₁ hD₀ (probTVDist_le_one _ _)
      have hlog_nn : 0 ≤ ((n : ℝ) ^ 2 / ε) * (Real.log (2 * (n : ℝ) / (ε * D))) ^ 3 := by
        have := log_2n_epsD_ge_half hn hε₀ hε₁ hD₀ (probTVDist_le_one _ _)
        positivity
      have hmul := mul_le_mul_of_nonneg_left hn3_bd (by norm_num : (0 : ℝ) ≤ 440)
      linarith
  | discreteProd r M p q =>
      rw [hrun] at hpref_out
      obtain ⟨hr1, hrn, hM1, hD₀, hM_le, hpref_ac, hp, hq, herr⟩ := hpref_out
      have hε2_0 : 0 < ε / 2 := by positivity
      have hε2_1 : ε / 2 < 1 := by linarith
      obtain ⟨hdet_tail, hdg_tail, happrox_tail, _, h0_nm, _, hcost_tail⟩ :=
        disProdTVDetProg_spec hp hq hε2_0 hε2_1
      have hdet : prog.IsDeterministic := by
        dsimp only [prog, multGaussianTVDetProg]
        exact isDeterministic_bind_of_det hpref_det (by rw [hrun]; exact hdet_tail)
      have hdg_eq : prog.diagSizes = pref.diagSizes := by
        dsimp only [prog, multGaussianTVDetProg]
        rw [diagSizes_bind_of_det hpref_det, hrun]; simp [hdg_tail]
      have hr_prog : prog.runDet = (disProdTVDetProg p q (ε / 2)).runDet := by
        dsimp only [prog, multGaussianTVDetProg]
        rw [RealRAMProg.runDet_bind hpref_det, hrun]
      have happrox : IsMultGaussianTVApprox μ₁ μ₂ S₁ S₂ ε prog.runDet := by
        rw [isMultGaussianTVApprox_iff, hr_prog]
        rw [isDisProdTVApprox_iff] at happrox_tail
        exact mul_rel_approx_three (probTVDist_nonneg _ _) hε₀ hε₁ herr happrox_tail
      refine ⟨hdet, hdg_eq ▸ hpref_len, fun s hs ↦ hpref_mem s (hdg_eq ▸ hs), happrox,
        fun hD0 ↦ False.elim (hD₀.ne' hD0), fun hn _ ↦ ?_⟩
      set P := fun i ↦ (hp i).toPMF
      set Q := fun i ↦ (hq i).toPMF
      set D_disc := probTVDist (discreteProdMeasure P) (discreteProdMeasure Q)
      change |D_disc - D| ≤ (ε / 3) * D at herr
      have hD_disc_ge : (2 / 3 : ℝ) * D ≤ D_disc := by
        have h1 : (1 - ε / 3) * D ≤ D_disc := by linarith [(abs_le.mp herr).1]
        have h2 : (2 / 3 : ℝ) * D ≤ (1 - ε / 3) * D := by nlinarith [hD₀]
        linarith
      have hD_disc_pos : 0 < D_disc := by nlinarith [hD₀, hD_disc_ge]
      have hD₁ : D ≤ 1 := probTVDist_le_one _ _
      have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * (n : ℝ) / (ε * D)) :=
        log_2n_epsD_ge_half hn hε₀ hε₁ hD₀ hD₁
      have hlog_ge_eps : (1 / 2 : ℝ) ≤ Real.log (2 * (n : ℝ) / ε) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) / ε := by rw [le_div_iff₀ hε₀]; nlinarith
        exact log_two_ge_half.trans (Real.log_le_log (by norm_num) h2)
      have hlogv_nn : 0 ≤ Real.log (Real.log (3 / D)) := by
        have h3 : Real.exp 1 < 3 / D := by
          have : (3 : ℝ) ≤ 3 / D := (le_div_iff₀ hD₀).mpr (by linarith)
          linarith [Real.exp_one_lt_d9]
        exact (Real.log_pos ((Real.lt_log_iff_exp_lt (by positivity)).mpr h3)).le
      have htail_real : ((disProdTVDetProg p q (ε / 2)).arithCost : ℝ) ≤
          6400000000000 * (((n : ℝ) ^ 3 / ε ^ 2) * (Real.log (2 * (n : ℝ) / (ε * D))) ^ 2 *
            (Real.log (2 * (n : ℝ) / ε) + Real.log (Real.log (3 / D)))) := by
        by_cases hM2 : 2 ≤ M
        · have hct := hcost_tail hr1 hM2 hD_disc_pos
          have hr_r : (r : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hrn
          have hlogM := log_M_bound_det hn hε₀ hε₁ hD₀ hD₁ (by exact_mod_cast hM1) hM_le
          have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
          have hlog_disc : Real.log ((r : ℝ) / ((ε / 2) * D_disc)) + 1 ≤
              5 * Real.log (2 * (n : ℝ) / (ε * D)) := by
            have harg_le : (r : ℝ) / ((ε / 2) * D_disc) ≤ 3 * (n : ℝ) / (ε * D) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have h1 : (r : ℝ) * (ε * D) ≤ (n : ℝ) * (ε * D) :=
                mul_le_mul_of_nonneg_right hr_r (by positivity)
              have h2 : (n : ℝ) * (ε * D) ≤ 3 * (n : ℝ) * ((ε / 2) * D_disc) := by
                have := hD_disc_ge
                nlinarith [show (0 : ℝ) ≤ (n : ℝ) * ε by positivity]
              exact h1.trans h2
            have hlog3 : Real.log (3 * (n : ℝ) / (ε * D)) ≤
                Real.log (2 * (n : ℝ) / (ε * D)) + 1 := by
              have hdiv : 3 * (n : ℝ) / (ε * D) = (3 / 2 : ℝ) * (2 * (n : ℝ) / (ε * D)) := by ring
              rw [hdiv, Real.log_mul (by norm_num) (by positivity)]
              have : Real.log (3 / 2 : ℝ) ≤ 1 :=
                (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
              linarith
            have h1 := Real.log_le_log (by positivity) harg_le
            linarith
          have hfac1 : (M : ℝ) * (r : ℝ) ^ 2 / (ε / 2) ≤
              400000 * ((n : ℝ) ^ 3 / ε ^ 2) * Real.log (2 * (n : ℝ) / (ε * D)) := by
            have hr2_le : (r : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
            calc (M : ℝ) * (r : ℝ) ^ 2 / (ε / 2)
                ≤ (200000 * ((n : ℝ) / ε) * Real.log (2 * (n : ℝ) / (ε * D))) * (n : ℝ) ^ 2 /
                    (ε / 2) := by gcongr
              _ = 400000 * ((n : ℝ) ^ 3 / ε ^ 2) * Real.log (2 * (n : ℝ) / (ε * D)) := by ring
          have hlog_disc_nn : 0 ≤ Real.log ((r : ℝ) / ((ε / 2) * D_disc)) + 1 := by
            have : (1 : ℝ) ≤ (r : ℝ) / ((ε / 2) * D_disc) := by
              rw [one_le_div (by positivity)]
              have hr1_r : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
              have hDd1 : D_disc ≤ 1 := probTVDist_le_one _ _
              nlinarith
            linarith [Real.log_nonneg this]
          have hmul1 : 100000 * ((M : ℝ) * (r : ℝ) ^ 2 / (ε / 2)) * Real.log (M : ℝ) ≤
              100000 * (400000 * ((n : ℝ) ^ 3 / ε ^ 2) * Real.log (2 * (n : ℝ) / (ε * D))) *
                (32 * (Real.log (2 * (n : ℝ) / ε) + Real.log (Real.log (3 / D)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfac1 (by norm_num)) hlogM hlogM_nn
              (by positivity)
          have hmul2 := mul_le_mul hmul1 hlog_disc hlog_disc_nn (by positivity)
          refine hct.trans (hmul2.trans_eq ?_)
          ring
        · have hM1' : M ≤ 1 := by omega
          have h0 := h0_nm (Or.inr hM1')
          rw [h0, Nat.cast_zero]
          positivity
      have hac_split : (prog.arithCost : ℝ) =
          (pref.arithCost : ℝ) + ((disProdTVDetProg p q (ε / 2)).arithCost : ℝ) := by
        dsimp only [prog, multGaussianTVDetProg]
        rw [arithCost_bind_of_det hpref_det, hrun]; push_cast; rfl
      change (pref.arithCost : ℝ) ≤ 552 * (n : ℝ) ^ 3 +
        10 ^ 16 * ((n : ℝ) ^ 2 / ε) * (Real.log (2 * (n : ℝ) / (ε * D))) ^ 3 at hpref_ac
      have hn3_bd : (n : ℝ) ^ 3 ≤ 8 * (((n : ℝ) ^ 3 / ε ^ 2) *
          (Real.log (2 * (n : ℝ) / (ε * D))) ^ 2 *
          (Real.log (2 * (n : ℝ) / ε) + Real.log (Real.log (3 / D)))) :=
        n3_le_det_complexity hn hε₀ hε₁ hD₀ hD₁
      have hterm1_nn : 0 ≤ ((n : ℝ) ^ 3 / ε ^ 2) * (Real.log (2 * (n : ℝ) / (ε * D))) ^ 2 *
          (Real.log (2 * (n : ℝ) / ε) + Real.log (Real.log (3 / D))) := by positivity
      linarith

/-- Randomized Real-RAM algorithm solving `\multnormtv{}` with probability at least `1 - δ`
(`\label{thm-gauss-rand}`, `ms.tex:224–231`). -/
def multGaussianTVRandProg {n : ℕ} (μ₁ μ₂ : Fin n → ℝ)
    (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ) (ε δ : ℝ) : RealRAMProg ℝ :=
  (multGaussianReductionPrefix μ₁ μ₂ S₁ S₂ ε).bind fun
    | .exactVal v => .pure v
    | .discreteProd _ _ p q => disProdTVRandProg p q (ε / 2) δ

private lemma n3_le_rand_complexity {n : ℕ} (hn : 1 ≤ n) {ε D δ : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hD₀ : 0 < D) (hD₁ : D ≤ 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) :
    (n : ℝ) ^ 3 ≤ 4 * (((n : ℝ) ^ 3 / ε ^ 3) *
      Real.log (2 * (n : ℝ) / (ε * D)) * Real.log (1 / δ)) := by
  have hlogD := log_2n_epsD_ge_half hn hε₀ hε₁ hD₀ hD₁
  have hlogδ : (1 / 2 : ℝ) ≤ Real.log (1 / δ) := by
    have h2 : (2 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ₀).mpr (by linarith)
    exact log_two_ge_half.trans (Real.log_le_log (by norm_num) h2)
  have hinv_eps3 : (1 : ℝ) ≤ 1 / ε ^ 3 := by
    rw [one_le_div (pow_pos hε₀ 3)]
    exact pow_le_one₀ hε₀.le hε₁.le
  have hprod : (1 / 4 : ℝ) ≤ Real.log (2 * (n : ℝ) / (ε * D)) * Real.log (1 / δ) := by
    have := mul_le_mul hlogD hlogδ (by norm_num) (by linarith)
    linarith
  have hn3_nn : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
  calc (n : ℝ) ^ 3 = (n : ℝ) ^ 3 * 1 := (mul_one _).symm
    _ ≤ (n : ℝ) ^ 3 * (1 / ε ^ 3) := mul_le_mul_of_nonneg_left hinv_eps3 hn3_nn
    _ = ((n : ℝ) ^ 3 / ε ^ 3) * (4 * (1 / 4)) := by ring
    _ ≤ ((n : ℝ) ^ 3 / ε ^ 3) *
          (4 * (Real.log (2 * (n : ℝ) / (ε * D)) * Real.log (1 / δ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (by norm_num)) (by positivity)
    _ = 4 * (((n : ℝ) ^ 3 / ε ^ 3) *
          Real.log (2 * (n : ℝ) / (ε * D)) * Real.log (1 / δ)) := by ring

/-- Complete Real-RAM specification of `multGaussianTVRandProg` (`\label{thm-gauss-rand}`,
`ms.tex:224–231`): for positive-semidefinite `(S₁, S₂)`, `0 < ε < 1`, and `0 < δ ≤ 1 / 2`, the
program returns a `(1 ± ε)` multiplicative approximation with probability at least `1 - δ`,
executes at most two symmetric diagonalizations of size at most `n`, uses at most `55 * (n + 1)^3`
operations and `0` random bits when `D = 0`, and uses
`O((n^3 / ε^3) log(n / (ε D)) log(1 / δ) + (n^2 / ε) log^3(n / (ε D)))` arithmetic operations
and `O((n^3 / ε^3) log(n / (ε D)) log(1 / δ))` random bits when `1 ≤ n` and `0 < D`. -/
theorem multGaussianTVRandProg_spec {n : ℕ} (μ₁ μ₂ : Fin n → ℝ)
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    {ε δ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) :
    let D := probTVDist (multivariateGaussian (WithLp.toLp 2 μ₁) S₁)
      (multivariateGaussian (WithLp.toLp 2 μ₂) S₂)
    let prog := multGaussianTVRandProg μ₁ μ₂ S₁ S₂ ε δ
    1 - δ ≤ prog.prob (IsMultGaussianTVApprox μ₁ μ₂ S₁ S₂ ε) ∧
    prog.diagSizes.length ≤ 2 ∧
    (∀ s ∈ prog.diagSizes, s ≤ n) ∧
    (D = 0 → prog.arithCost ≤ 55 * (n + 1) ^ 3 ∧ prog.randomCost = 0) ∧
    (1 ≤ n → 0 < D →
      (prog.arithCost : ℝ) ≤ 10 ^ 16 *
        (((n : ℝ) ^ 3 / ε ^ 3) * Real.log (2 * (n : ℝ) / (ε * D)) * Real.log (1 / δ) +
          ((n : ℝ) ^ 2 / ε) * (Real.log (2 * (n : ℝ) / (ε * D))) ^ 3) ∧
      (prog.randomCost : ℝ) ≤ 10 ^ 10 *
        ((n : ℝ) ^ 3 / ε ^ 3) * Real.log (2 * (n : ℝ) / (ε * D)) * Real.log (1 / δ)) := by
  intro D prog
  obtain ⟨hpref_det, hpref_len, hpref_mem, hpref_out⟩ :=
    multGaussianReductionPrefix_spec μ₁ μ₂ hS₁ hS₂ hε₀ hε₁
  set pref := multGaussianReductionPrefix μ₁ μ₂ S₁ S₂ ε
  cases hrun : pref.runDet with
  | exactVal v =>
      rw [hrun] at hpref_out
      obtain ⟨hv_eq, _, hdg_nil, hac_le⟩ := hpref_out
      have hdg : prog.diagSizes = [] := by
        dsimp only [prog, multGaussianTVRandProg]
        rw [diagSizes_bind_of_det hpref_det, hrun]; simpa using hdg_nil
      have hac : prog.arithCost ≤ 55 * (n + 1) ^ 3 := by
        dsimp only [prog, multGaussianTVRandProg]
        rw [arithCost_bind_of_det hpref_det, hrun, RealRAMProg.arithCost_pure, Nat.add_zero]
        exact hac_le
      have hrc : prog.randomCost = 0 := by
        dsimp only [prog, multGaussianTVRandProg]
        rw [randomCost_bind_of_det hpref_det, hrun, RealRAMProg.randomCost_pure,
          randomCost_eq_zero_of_det hpref_det]
      have happrox_v : IsMultGaussianTVApprox μ₁ μ₂ S₁ S₂ ε v := by
        rw [isMultGaussianTVApprox_iff, hv_eq]
        have hDnn : 0 ≤ D := probTVDist_nonneg _ _
        constructor <;> nlinarith
      have hprob : 1 - δ ≤ prog.prob (IsMultGaussianTVApprox μ₁ μ₂ S₁ S₂ ε) := by
        dsimp only [prog, multGaussianTVRandProg]
        rw [prob_bind_of_det hpref_det, hrun]
        have hpure : (RealRAMProg.pure v).prob (IsMultGaussianTVApprox μ₁ μ₂ S₁ S₂ ε) = 1 :=
          ite_eq_left happrox_v
        linarith
      refine ⟨hprob, by rw [hdg]; simp, fun _ hs ↦ by rw [hdg] at hs; simp at hs,
        fun _ ↦ ⟨hac, hrc⟩, fun hn hD₀ ↦ ⟨?_, ?_⟩⟩
      · have h55_440 : (prog.arithCost : ℝ) ≤ 440 * (n : ℝ) ^ 3 := by
          have h1 : (prog.arithCost : ℝ) ≤ 55 * ((n : ℝ) + 1) ^ 3 := by exact_mod_cast hac
          have h2 : ((n : ℝ) + 1) ^ 3 ≤ (2 * (n : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (by positivity)
              (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith) 3
          linarith [show 55 * (2 * (n : ℝ)) ^ 3 = 440 * (n : ℝ) ^ 3 by ring]
        have hn3 : (n : ℝ) ^ 3 ≤ 4 * (((n : ℝ) ^ 3 / ε ^ 3) *
            Real.log (2 * (n : ℝ) / (ε * D)) * Real.log (1 / δ)) :=
          n3_le_rand_complexity hn hε₀ hε₁ hD₀ (probTVDist_le_one _ _) hδ₀ hδ₁
        have hlog_nn : 0 ≤ ((n : ℝ) ^ 2 / ε) * (Real.log (2 * (n : ℝ) / (ε * D))) ^ 3 := by
          have := log_2n_epsD_ge_half hn hε₀ hε₁ hD₀ (probTVDist_le_one _ _)
          positivity
        have hmul := mul_le_mul_of_nonneg_left hn3 (by norm_num : (0 : ℝ) ≤ 440)
        linarith
      · rw [show (prog.randomCost : ℝ) = 0 by exact_mod_cast hrc]
        have hlog_pos : 0 ≤ Real.log (2 * (n : ℝ) / (ε * D)) := by
          linarith [log_2n_epsD_ge_half hn hε₀ hε₁ hD₀ (probTVDist_le_one _ _)]
        have hlogδ : 0 ≤ Real.log (1 / δ) :=
          Real.log_nonneg ((one_le_div hδ₀).mpr (by linarith))
        positivity
  | discreteProd r M p q =>
      rw [hrun] at hpref_out
      obtain ⟨hr1, hrn, hM1, hD₀, hM_le, hpref_ac, hp, hq, herr⟩ := hpref_out
      have hε2_0 : 0 < ε / 2 := by positivity
      have hε2_1 : ε / 2 < 1 := by linarith
      obtain ⟨hprob_tail, hdg_tail, hac_tail, hrc_tail⟩ :=
        disProdTVRandProg_spec_real hp hq hε2_0 hε2_1 hδ₀ hδ₁
      have hdg_eq : prog.diagSizes = pref.diagSizes := by
        dsimp only [prog, multGaussianTVRandProg]
        rw [diagSizes_bind_of_det hpref_det, hrun]; simp [hdg_tail]
      have hprob : 1 - δ ≤ prog.prob (IsMultGaussianTVApprox μ₁ μ₂ S₁ S₂ ε) := by
        dsimp only [prog, multGaussianTVRandProg]
        rw [prob_bind_of_det hpref_det, hrun]
        refine hprob_tail.trans (RealRAMProg.prob_mono _ fun z hz ↦ ?_)
        rw [isDisProdTVApprox_iff] at hz
        rw [isMultGaussianTVApprox_iff]
        exact mul_rel_approx_three (probTVDist_nonneg _ _) hε₀ hε₁ herr hz
      refine ⟨hprob, hdg_eq ▸ hpref_len, fun s hs ↦ hpref_mem s (hdg_eq ▸ hs),
        fun hD0 ↦ False.elim (hD₀.ne' hD0), fun hn _ ↦ ?_⟩
      have hD₁ : D ≤ 1 := probTVDist_le_one _ _
      have hlogδ_nn : 0 ≤ Real.log (1 / δ) :=
        Real.log_nonneg ((one_le_div hδ₀).mpr (by linarith))
      have hlogD_ge := log_2n_epsD_ge_half hn hε₀ hε₁ hD₀ hD₁
      have hfac_Mr2 : (M : ℝ) * (r : ℝ) ^ 2 / (ε / 2) ^ 2 ≤
          800000 * ((n : ℝ) ^ 3 / ε ^ 3) * Real.log (2 * (n : ℝ) / (ε * D)) := by
        have hr_r : (r : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hrn
        have hr2_le : (r : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
        calc (M : ℝ) * (r : ℝ) ^ 2 / (ε / 2) ^ 2
            ≤ (200000 * ((n : ℝ) / ε) * Real.log (2 * (n : ℝ) / (ε * D))) * (n : ℝ) ^ 2 /
                (ε / 2) ^ 2 := by gcongr
          _ = 800000 * ((n : ℝ) ^ 3 / ε ^ 3) * Real.log (2 * (n : ℝ) / (ε * D)) := by ring
      have hac_split : (prog.arithCost : ℝ) =
          (pref.arithCost : ℝ) + ((disProdTVRandProg p q (ε / 2) δ).arithCost : ℝ) := by
        dsimp only [prog, multGaussianTVRandProg]
        rw [arithCost_bind_of_det hpref_det, hrun]; push_cast; rfl
      have hrc_split : (prog.randomCost : ℝ) =
          ((disProdTVRandProg p q (ε / 2) δ).randomCost : ℝ) := by
        dsimp only [prog, multGaussianTVRandProg]
        rw [randomCost_bind_of_det hpref_det, hrun, randomCost_eq_zero_of_det hpref_det, zero_add]
      have hac_tail' : ((disProdTVRandProg p q (ε / 2) δ).arithCost : ℝ) ≤
          144000000000 * ((n : ℝ) ^ 3 / ε ^ 3) * Real.log (2 * (n : ℝ) / (ε * D)) *
            Real.log (1 / δ) := by
        refine hac_tail.trans ?_
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfac_Mr2 (by norm_num : (0 : ℝ) ≤ 180000)) hlogδ_nn
        linarith
      have hrc_tail' : ((disProdTVRandProg p q (ε / 2) δ).randomCost : ℝ) ≤
          6720000000 * ((n : ℝ) ^ 3 / ε ^ 3) * Real.log (2 * (n : ℝ) / (ε * D)) *
            Real.log (1 / δ) := by
        refine hrc_tail.trans ?_
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfac_Mr2 (by norm_num : (0 : ℝ) ≤ 8400)) hlogδ_nn
        linarith
      change (pref.arithCost : ℝ) ≤ 552 * (n : ℝ) ^ 3 +
        10 ^ 16 * ((n : ℝ) ^ 2 / ε) * (Real.log (2 * (n : ℝ) / (ε * D))) ^ 3 at hpref_ac
      have hn3 : (n : ℝ) ^ 3 ≤ 4 * (((n : ℝ) ^ 3 / ε ^ 3) *
          Real.log (2 * (n : ℝ) / (ε * D)) * Real.log (1 / δ)) :=
        n3_le_rand_complexity hn hε₀ hε₁ hD₀ hD₁ hδ₀ hδ₁
      have hterm1_nn : 0 ≤ ((n : ℝ) ^ 3 / ε ^ 3) *
          Real.log (2 * (n : ℝ) / (ε * D)) * Real.log (1 / δ) := by positivity
      exact ⟨by linarith, by rw [hrc_split]; linarith⟩

end MainRealRAMTheorems

end Papers.arxiv_2503_11099
