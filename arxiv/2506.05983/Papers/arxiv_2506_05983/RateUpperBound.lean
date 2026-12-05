module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Capacity of
   MIMO Systems Aided by Microwave Linear Analog Computers (MiLACs)", arXiv:2506.05983 (v1),
   https://arxiv.org/abs/2506.05983v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Waterfilling
public import Papers.arxiv_2506_05983.SystemModel

import PaperLib.Analysis.Matrix.LogDetDivergence.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Mutual-Information Upper Bound and Water-Filling Relaxation for MiLAC-Aided MIMO

Formalizes Sections IV-B and IV-C of Matteo Nerini and Bruno Clerckx,
*Capacity of MIMO Systems Aided by Microwave Linear Analog Computers (MiLACs)*
(`arXiv:2506.05983v1`), under standard Lean axioms.

## Main declarations

- `mimoMutualInfoBound`, `achievableRate_le_mimoMutualInfoBound`:
  MIMO mutual-information upper bound $I(\mathbf{s}, \mathbf{y}) = \log_2 \det(\mathbf{I}_{N_R} +
  \frac{P_T}{\sigma^2} \mathbf{H}\mathbf{F}\mathbf{P}\mathbf{F}^H\mathbf{H}^H)$ and inequality
  $R \le I(\mathbf{s}, \mathbf{y})$ for arbitrary linear combiners $\mathbf{G}$.
- `hadamard_det_posSemidef_le`, `colNormSq_txPrecoderOfScattering_le`:
  Hadamard's determinant inequality for positive semidefinite complex matrices and column
  $\ell_2$-norm bound $\|[\boldsymbol{\Theta}_F]_{N_S + \mathcal{N}_T, s}\|^2 \le 1$ for
  unitary scattering matrices.
- `waterfillingPower`, `milacCapacity`, `existsUnique_waterfillingLevel`:
  guarded water-filling power allocation
  $p_s^\star = \max\{0, \mu - 4\sigma^2 / (P_T \lambda_s)\}$ for $\lambda_s > 0$ (and $0$
  otherwise), closed-form capacity expression $C$, and existence/uniqueness of the water level
  $\mu > 0$.
- `logDet_precoder_le_milacCapacity`, `relaxedObjective_le_milacCapacity`,
  `relaxedProblem_frobeniusOnly_counterexample`:
  global optimality of eigenmode beamforming with water-filling under power-weighted column-norm
  constraints, together with a concrete $2 \times 2$ counterexample showing that the Frobenius-only
  constraint $\|\bar{\mathbf{F}}\|_F^2 \le N_S$ in Eqs. (47)–(49)
  (`\label{eq:prob4-ini}`–`\label{eq:prob4-fin}`) admits strictly larger objective values.

## Source correspondence

Anchored to `main.tex` (`arXiv:2506.05983v1`):
- Section IV-B, Eqs. (42)–(46) (`\label{eq:prob3-ini}`–`\label{eq:prob3-fin}`):
  `mimoMutualInfoBound`, `achievableRate_le_mimoMutualInfoBound`.
- Section IV-C, Eqs. (47)–(52) (`\label{eq:prob4-ini}`–`\label{eq:prob4-fin}`):
  `colNormSq_txPrecoderOfScattering_le`,
  `waterfillingPower`, `milacCapacity`, `existsUnique_waterfillingLevel`,
  `logDet_precoder_le_milacCapacity`, `relaxedObjective_le_milacCapacity`.

## Implementation notes

Documents and repairs the relaxation constraint in Section IV-C, Eqs. (47)–(49) (`main.tex`,
lines 478–484): imposing only $\|\bar{\mathbf{F}}\|_F^2 \le N_S$ instead of the per-column unit
norm bound $\|[\bar{\mathbf{F}}]_{:,s}\|^2 \le 1$ from line 476 allows concentrating all power on a
single stream with $\|\bar{\mathbf{F}}\|_F^2 = N_S$ (`relaxedProblem_frobeniusOnly_counterexample`).
Also guards `waterfillingPower` to return `0` when $\lambda_s \le 0$.

## References

- Matteo Nerini and Bruno Clerckx, *Capacity of MIMO Systems Aided by Microwave Linear Analog
  Computers (MiLACs)*, `arXiv:2506.05983v1` (2025).
-/

public section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder MatrixOrder

namespace Papers.arxiv_2506_05983

section MutualInfoBound

/-- Gaussian MIMO mutual information upper bound
`I(s, y) = log₂ det (I_{N_R} + (P_T / σ²) H F P Fᴴ Hᴴ)`. -/
@[expose] noncomputable def mimoMutualInfoBound {N_R N_T N_S : ℕ}
    (H : Matrix (Fin N_R) (Fin N_T) ℂ) (F : Matrix (Fin N_T) (Fin N_S) ℂ)
    (p : Fin N_S → ℝ) (P_T σsq : ℝ) : ℝ :=
  Real.logb 2 (Matrix.det (1 + ((P_T / σsq : ℝ) : ℂ) •
    (H * F * Matrix.diagonal (fun s ↦ (p s : ℂ)) * Fᴴ * Hᴴ))).re

lemma mimoMutualInfoBound_def {N_R N_T N_S : ℕ} (H : Matrix (Fin N_R) (Fin N_T) ℂ)
    (F : Matrix (Fin N_T) (Fin N_S) ℂ) (p : Fin N_S → ℝ) (P_T σsq : ℝ) :
    mimoMutualInfoBound H F p P_T σsq = Real.logb 2 (Matrix.det (1 + ((P_T / σsq : ℝ) : ℂ) •
      (H * F * Matrix.diagonal (fun s ↦ (p s : ℂ)) * Fᴴ * Hᴴ))).re := rfl

private lemma re_star_mul_self (z : ℂ) : (star z * z).re = Complex.normSq z := by
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]

private noncomputable def streamVec {N_R N_T N_S : ℕ} (H : Matrix (Fin N_R) (Fin N_T) ℂ)
    (F : Matrix (Fin N_T) (Fin N_S) ℂ) (p : Fin N_S → ℝ) (P_T σsq : ℝ) (s : Fin N_S)
    (r : Fin N_R) : ℂ := ((Real.sqrt (P_T * p s / σsq) : ℝ) : ℂ) * (H * F) r s

private def rankOneMat {n : Type*} (a : n → ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ a i * star (a j)

private lemma rankOneMat_posSemidef {n : Type*} (a : n → ℂ) :
    (rankOneMat a).PosSemidef := by
  let A : Matrix n (Fin 1) ℂ := Matrix.of fun i _ ↦ a i
  rw [show rankOneMat a = A * Aᴴ by ext i j; simp [rankOneMat, A, Matrix.mul_apply]]
  exact Matrix.posSemidef_self_mul_conjTranspose A

private lemma quadForm_rankOneMat {n : Type*} [Fintype n] (u a : n → ℂ) :
    (star u ⬝ᵥ ((rankOneMat a) *ᵥ u)).re = Complex.normSq (star u ⬝ᵥ a) := by
  have hprod : star u ⬝ᵥ ((rankOneMat a) *ᵥ u) = (star u ⬝ᵥ a) * star (star u ⬝ᵥ a) := by
    simp only [dotProduct, Matrix.mulVec, rankOneMat, Matrix.of_apply, Pi.star_apply,
      star_sum, star_mul', star_star]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hprod, mul_comm, re_star_mul_self]

private noncomputable def partialCov {N_R N_T N_S : ℕ} (H : Matrix (Fin N_R) (Fin N_T) ℂ)
    (F : Matrix (Fin N_T) (Fin N_S) ℂ) (p : Fin N_S → ℝ) (P_T σsq : ℝ) (S : Finset (Fin N_S)) :
    Matrix (Fin N_R) (Fin N_R) ℂ := 1 + ∑ s ∈ S, rankOneMat (streamVec H F p P_T σsq s)

private lemma partialCov_posDef {N_R N_T N_S : ℕ} (H : Matrix (Fin N_R) (Fin N_T) ℂ)
    (F : Matrix (Fin N_T) (Fin N_S) ℂ) (p : Fin N_S → ℝ) (P_T σsq : ℝ) (S : Finset (Fin N_S)) :
    (partialCov H F p P_T σsq S).PosDef :=
  Matrix.PosDef.one.add_posSemidef (by
    induction S using Finset.induction_on with
    | empty => simp [Matrix.PosSemidef.zero]
    | @insert a s ha ih => rw [Finset.sum_insert ha]; exact (rankOneMat_posSemidef _).add ih)

private lemma partialCov_le_of_subset {N_R N_T N_S : ℕ} (H : Matrix (Fin N_R) (Fin N_T) ℂ)
    (F : Matrix (Fin N_T) (Fin N_S) ℂ) (p : Fin N_S → ℝ) (P_T σsq : ℝ) {S T : Finset (Fin N_S)}
    (hST : S ⊆ T) : partialCov H F p P_T σsq S ≤ partialCov H F p P_T σsq T := by
  rw [Matrix.le_iff, show partialCov H F p P_T σsq T - partialCov H F p P_T σsq S =
      ∑ s ∈ T \ S, rankOneMat (streamVec H F p P_T σsq s) by
    simp only [partialCov, add_sub_add_left_eq_sub]
    rw [← Finset.sum_sdiff hST, add_sub_cancel_right]]
  induction (T \ S) using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha]; exact (rankOneMat_posSemidef _).add ih

private lemma partialCov_univ_eq {N_R N_T N_S : ℕ} (H : Matrix (Fin N_R) (Fin N_T) ℂ)
    (F : Matrix (Fin N_T) (Fin N_S) ℂ) (p : Fin N_S → ℝ) {P_T σsq : ℝ}
    (hp : ∀ s : Fin N_S, 0 ≤ p s) (hPT : 0 ≤ P_T) (hσ : 0 < σsq) :
    partialCov H F p P_T σsq Finset.univ = 1 + ((P_T / σsq : ℝ) : ℂ) •
      (H * F * Matrix.diagonal (fun s ↦ (p s : ℂ)) * Fᴴ * Hᴴ) := by
  let S_half := Matrix.diagonal fun s : Fin N_S ↦ ((Real.sqrt (P_T * p s / σsq) : ℝ) : ℂ)
  let A : Matrix (Fin N_R) (Fin N_S) ℂ := (H * F) * S_half
  have hA_entry : ∀ r s, A r s = streamVec H F p P_T σsq s r := fun r s ↦ by
    simp only [A, S_half, Matrix.mul_apply, Matrix.diagonal_apply, streamVec]
    rw [Finset.sum_eq_single s]; · simp [mul_comm]
    · intro k _ hks; simp [hks]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hsum : ∑ s : Fin N_S, rankOneMat (streamVec H F p P_T σsq s) = A * Aᴴ := by
    ext r r'; simp [Matrix.sum_apply, rankOneMat, Matrix.mul_apply, hA_entry]
  have hSS : S_half * S_halfᴴ = ((P_T / σsq : ℝ) : ℂ) • Matrix.diagonal (fun s ↦ (p s : ℂ)) := by
    ext s t; by_cases hst : s = t
    · subst hst; simp only [S_half, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte, Pi.star_apply, Complex.star_def,
        Complex.conj_ofReal, smul_eq_mul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (div_nonneg (mul_nonneg hPT (hp s)) hσ.le)]; congr 1; ring
    · simp [S_half, hst]
  simp only [partialCov, hsum, A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc S_half, hSS]; simp only [Matrix.mul_smul, Matrix.smul_mul]

private lemma posDef_cauchySchwarz {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ}
    (hB : B.PosDef) (u a : n → ℂ) :
    Complex.normSq (star u ⬝ᵥ a) ≤ (star u ⬝ᵥ (B *ᵥ u)).re * (star a ⬝ᵥ (B⁻¹ *ᵥ a)).re := by
  have hBBinv : B *ᵥ (B⁻¹ *ᵥ a) = a := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B
      ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit), Matrix.one_mulVec]
  have hraw := hB.star_dotProduct_mulVec_mul_le u (B⁻¹ *ᵥ a)
  rw [hBBinv, show star (B⁻¹ *ᵥ a) ⬝ᵥ a = star a ⬝ᵥ (B⁻¹ *ᵥ a) by
    rw [Matrix.star_dotProduct]; exact hB.inv.isHermitian.star_dotProduct_mulVec_comm a a] at hraw
  have hre := (Complex.le_def.mp hraw).1
  have him : (star u ⬝ᵥ (B *ᵥ u)).im = 0 := hB.isHermitian.im_star_dotProduct_mulVec_self u
  rwa [re_star_mul_self, Complex.mul_re, him, zero_mul, sub_zero] at hre

private lemma det_partialCov_insert {N_R N_T N_S : ℕ} (H : Matrix (Fin N_R) (Fin N_T) ℂ)
    (F : Matrix (Fin N_T) (Fin N_S) ℂ) (p : Fin N_S → ℝ) (P_T σsq : ℝ) {S : Finset (Fin N_S)}
    {s : Fin N_S} (hs : s ∉ S) :
    (partialCov H F p P_T σsq (insert s S)).det = (partialCov H F p P_T σsq S).det * (1 +
      star (streamVec H F p P_T σsq s) ⬝ᵥ
        ((partialCov H F p P_T σsq S)⁻¹ *ᵥ streamVec H F p P_T σsq s)) := by
  let B := partialCov H F p P_T σsq S; let a := streamVec H F p P_T σsq s
  let X : Matrix (Fin N_R) (Fin 1) ℂ := Matrix.of fun r _ ↦ (B⁻¹ *ᵥ a) r
  let Y : Matrix (Fin 1) (Fin N_R) ℂ := Matrix.of fun _ r ↦ star (a r)
  have hBX : B * X = Matrix.of fun r _ ↦ a r := by
    rw [show B * X = Matrix.of fun r _ ↦ (B *ᵥ (B⁻¹ *ᵥ a)) r by
      ext i j; simp [X, Matrix.mul_apply, Matrix.mulVec, dotProduct], Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp
        (partialCov_posDef H F p P_T σsq S).isUnit), Matrix.one_mulVec]
  rw [show partialCov H F p P_T σsq (insert s S) = B + rankOneMat a by
    simp only [partialCov, B, a, Finset.sum_insert hs]; abel,
    show B + rankOneMat a = B * (1 + X * Y) by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hBX]; congr 1
      ext i j; simp [rankOneMat, Y, Matrix.mul_apply],
    Matrix.det_mul, Matrix.det_one_add_mul_comm]; congr 1
  simp [Matrix.det_unique, X, Y, Matrix.mul_apply, dotProduct, mul_comm, B, a]

/-- The achievable sum rate `R` treating inter-stream interference as noise is upper bounded by
the MIMO input-output mutual information `I(s, y)` for arbitrary linear combiners `G`. -/
theorem achievableRate_le_mimoMutualInfoBound {N_R N_T N_S : ℕ}
    (H : Matrix (Fin N_R) (Fin N_T) ℂ) (F : Matrix (Fin N_T) (Fin N_S) ℂ)
    (G : Matrix (Fin N_S) (Fin N_R) ℂ) (p : Fin N_S → ℝ) {P_T σsq : ℝ}
    (hp : ∀ s : Fin N_S, 0 ≤ p s) (hPT : 0 ≤ P_T) (hσ : 0 < σsq) :
    achievableRate H F G p P_T σsq ≤ mimoMutualInfoBound H F p P_T σsq := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hstep : ∀ S : Finset (Fin N_S),
      ∑ s ∈ S, Real.logb 2 (1 + (P_T * p s * Complex.normSq ((G * H * F) s s)) /
        (P_T * (∑ t ∈ Finset.univ.erase s, p t * Complex.normSq ((G * H * F) s t)) +
          (∑ r : Fin N_R, Complex.normSq (G s r)) * σsq)) ≤
        Real.logb 2 ((partialCov H F p P_T σsq S).det).re := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp [partialCov]
    | @insert s S' hs ih =>
      rw [Finset.sum_insert hs]
      let B := partialCov H F p P_T σsq S'; let a := streamVec H F p P_T σsq s
      have hB : B.PosDef := partialCov_posDef H F p P_T σsq S'
      have hB_det_pos : 0 < (B.det).re := PaperLib.Matrix.PosDef.re_det_pos hB
      have ha_quad_nonneg : 0 ≤ (star a ⬝ᵥ (B⁻¹ *ᵥ a)).re := by
        rcases eq_or_ne a 0 with ha0 | ha0; · simp [ha0]
        exact (hB.inv.re_dotProduct_pos ha0).le
      let u : Fin N_R → ℂ := fun r ↦ star (G s r)
      have hu_norm : (star u ⬝ᵥ u).re = ∑ r : Fin N_R, Complex.normSq (G s r) := by
        simp only [u, dotProduct, Pi.star_apply, Complex.re_sum, Complex.mul_re,
          Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
        exact Finset.sum_congr rfl fun r _ ↦ by simp [Complex.normSq_apply]
      have hu_stream : ∀ t : Fin N_S, Complex.normSq (star u ⬝ᵥ streamVec H F p P_T σsq t) =
          (P_T * p t / σsq) * Complex.normSq ((G * H * F) s t) := fun t ↦ by
        rw [show star u ⬝ᵥ streamVec H F p P_T σsq t =
            ((Real.sqrt (P_T * p t / σsq) : ℝ) : ℂ) * (G * H * F) s t by
          simp only [u, dotProduct, Pi.star_apply, star_star, streamVec, Matrix.mul_apply,
            Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
          Complex.normSq_mul, Complex.normSq_ofReal,
          Real.mul_self_sqrt (div_nonneg (mul_nonneg hPT (hp t)) hσ.le)]
      have hcov_erase : (star u ⬝ᵥ ((partialCov H F p P_T σsq (Finset.univ.erase s)) *ᵥ u)).re =
          (P_T * (∑ t ∈ Finset.univ.erase s, p t * Complex.normSq ((G * H * F) s t)) +
            (∑ r : Fin N_R, Complex.normSq (G s r)) * σsq) / σsq := by
        simp only [partialCov, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add,
          Matrix.sum_mulVec, dotProduct_sum, Complex.add_re, Complex.re_sum,
          quadForm_rankOneMat, hu_stream, hu_norm]
        rw [show ∑ t ∈ Finset.univ.erase s, P_T * p t / σsq * Complex.normSq ((G * H * F) s t) =
            (P_T * (∑ t ∈ Finset.univ.erase s, p t * Complex.normSq ((G * H * F) s t))) / σsq by
          rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        field_simp [hσ.ne']; ring
      have hB_le_erase : (star u ⬝ᵥ (B *ᵥ u)).re ≤
          (star u ⬝ᵥ ((partialCov H F p P_T σsq (Finset.univ.erase s)) *ᵥ u)).re := by
        have hpsd := Matrix.le_iff.mp (partialCov_le_of_subset H F p P_T σsq
          (Finset.subset_erase.2 ⟨Finset.subset_univ S', hs⟩))
        have h0 := (Complex.le_def.mp (hpsd.dotProduct_mulVec_nonneg u)).1
        simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.zero_re, Complex.sub_re] at h0
        linarith
      have hcs := posDef_cauchySchwarz hB u a
      have hsinr_le : (P_T * p s * Complex.normSq ((G * H * F) s s)) /
          (P_T * (∑ t ∈ Finset.univ.erase s, p t * Complex.normSq ((G * H * F) s t)) +
            (∑ r : Fin N_R, Complex.normSq (G s r)) * σsq) ≤ (star a ⬝ᵥ (B⁻¹ *ᵥ a)).re := by
        rw [show (P_T * p s * Complex.normSq ((G * H * F) s s)) /
            (P_T * (∑ t ∈ Finset.univ.erase s, p t * Complex.normSq ((G * H * F) s t)) +
              (∑ r : Fin N_R, Complex.normSq (G s r)) * σsq) =
            Complex.normSq (star u ⬝ᵥ a) /
              (star u ⬝ᵥ ((partialCov H F p P_T σsq (Finset.univ.erase s)) *ᵥ u)).re by
          rw [hcov_erase, hu_stream s, show P_T * p s / σsq * Complex.normSq ((G * H * F) s s) =
            (P_T * p s * Complex.normSq ((G * H * F) s s)) / σsq by ring,
            div_div_div_cancel_right₀ hσ.ne']]
        rcases eq_or_ne u 0 with hu0 | hu_ne; · simp [hu0, ha_quad_nonneg]
        have hden_pos : 0 < (star u ⬝ᵥ (B *ᵥ u)).re := hB.re_dotProduct_pos hu_ne
        exact (div_le_div_of_nonneg_left (Complex.normSq_nonneg _) hden_pos hB_le_erase).trans
          ((div_le_iff₀ hden_pos).mpr (by linarith))
      have hdet_ins : ((partialCov H F p P_T σsq (insert s S')).det).re =
          (B.det).re * (1 + (star a ⬝ᵥ (B⁻¹ *ᵥ a)).re) := by
        rw [det_partialCov_insert H F p P_T σsq hs,
          PaperLib.Matrix.PosDef.det_eq_ofReal_re hB]
        simp [B, a, Complex.mul_re]
      have hnonneg_sinr : 0 ≤ (P_T * p s * Complex.normSq ((G * H * F) s s)) /
          (P_T * (∑ t ∈ Finset.univ.erase s, p t * Complex.normSq ((G * H * F) s t)) +
            (∑ r : Fin N_R, Complex.normSq (G s r)) * σsq) :=
        div_nonneg (mul_nonneg (mul_nonneg hPT (hp s)) (Complex.normSq_nonneg _))
          (add_nonneg (mul_nonneg hPT (Finset.sum_nonneg fun t _ ↦
            mul_nonneg (hp t) (Complex.normSq_nonneg _)))
            (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) hσ.le))
      have hlog_step : Real.logb 2 (1 + (P_T * p s * Complex.normSq ((G * H * F) s s)) /
          (P_T * (∑ t ∈ Finset.univ.erase s, p t * Complex.normSq ((G * H * F) s t)) +
            (∑ r : Fin N_R, Complex.normSq (G s r)) * σsq)) ≤
          Real.logb 2 (1 + (star a ⬝ᵥ (B⁻¹ *ᵥ a)).re) := by
        rw [Real.logb, Real.logb]
        exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith)) hlog2_pos.le
      have hlog_prod : Real.logb 2 ((partialCov H F p P_T σsq (insert s S')).det).re =
          Real.logb 2 (1 + (star a ⬝ᵥ (B⁻¹ *ᵥ a)).re) + Real.logb 2 (B.det).re := by
        rw [hdet_ins, Real.logb, Real.logb, Real.logb, Real.log_mul hB_det_pos.ne' (by linarith)]
        ring
      linarith
  have hdet_mono : (partialCov H F p P_T σsq Finset.univ).det ≤
      (1 + ((P_T / σsq : ℝ) : ℂ) • (H * F * Matrix.diagonal (fun s ↦ (p s : ℂ)) * Fᴴ * Hᴴ)).det :=
    (partialCov_posDef H F p P_T σsq Finset.univ).posSemidef.det_le_det
      (partialCov_univ_eq H F p hp hPT hσ).le
  rw [mimoMutualInfoBound_def]; refine (hstep Finset.univ).trans ?_; rw [Real.logb, Real.logb]
  exact div_le_div_of_nonneg_right (Real.log_le_log
    (PaperLib.Matrix.PosDef.re_det_pos (partialCov_posDef H F p P_T σsq Finset.univ))
    (Complex.le_def.mp hdet_mono).1) hlog2_pos.le

end MutualInfoBound

section RelaxedWaterfilling

/-- Hadamard's determinant inequality for positive semidefinite complex matrices:
`det M ≤ ∏ s, M s s`, proved by induction from `Matrix.PosSemidef.det_fromBlocks_le`. -/
theorem hadamard_det_posSemidef_le : ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ},
    M.PosSemidef → M.det.re ≤ ∏ s : Fin n, (M s s).re
  | 0, _, _ => by simp
  | n + 1, M, hM => by
    let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := (Equiv.sumComm (Fin 1) (Fin n)).trans finSumFinEquiv
    let M' : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ := Matrix.of fun x y ↦ M (e x) (e y)
    have hM'_sub : M' = M.submatrix e e := rfl
    have hM'_psd : M'.PosSemidef := hM'_sub ▸ hM.submatrix e
    let A := M'.toBlocks₁₁; let B := M'.toBlocks₁₂; let D := M'.toBlocks₂₂
    have hM'_eq : M' = Matrix.fromBlocks A B Bᴴ D := by
      have h21 : M'.toBlocks₂₁ = Bᴴ := by
        ext j i; simpa [B, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.conjTranspose_apply] using
          (congr_fun (congr_fun hM'_psd.isHermitian (Sum.inr j)) (Sum.inl i)).symm
      simpa [A, B, D, h21] using (Matrix.fromBlocks_toBlocks M').symm
    have hD_psd : D.PosSemidef := hM'_psd.submatrix Sum.inr
    have hA_psd : A.PosSemidef := hM'_psd.submatrix Sum.inl
    have hblock : M'.det ≤ A.det * D.det := by
      rw [hM'_eq]; exact Matrix.PosSemidef.det_fromBlocks_le (hM'_eq ▸ hM'_psd)
    have hA_im : A.det.im = 0 := (Complex.nonneg_iff.mp hA_psd.det_nonneg).2.symm
    have hD_im : D.det.im = 0 := (Complex.nonneg_iff.mp hD_psd.det_nonneg).2.symm
    have hA_nonneg : 0 ≤ (A 0 0).re :=
      (Complex.nonneg_iff.mp (by simpa [Matrix.det_unique] using hA_psd.det_nonneg)).1
    have helast : e (Sum.inl 0) = Fin.last n := by
      ext; simp [e, finSumFinEquiv_apply_right, Fin.last]
    have hA00 : A 0 0 = M (Fin.last n) (Fin.last n) := by simp [A, M', Matrix.toBlocks₁₁, helast]
    have hre_le : M.det.re ≤ (M (Fin.last n) (Fin.last n)).re * D.det.re := by
      have h1 := (Complex.le_def.mp ((hM'_sub ▸ Matrix.det_submatrix_equiv_self e M) ▸ hblock)).1
      rw [Complex.mul_re, hA_im, hD_im, mul_zero, sub_zero, Matrix.det_unique A] at h1
      simpa [hA00] using h1
    have hprod_eq : ∏ s : Fin (n + 1), (M s s).re =
        (M (Fin.last n) (Fin.last n)).re * ∏ j : Fin n, (D j j).re := by
      rw [Fin.prod_univ_castSucc, mul_comm]
      refine congr_arg ((M (Fin.last n) (Fin.last n)).re * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
      have hej : e (Sum.inr j) = j.castSucc := by ext; simp [e, finSumFinEquiv_apply_left]
      simp [D, M', Matrix.toBlocks₂₂, hej]
    rw [hprod_eq]
    exact hre_le.trans (mul_le_mul_of_nonneg_left
      (hadamard_det_posSemidef_le hD_psd) (hA00 ▸ hA_nonneg))

/-- For any unitary scattering matrix `ΘF ∈ U(N_S + N_T)`, every column of `Fbar := ΘF.toBlocks₂₁`
has squared Euclidean norm at most `1`, hence `‖Fbar‖_F² ≤ N_S` and
`∑ i, ∑ s, p s * |Fbar i s|² ≤ ∑ s, p s` for nonnegative `p`. -/
theorem colNormSq_txPrecoderOfScattering_le {N_S N_T : ℕ}
    {ΘF : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ}
    (hΘF : ΘF ∈ Matrix.unitaryGroup (Fin N_S ⊕ Fin N_T) ℂ) :
    let Fbar : Matrix (Fin N_T) (Fin N_S) ℂ := ΘF.toBlocks₂₁
    (∀ s : Fin N_S, ∑ i : Fin N_T, Complex.normSq (Fbar i s) ≤ 1) ∧
      (∑ i : Fin N_T, ∑ s : Fin N_S, Complex.normSq (Fbar i s) ≤ (N_S : ℝ)) ∧
      (∀ p : Fin N_S → ℝ, (∀ s : Fin N_S, 0 ≤ p s) →
        ∑ i : Fin N_T, ∑ s : Fin N_S, p s * Complex.normSq (Fbar i s) ≤ ∑ s : Fin N_S, p s) := by
  intro Fbar
  have hunit : ΘFᴴ * ΘF = 1 := (Matrix.mem_unitaryGroup_iff').mp hΘF
  have hcol : ∀ s : Fin N_S, ∑ i : Fin N_T, Complex.normSq (Fbar i s) ≤ 1 := fun s ↦ by
    have hentry := congr_arg Complex.re (congr_fun (congr_fun hunit (Sum.inl s)) (Sum.inl s))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
      Complex.one_re, Fintype.sum_sum_type, Complex.add_re, Complex.re_sum,
      re_star_mul_self] at hentry
    have h0 : 0 ≤ ∑ s' : Fin N_S, Complex.normSq (ΘF (Sum.inl s') (Sum.inl s)) :=
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
    simpa [Fbar, Matrix.toBlocks₂₁] using
      (by linarith : ∑ i : Fin N_T, Complex.normSq (ΘF (Sum.inr i) (Sum.inl s)) ≤ 1)
  refine ⟨hcol, ?_, fun p hp ↦ ?_⟩
  · rw [Finset.sum_comm]; exact (Finset.sum_le_sum fun s _ ↦ hcol s).trans_eq (by simp)
  · rw [Finset.sum_comm]; refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (hp s) (hcol s)

/-- Water-filling power allocation `p_s⋆ = max {0, μ - 4 σ² / (P_T λ_s)}` for `λ_s > 0`,
and `0` when `λ_s ≤ 0` (dead eigenmode). -/
@[expose] noncomputable def waterfillingPower (N_S : ℕ) (lam : Fin N_S → ℝ) (P_T σsq μ : ℝ)
    (s : Fin N_S) : ℝ :=
  if 0 < lam s then max 0 (μ - 4 * σsq / (P_T * lam s)) else 0

lemma waterfillingPower_def (N_S : ℕ) (lam : Fin N_S → ℝ) (P_T σsq μ : ℝ) :
    waterfillingPower N_S lam P_T σsq μ =
      fun s ↦ if 0 < lam s then max 0 (μ - 4 * σsq / (P_T * lam s)) else 0 := rfl

@[simp]
lemma waterfillingPower_apply (N_S : ℕ) (lam : Fin N_S → ℝ) (P_T σsq μ : ℝ) (s : Fin N_S) :
    waterfillingPower N_S lam P_T σsq μ s =
      if 0 < lam s then max 0 (μ - 4 * σsq / (P_T * lam s)) else 0 := rfl

lemma waterfillingPower_apply_of_pos {N_S : ℕ} {lam : Fin N_S → ℝ} {P_T σsq μ : ℝ} {s : Fin N_S}
    (hlam : 0 < lam s) :
    waterfillingPower N_S lam P_T σsq μ s = max 0 (μ - 4 * σsq / (P_T * lam s)) := by
  simp [waterfillingPower_apply, hlam]

lemma waterfillingPower_nonneg (N_S : ℕ) (lam : Fin N_S → ℝ) (P_T σsq μ : ℝ) (s : Fin N_S) :
    0 ≤ waterfillingPower N_S lam P_T σsq μ s := by
  rw [waterfillingPower_apply]
  split_ifs
  · exact le_max_left 0 _
  · exact le_rfl

example : waterfillingPower 2 ![1, 0] 4 1 2 = ![1, 0] := by
  ext s
  fin_cases s <;> simp [waterfillingPower_apply]; norm_num

/-- MiLAC MIMO capacity expression `C = ∑_{s=1}^{N_S} log₂ (1 + P_T p_s⋆ λ_s / (4 σ²))`. -/
@[expose] noncomputable def milacCapacity (N_S : ℕ) (lam : Fin N_S → ℝ) (pStar : Fin N_S → ℝ)
    (P_T σsq : ℝ) : ℝ := ∑ s : Fin N_S, Real.logb 2 (1 + P_T * pStar s * lam s / (4 * σsq))

lemma milacCapacity_def (N_S : ℕ) (lam : Fin N_S → ℝ) (pStar : Fin N_S → ℝ) (P_T σsq : ℝ) :
    milacCapacity N_S lam pStar P_T σsq =
      ∑ s : Fin N_S, Real.logb 2 (1 + P_T * pStar s * lam s / (4 * σsq)) := rfl

/-- Existence and uniqueness of a positive water level `μ > 0` satisfying the unit power
constraint `∑ s, waterfillingPower N_S lam P_T σsq μ s = 1`. -/
theorem existsUnique_waterfillingLevel {N_S : ℕ} (hNS : 0 < N_S) {lam : Fin N_S → ℝ} {P_T σsq : ℝ}
    (hPT : 0 < P_T) (hσ : 0 < σsq) (hlam_pos : ∀ s : Fin N_S, 0 < lam s) :
    ∃! μ : ℝ, 0 < μ ∧ IsPowerAllocation (waterfillingPower N_S lam P_T σsq μ) := by
  let tot : ℝ → ℝ := fun μ ↦ ∑ s : Fin N_S, waterfillingPower N_S lam P_T σsq μ s
  have hcontOn : ContinuousOn tot (Set.univ : Set ℝ) := by
    simp_rw [tot, waterfillingPower_apply_of_pos (hlam_pos _)]
    exact continuousOn_finsetSum Finset.univ
      fun _ _ ↦ (continuous_const.max (continuous_id.sub continuous_const)).continuousOn
  let s₀ : Fin N_S := ⟨0, hNS⟩; let μ₀ : ℝ := 1 / (2 * (N_S : ℝ))
  have hNS_pos : (0 : ℝ) < (N_S : ℝ) := Nat.cast_pos.mpr hNS
  have hμ₀_pos : 0 < μ₀ := by positivity
  let μ₁ : ℝ := 1 + 4 * σsq / (P_T * lam s₀)
  have hμ₀_le : μ₀ ≤ μ₁ := by
    have : (1 : ℝ) ≤ (N_S : ℝ) := Nat.one_le_cast.mpr hNS
    have : μ₀ ≤ 1 := by dsimp only [μ₀]; rw [div_le_one (by positivity)]; linarith
    linarith [div_pos (by positivity : 0 < 4 * σsq) (mul_pos hPT (hlam_pos s₀))]
  have htot_μ₀ : tot μ₀ ≤ 1 := by
    calc tot μ₀ ≤ ∑ _s : Fin N_S, μ₀ := Finset.sum_le_sum fun s _ ↦ by
            rw [waterfillingPower_apply_of_pos (hlam_pos s)]
            exact max_le hμ₀_pos.le
              (sub_le_self _ (div_nonneg (by positivity) (mul_nonneg hPT.le (hlam_pos s).le)))
      _ = (N_S : ℝ) * μ₀ := by simp
      _ ≤ 1 := by dsimp only [μ₀]; field_simp [hNS_pos.ne']; linarith
  have htot_μ₁ : 1 ≤ tot μ₁ := by
    calc (1 : ℝ) = waterfillingPower N_S lam P_T σsq μ₁ s₀ := by
            rw [waterfillingPower_apply_of_pos (hlam_pos s₀),
              show μ₁ - 4 * σsq / (P_T * lam s₀) = 1 by dsimp only [μ₁]; ring,
              max_eq_right zero_le_one]
      _ ≤ tot μ₁ := Finset.single_le_sum (f := fun s ↦ waterfillingPower N_S lam P_T σsq μ₁ s)
            (fun s _ ↦ waterfillingPower_nonneg N_S lam P_T σsq μ₁ s) (Finset.mem_univ s₀)
  obtain ⟨μ, hμ_mem, hμ_eq⟩ := intermediate_value_Icc hμ₀_le
    (hcontOn.mono (Set.subset_univ _)) ⟨htot_μ₀, htot_μ₁⟩
  have hstrict : ∀ {a b : ℝ}, a < b → 0 < tot a → tot a < tot b := fun {a b} hab hpos ↦ by
    have hex : ∃ s : Fin N_S, 0 < waterfillingPower N_S lam P_T σsq a s := by
      by_contra hno; push Not at hno
      linarith [Finset.sum_nonpos (s := Finset.univ) fun s _ ↦ hno s]
    obtain ⟨s₁, hs₁⟩ := hex
    rw [waterfillingPower_apply_of_pos (hlam_pos s₁)] at hs₁
    have hs₁_sub : 0 < a - 4 * σsq / (P_T * lam s₁) := by
      rcases le_total (a - 4 * σsq / (P_T * lam s₁)) 0 with hle | hge
      · rw [max_eq_left hle] at hs₁; exact absurd hs₁ (lt_irrefl 0)
      · rwa [max_eq_right hge] at hs₁
    refine Finset.sum_lt_sum (fun s _ ↦ by
      rw [waterfillingPower_apply_of_pos (hlam_pos s), waterfillingPower_apply_of_pos (hlam_pos s)]
      exact max_le_max_left 0 (by linarith)) ⟨s₁, Finset.mem_univ _, ?_⟩
    rw [waterfillingPower_apply_of_pos (hlam_pos s₁), waterfillingPower_apply_of_pos (hlam_pos s₁),
      max_eq_right hs₁_sub.le]
    exact lt_of_lt_of_le (by linarith) (le_max_right 0 _)
  refine ⟨μ, ⟨lt_of_lt_of_le hμ₀_pos hμ_mem.1,
    ⟨fun s ↦ waterfillingPower_nonneg _ _ _ _ _ s, hμ_eq⟩⟩,
    fun μ' ⟨_, _, hμ'_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy μ' μ with hlt | rfl | hgt
  · linarith [hstrict hlt (by linarith)]
  · rfl
  · linarith [hstrict hgt (by linarith)]

private lemma abel_sum_nonneg_of_antitone {r : ℕ} {μ A B : Fin r → ℝ}
    (hμ_anti : Antitone μ) (hμ_nonneg : ∀ s : Fin r, 0 ≤ μ s)
    (hpref : ∀ k : ℕ, (hk : k ≤ r) → (hkpos : ∀ _ : 0 < k, 0 < μ ⟨k - 1, by omega⟩) →
      ∑ s : Fin r with s.1 < k, B s ≤ ∑ s : Fin r with s.1 < k, A s) :
    ∑ s : Fin r, μ s * B s ≤ ∑ s : Fin r, μ s * A s := by
  induction r with
  | zero => simp
  | succ m ih =>
    let μ' : Fin m → ℝ := fun s ↦ μ s.castSucc - μ (Fin.last m)
    have hrec : ∑ s : Fin m, μ' s * B s.castSucc ≤ ∑ s : Fin m, μ' s * A s.castSucc := by
      refine ih (fun _ _ hij ↦ sub_le_sub_right (hμ_anti (Fin.castSucc_le_castSucc_iff.mpr hij)) _)
        (fun s ↦ sub_nonneg.mpr (hμ_anti (Fin.mk_le_mk.mpr (Nat.le_of_lt s.2)))) fun k hk hkpos ↦ ?_
      have h1 := hpref k (Nat.le_succ_of_le hk) fun hkp ↦ by
        have hpos' : 0 < μ' ⟨k - 1, by omega⟩ := hkpos hkp; dsimp only [μ'] at hpos'
        have hcast_eq : (⟨k - 1, by omega⟩ : Fin m).castSucc = ⟨k - 1, by omega⟩ := rfl
        rw [hcast_eq] at hpos'; linarith [hμ_nonneg (Fin.last m)]
      have hconv : ∀ f : Fin (m + 1) → ℝ,
          ∑ s : Fin (m + 1) with s.1 < k, f s = ∑ s : Fin m with s.1 < k, f s.castSucc := fun f ↦
        (Finset.sum_nbij Fin.castSucc
          (fun _ hs ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hs).2⟩)
          (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
          (fun s hs ↦ ⟨⟨s.1, by have := (Finset.mem_filter.1 hs).2; omega⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hs).2⟩, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)).symm
      rwa [hconv B, hconv A] at h1
    have hdecomp : ∀ f : Fin (m + 1) → ℝ, ∑ s : Fin (m + 1), μ s * f s =
        (∑ s : Fin m, μ' s * f s.castSucc) + μ (Fin.last m) * (∑ s : Fin (m + 1), f s) := fun f ↦ by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; dsimp only [μ']
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [hdecomp B, hdecomp A]
    by_cases hlast0 : μ (Fin.last m) = 0; · simp [hlast0, hrec]
    have hlast_pos : 0 < μ (Fin.last m) := lt_of_le_of_ne (hμ_nonneg (Fin.last m)) (Ne.symm hlast0)
    have htot : ∑ s : Fin (m + 1), B s ≤ ∑ s : Fin (m + 1), A s := by
      simpa only [Fin.isLt, Finset.filter_true] using hpref (m + 1) le_rfl (fun _ ↦ hlast_pos)
    linarith [mul_le_mul_of_nonneg_left htot hlast_pos.le]

private lemma sum_weighted_ge_prefix_of_bounded {N_T : ℕ} {a w : Fin N_T → ℝ}
    (ha0 : ∀ i : Fin N_T, 0 ≤ a i) (ha1 : ∀ i : Fin N_T, a i ≤ 1)
    (hw_mono : Monotone w) {k : ℕ} (hk : k ≤ N_T) (hsum : ∑ i : Fin N_T, a i = (k : ℝ)) :
    ∑ i : Fin N_T with i.1 < k, w i ≤ ∑ i : Fin N_T, a i * w i := by
  by_cases hk0 : k = 0
  · subst hk0; simp only [Nat.cast_zero] at hsum
    rw [show (∑ i : Fin N_T with i.1 < 0, w i) = 0 by simp]
    exact Finset.sum_nonneg fun i _ ↦ by
      have hai0 : a i = 0 := by
        linarith [Finset.single_le_sum (fun j _ ↦ ha0 j) (Finset.mem_univ i), ha0 i]
      simp [hai0]
  let ik : Fin N_T := ⟨k - 1, by omega⟩
  have hsplit_a : (k : ℝ) =
      (∑ i : Fin N_T with i.1 < k, a i) + (∑ i : Fin N_T with ¬ i.1 < k, a i) :=
    hsum ▸ (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N_T ↦ i.1 < k) a).symm
  have hcard_lt : (Finset.univ.filter (fun i : Fin N_T ↦ i.1 < k)).card = k := by
    rw [show Finset.univ.filter (fun i : Fin N_T ↦ i.1 < k) =
        Finset.univ.image (fun j : Fin k ↦ (⟨j.1, by omega⟩ : Fin N_T)) by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩,
      Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext (Fin.mk.inj h)]; simp
  have hmass_eq : ∑ i : Fin N_T with i.1 < k, (1 - a i) = ∑ i : Fin N_T with ¬ i.1 < k, a i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_lt, nsmul_eq_mul, mul_one]; linarith
  have h1 : 0 ≤ ∑ i : Fin N_T with ¬ i.1 < k, a i * (w i - w ik) := Finset.sum_nonneg fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact mul_nonneg (ha0 i) (sub_nonneg.mpr (hw_mono (Fin.mk_le_mk.mpr (by omega))))
  have h2 : 0 ≤ ∑ i : Fin N_T with i.1 < k, (1 - a i) * (w ik - w i) := Finset.sum_nonneg
    fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact mul_nonneg (sub_nonneg.mpr (ha1 i))
        (sub_nonneg.mpr (hw_mono (Fin.mk_le_mk.mpr (by omega))))
  have hid1 : ∑ i : Fin N_T with ¬ i.1 < k, a i * (w i - w ik) =
      (∑ i : Fin N_T with ¬ i.1 < k, a i * w i) - w ik * (∑ i : Fin N_T with ¬ i.1 < k, a i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_comm _ (w ik), ← Finset.mul_sum]
  have hid2 : ∑ i : Fin N_T with i.1 < k, (1 - a i) * (w ik - w i) =
      w ik * (∑ i : Fin N_T with i.1 < k, (1 - a i)) -
        ((∑ i : Fin N_T with i.1 < k, w i) - (∑ i : Fin N_T with i.1 < k, a i * w i)) := by
    simp_rw [show ∀ i : Fin N_T, (1 - a i) * (w ik - w i) =
      (1 - a i) * w ik - (w i - a i * w i) from fun _ ↦ by ring]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm _ (w ik)]
  rw [hmass_eq] at hid2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N_T ↦ i.1 < k)
    (fun i ↦ a i * w i)]; linarith

private lemma bessel_suborthonormal_row_le {N_T N_S : ℕ} {u : Fin N_T → Fin N_S → ℂ}
    (horth : ∀ s₁ s₂ : Fin N_S, s₁ ≠ s₂ → ∑ i : Fin N_T, star (u i s₁) * u i s₂ = 0)
    (hcol : ∀ s : Fin N_S, ∑ i : Fin N_T, Complex.normSq (u i s) ≤ 1) (i : Fin N_T) :
    ∑ s : Fin N_S, Complex.normSq (u i s) ≤ 1 := by
  let e_i : Fin N_T → ℂ := fun j ↦ if j = i then 1 else 0
  let c_s : Fin N_S → ℂ := fun s ↦ star (u i s)
  have hproj : 0 ≤ ∑ j : Fin N_T, Complex.normSq (e_i j - ∑ s : Fin N_S, c_s s * u j s) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  simp_rw [show ∀ j : Fin N_T, Complex.normSq (e_i j - ∑ s : Fin N_S, c_s s * u j s) =
      Complex.normSq (e_i j) - ((star (e_i j) * ∑ s : Fin N_S, c_s s * u j s) +
        ((∑ s : Fin N_S, c_s s * u j s) * star (e_i j))).re +
        ((∑ s : Fin N_S, c_s s * u j s) * star (∑ s : Fin N_S, c_s s * u j s)).re from fun _ ↦ by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib] at hproj
  have hsum_ei : ∑ j : Fin N_T, Complex.normSq (e_i j) = 1 := by
    rw [Finset.sum_eq_single i] <;> simp [e_i]
  have hsum_cross : ∑ j : Fin N_T, ((star (e_i j) * ∑ s : Fin N_S, c_s s * u j s) +
      ((∑ s : Fin N_S, c_s s * u j s) * star (e_i j))).re =
      2 * ∑ s : Fin N_S, Complex.normSq (u i s) := by
    rw [Finset.sum_eq_single i]
    · simp only [e_i, ↓reduceIte, star_one, one_mul, mul_one, Complex.add_re, Complex.re_sum, c_s,
        re_star_mul_self]; rw [← two_mul]
    · intro j _ hji; simp [e_i, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum_ww : ∑ j : Fin N_T,
      ((∑ s : Fin N_S, c_s s * u j s) * star (∑ s : Fin N_S, c_s s * u j s)).re ≤
      ∑ s : Fin N_S, Complex.normSq (u i s) := by
    rw [← Complex.re_sum, show ∑ j : Fin N_T,
        (∑ s : Fin N_S, c_s s * u j s) * star (∑ s : Fin N_S, c_s s * u j s) =
        ∑ s₁ : Fin N_S, ∑ s₂ : Fin N_S,
          c_s s₁ * star (c_s s₂) * (∑ j : Fin N_T, star (u j s₂) * u j s₁) by
      simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      simp_rw [show ∀ j : Fin N_T, c_s s₁ * u j s₁ * star (c_s s₂ * u j s₂) =
        c_s s₁ * star (c_s s₂) * (star (u j s₂) * u j s₁) from fun _ ↦ by rw [star_mul']; ring],
      Complex.re_sum]
    refine Finset.sum_le_sum fun s₁ _ ↦ ?_; rw [Finset.sum_eq_single s₁]
    · simp only [c_s, star_star]
      have him : (star (u i s₁) * u i s₁).im = 0 := by
        simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
      rw [Complex.mul_re, re_star_mul_self, him, zero_mul, sub_zero,
        show (∑ j : Fin N_T, star (u j s₁) * u j s₁).re = ∑ j : Fin N_T, Complex.normSq (u j s₁) by
          rw [Complex.re_sum]; exact Finset.sum_congr rfl fun _ _ ↦ re_star_mul_self _]
      exact mul_le_of_le_one_right (Complex.normSq_nonneg _) (hcol s₁)
    · intro s₂ _ hs₂; rw [horth s₂ s₁ hs₂]; simp
    · intro hs₁; exact absurd (Finset.mem_univ s₁) hs₁
  linarith

private lemma majorization_gram_bound {N_T N_S : ℕ} (hST : N_S ≤ N_T) {d : Fin N_T → ℝ}
    (hd_anti : Antitone d) (hd_nonneg : ∀ i : Fin N_T, 0 ≤ d i)
    (hd_pos : ∀ s : Fin N_S, 0 < d ⟨s.1, lt_of_lt_of_le s.2 hST⟩)
    {Qtilde : Matrix (Fin N_T) (Fin N_S) ℂ}
    (hQtilde : ∑ i : Fin N_T, ∑ s : Fin N_S, Complex.normSq (Qtilde i s) ≤ 1) {c : ℝ}
    (hc_nonneg : 0 ≤ c) :
    ∃ ptilde : Fin N_S → ℝ, (∀ s : Fin N_S, 0 ≤ ptilde s) ∧ (∑ s : Fin N_S, ptilde s ≤ 1) ∧
      (Matrix.det (1 + (c : ℂ) • (Qtildeᴴ * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Qtilde))).re ≤
        ∏ s : Fin N_S, (1 + c * d ⟨s.1, lt_of_lt_of_le s.2 hST⟩ * ptilde s) := by
  let D : Matrix (Fin N_T) (Fin N_T) ℂ := Matrix.diagonal fun i ↦ (d i : ℂ)
  let M : Matrix (Fin N_S) (Fin N_S) ℂ := Qtildeᴴ * D * Qtilde
  have hM_psd : M.PosSemidef := by
    let Dhalf : Matrix (Fin N_T) (Fin N_T) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (d i) : ℂ)
    have hDhalf : Dhalfᴴ * Dhalf = D := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Dhalf, D, Matrix.diagonal_conjTranspose,
          Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hd_nonneg i)]
      · simp [Dhalf, D, Matrix.diagonal_conjTranspose, hij]
    rw [show M = (Dhalf * Qtilde)ᴴ * (Dhalf * Qtilde) by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Dhalfᴴ, hDhalf,
        ← Matrix.mul_assoc]]
    exact Matrix.posSemidef_conjTranspose_mul_self (Dhalf * Qtilde)
  let W : Matrix (Fin N_S) (Fin N_S) ℂ := (hM_psd.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)
  have hW_unit : W ∈ Matrix.unitaryGroup (Fin N_S) ℂ := hM_psd.isHermitian.eigenvectorUnitary.2
  have hW_mul_star : W * Wᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hW_unit
  have hW_star_mul : Wᴴ * W = 1 := (Matrix.mem_unitaryGroup_iff').mp hW_unit
  let ev : Fin N_S → ℝ := hM_psd.isHermitian.eigenvalues
  have hdiag_M : Wᴴ * M * W = Matrix.diagonal fun s ↦ (ev s : ℂ) := by
    simpa [W, ev, Matrix.star_eq_conjTranspose, Function.comp_def, Matrix.mul_assoc] using
      hM_psd.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  let π : Equiv.Perm (Fin N_S) := Tuple.sortDesc ev; let μ : Fin N_S → ℝ := ev ∘ π
  have hμ_anti : Antitone μ := Tuple.antitone_sortDesc ev
  have hμ_nonneg : ∀ s : Fin N_S, 0 ≤ μ s := fun s ↦ hM_psd.eigenvalues_nonneg (π s)
  let U_orth : Matrix (Fin N_S) (Fin N_S) ℂ := Matrix.of fun i s ↦ W i (π s)
  have hU_mul_star : U_orth * U_orthᴴ = 1 := by
    rw [← hW_mul_star]; ext i j
    simp only [U_orth, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    exact Equiv.sum_comp π fun k ↦ W i k * star (W j k)
  have hU_star_mul : U_orthᴴ * U_orth = 1 := by
    ext s t; have h := congr_fun (congr_fun hW_star_mul (π s)) (π t)
    simpa [U_orth, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      π.injective.eq_iff] using h
  let R : Matrix (Fin N_T) (Fin N_S) ℂ := Qtilde * U_orth
  have hR_diag : Rᴴ * D * R = Matrix.diagonal fun s ↦ (μ s : ℂ) := by
    ext s t; rw [show Rᴴ * D * R = U_orthᴴ * M * U_orth by
      simp only [R, M, Matrix.conjTranspose_mul, Matrix.mul_assoc]]
    have h := congr_fun (congr_fun hdiag_M (π s)) (π t)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] at h ⊢
    simpa [U_orth, μ, Function.comp_apply, π.injective.eq_iff] using h
  have hR_norm : ∑ i : Fin N_T, ∑ s : Fin N_S, Complex.normSq (R i s) ≤ 1 := by
    have htr_norm : ∀ X : Matrix (Fin N_T) (Fin N_S) ℂ,
        (Xᴴ * X).trace.re = ∑ i : Fin N_T, ∑ s : Fin N_S, Complex.normSq (X i s) := fun X ↦ by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, re_star_mul_self]; rw [Finset.sum_comm]
    rw [← htr_norm R, show (Rᴴ * R).trace = (Qtildeᴴ * Qtilde).trace by
      rw [show Rᴴ * R = U_orthᴴ * (Qtildeᴴ * Qtilde) * U_orth by
        simp only [R, Matrix.conjTranspose_mul, Matrix.mul_assoc],
        Matrix.trace_mul_comm _ U_orth, ← Matrix.mul_assoc U_orth, hU_mul_star, Matrix.one_mul],
      htr_norm Qtilde]; exact hQtilde
  let ptilde : Fin N_S → ℝ := fun s ↦ μ s / d ⟨s.1, lt_of_lt_of_le s.2 hST⟩
  refine ⟨ptilde, fun s ↦ div_nonneg (hμ_nonneg s) (hd_nonneg _), ?_, ?_⟩
  · by_cases hNS0 : N_S = 0; · subst hNS0; simp
    let u : Fin N_T → Fin N_S → ℂ := fun i s ↦
      if 0 < μ s then ((Real.sqrt (d i / μ s) : ℝ) : ℂ) * R i s else 0
    have hR_orth_entry : ∀ s₁ s₂ : Fin N_S, ∑ i : Fin N_T, star (R i s₁) * (d i : ℂ) * R i s₂ =
        if s₁ = s₂ then (μ s₁ : ℂ) else 0 := fun s₁ s₂ ↦ by
      have hentry := congr_fun (congr_fun hR_diag s₁) s₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, D] at hentry
      convert hentry using 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]; · simp [mul_assoc]
      · intro k _ hki; simp [hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hu_orth : ∀ s₁ s₂ : Fin N_S, s₁ ≠ s₂ → ∑ i : Fin N_T, star (u i s₁) * u i s₂ = 0 :=
      fun s₁ s₂ hne ↦ by
      by_cases h1 : 0 < μ s₁
      · by_cases h2 : 0 < μ s₂
        · have hterm : ∀ i : Fin N_T, star (u i s₁) * u i s₂ = ((1 / Real.sqrt (μ s₁ * μ s₂) : ℝ) :
              ℂ) * (star (R i s₁) * (d i : ℂ) * R i s₂) := fun i ↦ by
            have hsr : star (((Real.sqrt (d i / μ s₁) : ℝ) : ℂ)) =
                ((Real.sqrt (d i / μ s₁) : ℝ) : ℂ) := Complex.conj_ofReal _
            simp only [u, h1, h2, ↓reduceIte, star_mul', hsr]
            have hreal_prod : (((Real.sqrt (d i / μ s₁) : ℝ) : ℂ)) *
                (((Real.sqrt (d i / μ s₂) : ℝ) : ℂ)) =
                ((1 / Real.sqrt (μ s₁ * μ s₂) : ℝ) : ℂ) * (d i : ℂ) := by
              rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
              rw [Real.sqrt_div (hd_nonneg i), Real.sqrt_div (hd_nonneg i),
                Real.sqrt_mul h1.le, div_mul_div_comm, Real.mul_self_sqrt (hd_nonneg i)]; ring
            calc (((Real.sqrt (d i / μ s₁) : ℝ) : ℂ)) * star (R i s₁) *
                  ((((Real.sqrt (d i / μ s₂) : ℝ) : ℂ)) * R i s₂) =
                ((((Real.sqrt (d i / μ s₁) : ℝ) : ℂ)) * (((Real.sqrt (d i / μ s₂) : ℝ) : ℂ))) *
                  (star (R i s₁) * R i s₂) := by ring
              _ = _ := by rw [hreal_prod]; ring
          simp_rw [hterm, ← Finset.mul_sum, hR_orth_entry s₁ s₂,
            ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
        · simp [u, h2]
      · simp [u, h1]
    have hu_col_eq : ∀ s : Fin N_S,
        ∑ i : Fin N_T, Complex.normSq (u i s) = if 0 < μ s then 1 else 0 := fun s ↦ by
      by_cases h1 : 0 < μ s
      · simp only [u, h1, ↓reduceIte]
        simp_rw [show ∀ i : Fin N_T, Complex.normSq (((Real.sqrt (d i / μ s) : ℝ) : ℂ) * R i s) =
            ((star (R i s) * (d i : ℂ) * R i s).re) / μ s from fun i ↦ by
          rw [Complex.normSq_mul, Complex.normSq_ofReal,
            Real.mul_self_sqrt (div_nonneg (hd_nonneg i) h1.le),
            show star (R i s) * (d i : ℂ) * R i s = (d i : ℂ) * (star (R i s) * R i s) by ring,
            Complex.re_ofReal_mul, re_star_mul_self]; ring,
          ← Finset.sum_div, ← Complex.re_sum, hR_orth_entry s s]
        simp [div_self h1.ne']
      · simp [u, h1]
    have hu_row_le : ∀ i : Fin N_T, ∑ s : Fin N_S, Complex.normSq (u i s) ≤ 1 :=
      bessel_suborthonormal_row_le hu_orth fun s ↦ by rw [hu_col_eq s]; split_ifs <;> norm_num
    have hR_le_u : ∑ s : Fin N_S, μ s * (∑ i : Fin N_T, Complex.normSq (u i s) / d i) ≤ 1 := by
      rw [Finset.sum_comm] at hR_norm; refine (Finset.sum_le_sum fun s _ ↦ ?_).trans hR_norm
      by_cases h1 : 0 < μ s
      · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [u, h1, ↓reduceIte, Complex.normSq_mul, Complex.normSq_ofReal,
          Real.mul_self_sqrt (div_nonneg (hd_nonneg i) h1.le)]
        by_cases hdi0 : d i = 0; · simp [hdi0, Complex.normSq_nonneg]
        have hdi_pos : 0 < d i := lt_of_le_of_ne (hd_nonneg i) (Ne.symm hdi0)
        exact (show μ s * (d i / μ s * Complex.normSq (R i s) / d i) = Complex.normSq (R i s) by
          field_simp [h1.ne', hdi_pos.ne']).le
      · rw [le_antisymm (not_lt.mp h1) (hμ_nonneg s), zero_mul]
        exact Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
    let d_reg : Fin N_T → ℝ := fun i ↦ if i.1 < N_S then d i else d ⟨N_S - 1, by omega⟩
    have hd_reg_pos : ∀ i : Fin N_T, 0 < d_reg i := fun i ↦ by
      dsimp only [d_reg]; split_ifs with hi; · exact hd_pos ⟨i.1, hi⟩
      · exact hd_pos ⟨N_S - 1, by omega⟩
    have hd_reg_anti : Antitone d_reg := fun i j hij ↦ by
      have hij_val : i.1 ≤ j.1 := hij; dsimp only [d_reg]; by_cases hi : i.1 < N_S
      · by_cases hj : j.1 < N_S
        · simp only [hi, hj, ↓reduceIte]; exact hd_anti hij
        · simp only [hi, hj, ↓reduceIte]; exact hd_anti (Fin.mk_le_mk.mpr (by omega))
      · have hj : ¬ j.1 < N_S := by omega
        simp only [hi, hj, ↓reduceIte]; exact le_rfl
    let w_inv : Fin N_T → ℝ := fun i ↦ 1 / d_reg i
    have hw_inv_mono : Monotone w_inv := fun _ _ hij ↦
      one_div_le_one_div_of_le (hd_reg_pos _) (hd_reg_anti hij)
    let A : Fin N_S → ℝ := fun s ↦ ∑ i : Fin N_T, Complex.normSq (u i s) / d i
    let B : Fin N_S → ℝ := fun s ↦ 1 / d ⟨s.1, lt_of_lt_of_le s.2 hST⟩
    have habel : ∑ s : Fin N_S, μ s * B s ≤ ∑ s : Fin N_S, μ s * A s :=
      abel_sum_nonneg_of_antitone (A := A) (B := B) hμ_anti hμ_nonneg fun k hk hkpos ↦ by
      by_cases hk0 : k = 0; · subst hk0; simp
      have hμ_km1 : 0 < μ ⟨k - 1, by omega⟩ := hkpos (Nat.pos_of_ne_zero hk0)
      let a_k : Fin N_T → ℝ := fun i ↦ ∑ s : Fin N_S with s.1 < k, Complex.normSq (u i s)
      have ha_ksum : ∑ i : Fin N_T, a_k i = (k : ℝ) := by
        dsimp only [a_k]; rw [Finset.sum_comm]
        have hcol1 : ∀ s ∈ Finset.univ.filter (fun s : Fin N_S ↦ s.1 < k),
            ∑ i : Fin N_T, Complex.normSq (u i s) = 1 := fun s hs ↦ by
          have hμs : 0 < μ s := lt_of_lt_of_le hμ_km1
            (hμ_anti (Fin.mk_le_mk.mpr (by have := (Finset.mem_filter.1 hs).2; omega)))
          simp [hu_col_eq s, hμs]
        rw [Finset.sum_congr rfl hcol1, Finset.sum_const, nsmul_eq_mul, mul_one,
          show Finset.univ.filter (fun s : Fin N_S ↦ s.1 < k) =
            Finset.univ.image (fun j : Fin k ↦ (⟨j.1, by omega⟩ : Fin N_S)) by
            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun hs ↦ ⟨⟨s.1, hs⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩,
          Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext (Fin.mk.inj h)]; simp
      have hrearr := sum_weighted_ge_prefix_of_bounded
        (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
        (fun i ↦ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ ↦ Complex.normSq_nonneg _)).trans (hu_row_le i))
        hw_inv_mono (le_trans hk hST) ha_ksum
      have hB_eq : ∑ s : Fin N_S with s.1 < k, B s = ∑ i : Fin N_T with i.1 < k, w_inv i :=
        Finset.sum_nbij (fun s : Fin N_S ↦ (⟨s.1, lt_of_lt_of_le s.2 hST⟩ : Fin N_T))
          (fun _ hs ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hs).2⟩)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun i hi ↦ ⟨⟨i.1, lt_of_lt_of_le (Finset.mem_filter.1 hi).2 hk⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩, rfl⟩)
          (fun s hs ↦ by simp [w_inv, d_reg, lt_of_lt_of_le (Finset.mem_filter.1 hs).2 hk, B])
      have hA_ge : ∑ i : Fin N_T, a_k i * w_inv i ≤ ∑ s : Fin N_S with s.1 < k, A s := by
        dsimp only [a_k, A]; rw [Finset.sum_comm]; refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hdi : 0 < d i
        · have hd_ge_reg : d i ≤ d_reg i := by
            dsimp only [d_reg]; split_ifs with hi; · exact le_rfl
            exact hd_anti (Fin.mk_le_mk.mpr (show N_S - 1 ≤ i.1 by omega))
          refine (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hdi hd_ge_reg)
            (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)).trans ?_
          rw [Finset.sum_mul]; exact Finset.sum_le_sum fun _ _ ↦ (div_eq_mul_one_div _ _).symm.le
        · rw [Finset.sum_eq_zero fun s _ ↦ by simp [u, le_antisymm (not_lt.mp hdi) (hd_nonneg i)],
            zero_mul]
          exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (Complex.normSq_nonneg _) (hd_nonneg i)
      linarith
    rw [show ∑ s : Fin N_S, ptilde s = ∑ s : Fin N_S, μ s * B s from
      Finset.sum_congr rfl fun s _ ↦ div_eq_mul_one_div _ _]
    exact habel.trans hR_le_u
  · let K : Matrix (Fin N_S) (Fin N_S) ℂ := 1 + (c : ℂ) • (Rᴴ * D * R)
    have hK_psd : K.PosSemidef := by
      have hRDR : (Rᴴ * D * R).PosSemidef := by
        rw [hR_diag, Matrix.posSemidef_diagonal_iff]; intro s; exact_mod_cast hμ_nonneg s
      exact (Matrix.PosDef.one.add_posSemidef (hRDR.smul hc_nonneg)).posSemidef
    have hdet_eq : Matrix.det (1 + (c : ℂ) • M) = K.det := by
      rw [← show U_orthᴴ * (1 + (c : ℂ) • M) * U_orth = K by
        simp only [K, R, M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU_star_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc],
        Matrix.det_mul, Matrix.det_mul, mul_comm (U_orthᴴ.det),
        mul_assoc, ← Matrix.det_mul, hU_star_mul, Matrix.det_one, mul_one]
    have hM_def : Qtildeᴴ * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Qtilde = M := rfl
    rw [hM_def, hdet_eq]
    refine (hadamard_det_posSemidef_le hK_psd).trans_eq (Finset.prod_congr rfl fun s _ ↦ ?_)
    have hmul_eq : d ⟨s.1, lt_of_lt_of_le s.2 hST⟩ * ptilde s = μ s := by
      dsimp only [ptilde]; field_simp [(hd_pos s).ne']
    simp [K, hR_diag, mul_assoc, hmul_eq]

/-- Global optimality of multi-eigenmode beamforming along the strongest `N_S` singular vectors
with water-filling power allocation for any matrix precoder `Q` satisfying `‖Q‖_F² ≤ 1`. -/
theorem logDet_precoder_le_milacCapacity {N_R N_T N_S : ℕ} {H : Matrix (Fin N_R) (Fin N_T) ℂ}
    {U : Matrix (Fin N_R) (Fin N_R) ℂ} {V : Matrix (Fin N_T) (Fin N_T) ℂ}
    {σ : Fin (min N_R N_T) → ℝ} (hH : H = U * rectDiagSigma σ * Vᴴ)
    (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ)
    (hσ_anti : Antitone σ) (hσ_nonneg : ∀ k : Fin (min N_R N_T), 0 ≤ σ k)
    (hSR : N_S ≤ N_R) (hST : N_S ≤ N_T) (hσ_pos : ∀ s : Fin N_S,
      0 < σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩)
    {Q : Matrix (Fin N_T) (Fin N_S) ℂ}
    (hQ : ∑ i : Fin N_T, ∑ s : Fin N_S, Complex.normSq (Q i s) ≤ 1)
    {P_T σsq μ : ℝ} (hPT : 0 < P_T) (hσ : 0 < σsq) (hμ : 0 < μ)
    (hpStar : IsPowerAllocation (waterfillingPower N_S (fun s : Fin N_S ↦
      (σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩) ^ 2) P_T σsq μ)) :
    let lam : Fin N_S → ℝ := fun s ↦
      (σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩) ^ 2
    Real.logb 2 (Matrix.det (1 + ((P_T / (4 * σsq) : ℝ) : ℂ) • (H * Q * Qᴴ * Hᴴ))).re ≤
      milacCapacity N_S lam (waterfillingPower N_S lam P_T σsq μ) P_T σsq := by
  intro lam
  have hU_mul : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  have hV_mul : V * Vᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hV
  let Qtilde : Matrix (Fin N_T) (Fin N_S) ℂ := Vᴴ * Q
  have hQtilde_norm : ∑ i : Fin N_T, ∑ s : Fin N_S, Complex.normSq (Qtilde i s) ≤ 1 := by
    have htr_norm : ∀ X : Matrix (Fin N_T) (Fin N_S) ℂ,
        (Xᴴ * X).trace.re = ∑ i : Fin N_T, ∑ s : Fin N_S, Complex.normSq (X i s) := fun X ↦ by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, re_star_mul_self]; rw [Finset.sum_comm]
    rw [← htr_norm Qtilde, show (Qtildeᴴ * Qtilde).trace = (Qᴴ * Q).trace by
      rw [show Qtildeᴴ * Qtilde = Qᴴ * (V * Vᴴ) * Q by
        simp only [Qtilde, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc], hV_mul, Matrix.mul_one], htr_norm Q]; exact hQ
  let c : ℝ := P_T / (4 * σsq); have hc_pos : 0 < c := by positivity
  let SigmaMat : Matrix (Fin N_R) (Fin N_T) ℂ := rectDiagSigma σ
  have hdet_unitary : Matrix.det (1 + (c : ℂ) • (H * Q * Qᴴ * Hᴴ)) =
      Matrix.det (1 + (c : ℂ) • (SigmaMat * Qtilde * Qtildeᴴ * SigmaMatᴴ)) := by
    rw [show 1 + (c : ℂ) • (H * Q * Qᴴ * Hᴴ) =
        U * (1 + (c : ℂ) • (SigmaMat * Qtilde * Qtildeᴴ * SigmaMatᴴ)) * Uᴴ by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU_mul]; congr 1
      simp only [hH, SigmaMat, Qtilde, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc],
      Matrix.det_mul, Matrix.det_mul, mul_comm U.det, mul_assoc, ← Matrix.det_mul,
      hU_mul, Matrix.det_one, mul_one]
  have hdet_comm : Matrix.det (1 + (c : ℂ) • (SigmaMat * Qtilde * Qtildeᴴ * SigmaMatᴴ)) =
      Matrix.det (1 + (c : ℂ) • (Qtildeᴴ * (SigmaMatᴴ * SigmaMat) * Qtilde)) := by
    rw [show 1 + (c : ℂ) • (SigmaMat * Qtilde * Qtildeᴴ * SigmaMatᴴ) =
        1 + (SigmaMat * Qtilde) * ((c : ℂ) • (Qtildeᴴ * SigmaMatᴴ)) by
          rw [Matrix.mul_smul, Matrix.mul_assoc],
      show 1 + (c : ℂ) • (Qtildeᴴ * (SigmaMatᴴ * SigmaMat) * Qtilde) =
        1 + ((c : ℂ) • (Qtildeᴴ * SigmaMatᴴ)) * (SigmaMat * Qtilde) by
          simp only [Matrix.smul_mul, Matrix.mul_assoc], Matrix.det_one_add_mul_comm]
  let d : Fin N_T → ℝ := fun i ↦ if hi : i.1 < min N_R N_T then (σ ⟨i.1, hi⟩) ^ 2 else 0
  have hSigmaMat_mul : SigmaMatᴴ * SigmaMat = Matrix.diagonal fun i : Fin N_T ↦ (d i : ℂ) := by
    ext i j; simp only [SigmaMat, rectDiagSigma_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, d]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; by_cases hi : i.1 < min N_R N_T
      · rw [Finset.sum_eq_single ⟨i.1, (Nat.lt_min.1 hi).1⟩]; · simp [hi, sq, Complex.ofReal_mul]
        · intro r _ hri; simp [show r.1 ≠ i.1 from fun h ↦ hri (Fin.ext h)]
        · intro hr; exact absurd (Finset.mem_univ _) hr
      · simp only [hi, ↓reduceDIte, Complex.ofReal_zero]; refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hri : r.1 = i.1; · exact absurd (Nat.lt_min.2 ⟨hri ▸ r.2, i.2⟩) hi
        · simp [hri]
    · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hri : r.1 = i.1; · simp [hri, show i.1 ≠ j.1 from fun h ↦ hij (Fin.ext h)]
      · simp [hri]
  have hd_anti : Antitone d := fun i j hij ↦ by
    have hij_val : i.1 ≤ j.1 := hij; dsimp only [d]; by_cases hj : j.1 < min N_R N_T
    · simp only [lt_of_le_of_lt hij_val hj, hj, ↓reduceDIte]
      exact pow_le_pow_left₀ (hσ_nonneg _) (hσ_anti (Fin.mk_le_mk.mpr hij_val)) 2
    · simp only [hj, ↓reduceDIte]; split_ifs <;> positivity
  have hd_nonneg : ∀ i : Fin N_T, 0 ≤ d i := fun _ ↦ by dsimp only [d]; split_ifs <;> positivity
  have hd_pos : ∀ s : Fin N_S, 0 < d ⟨s.1, lt_of_lt_of_le s.2 hST⟩ := fun s ↦ by
    simp only [d, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩, ↓reduceDIte]
    exact sq_pos_of_pos (hσ_pos s)
  obtain ⟨ptilde, hptilde0, hptilde_sum, hdet_le⟩ :=
    majorization_gram_bound hST hd_anti hd_nonneg hd_pos hQtilde_norm hc_pos.le
  have hdet_re_pos :
      0 < (Matrix.det (1 + (c : ℂ) • (Qtildeᴴ * (SigmaMatᴴ * SigmaMat) * Qtilde))).re := by
    have hpsd : (Qtildeᴴ * (SigmaMatᴴ * SigmaMat) * Qtilde).PosSemidef := by
      simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using
        Matrix.posSemidef_conjTranspose_mul_self (SigmaMat * Qtilde)
    exact PaperLib.Matrix.PosDef.re_det_pos
      (Matrix.PosDef.one.add_posSemidef (hpsd.smul hc_pos.le))
  have hstep1 : Real.logb 2
      (Matrix.det (1 + ((P_T / (4 * σsq) : ℝ) : ℂ) • (H * Q * Qᴴ * Hᴴ))).re ≤
      ∑ s : Fin N_S, Real.logb 2 (1 + P_T * ptilde s * lam s / (4 * σsq)) := by
    change Real.logb 2 (Matrix.det (1 + (c : ℂ) • (H * Q * Qᴴ * Hᴴ))).re ≤ _
    rw [hdet_unitary, hdet_comm, ← show Real.logb 2
        (∏ s : Fin N_S, (1 + c * d ⟨s.1, lt_of_lt_of_le s.2 hST⟩ * ptilde s)) =
        ∑ s : Fin N_S, Real.logb 2 (1 + P_T * ptilde s * lam s / (4 * σsq)) by
      rw [Real.logb, Real.log_prod (fun s _ ↦ (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg (mul_nonneg hc_pos.le (hd_nonneg _)) (hptilde0 s))).ne'), Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Real.logb]; congr 2
      have hsmin : s.1 < min N_R N_T :=
        Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩
      rw [show d ⟨s.1, lt_of_lt_of_le s.2 hST⟩ = lam s by simp only [d, hsmin, ↓reduceDIte, lam]]
      dsimp only [c]; ring, Real.logb, Real.logb]
    refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
    rw [hSigmaMat_mul] at hdet_re_pos ⊢; exact Real.log_le_log hdet_re_pos hdet_le
  let g : Fin N_S → ℝ := fun s ↦ P_T * lam s / (4 * σsq)
  have hg_pos : ∀ s ∈ Finset.univ, 0 < g s := fun s _ ↦ by
    dsimp only [g, lam]; have := sq_pos_of_pos (hσ_pos s); positivity
  have hwf_eq : waterfillingPower N_S lam P_T σsq μ =
      Optimization.waterfillingAlloc (fun _ ↦ 1) g (1 / μ) := by
    ext s
    have hlam_pos : 0 < lam s := sq_pos_of_pos (hσ_pos s)
    simp only [waterfillingPower_apply_of_pos hlam_pos, Optimization.waterfillingAlloc_apply,
      one_div_one_div, g]
    congr 2; field_simp [hPT.ne', hσ.ne', hlam_pos.ne']
  have hopt := Optimization.isMaxOn_waterfillingAlloc_logb (w := fun _ : Fin N_S ↦ (1 : ℝ))
    (g := g) (s := Finset.univ) (P := 1) (lam := 1 / μ) (fun _ _ ↦ zero_lt_one) hg_pos
    (one_div_pos.mpr hμ) (by rw [← Optimization.sum_waterfillingAlloc, ← hwf_eq]; exact hpStar.2)
    (a := ptilde) ⟨fun s _ ↦ hptilde0 s, hptilde_sum⟩
  change ∑ s : Fin N_S, 1 * Real.logb 2 (1 + g s * ptilde s) ≤ ∑ s : Fin N_S,
    1 * Real.logb 2 (1 + g s * Optimization.waterfillingAlloc (fun _ ↦ 1) g (1 / μ) s) at hopt
  rw [← hwf_eq, show (∑ s : Fin N_S, 1 * Real.logb 2 (1 + g s * ptilde s)) =
      ∑ s : Fin N_S, Real.logb 2 (1 + P_T * ptilde s * lam s / (4 * σsq)) from
    Finset.sum_congr rfl fun s _ ↦ by rw [one_mul]; congr 2; dsimp only [g]; ring,
    show (∑ s : Fin N_S, 1 * Real.logb 2 (1 + g s * waterfillingPower N_S lam P_T σsq μ s)) =
      milacCapacity N_S lam (waterfillingPower N_S lam P_T σsq μ) P_T σsq by
    rw [milacCapacity_def]; exact Finset.sum_congr rfl fun s _ ↦ by
      rw [one_mul]; congr 2; dsimp only [g]; ring] at hopt
  exact hstep1.trans hopt

/-- Corollary for the relaxed MiLAC precoding problem under the column-weighted power norm
constraint `∑ i, ∑ s, p s * |Fbar i s|² ≤ 1`. -/
theorem relaxedObjective_le_milacCapacity {N_R N_T N_S : ℕ} {H : Matrix (Fin N_R) (Fin N_T) ℂ}
    {U : Matrix (Fin N_R) (Fin N_R) ℂ} {V : Matrix (Fin N_T) (Fin N_T) ℂ}
    {σ : Fin (min N_R N_T) → ℝ} (hH : H = U * rectDiagSigma σ * Vᴴ)
    (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ)
    (hσ_anti : Antitone σ) (hσ_nonneg : ∀ k : Fin (min N_R N_T), 0 ≤ σ k)
    (hSR : N_S ≤ N_R) (hST : N_S ≤ N_T) (hσ_pos : ∀ s : Fin N_S,
      0 < σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩)
    {Fbar : Matrix (Fin N_T) (Fin N_S) ℂ} {p : Fin N_S → ℝ} (hp_nonneg : ∀ s : Fin N_S, 0 ≤ p s)
    (hFp : ∑ i : Fin N_T, ∑ s : Fin N_S, p s * Complex.normSq (Fbar i s) ≤ 1)
    {P_T σsq μ : ℝ} (hPT : 0 < P_T) (hσ : 0 < σsq) (hμ : 0 < μ)
    (hpStar : IsPowerAllocation (waterfillingPower N_S (fun s : Fin N_S ↦
      (σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩) ^ 2) P_T σsq μ)) :
    let lam : Fin N_S → ℝ := fun s ↦
      (σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩) ^ 2
    mimoMutualInfoBound H (((1 / 2 : ℂ)) • Fbar) p P_T σsq ≤
      milacCapacity N_S lam (waterfillingPower N_S lam P_T σsq μ) P_T σsq := by
  intro lam
  let Q : Matrix (Fin N_T) (Fin N_S) ℂ := Fbar * Matrix.diagonal fun s ↦ (Real.sqrt (p s) : ℂ)
  have hQ_norm : ∑ i : Fin N_T, ∑ s : Fin N_S, Complex.normSq (Q i s) ≤ 1 := by
    simp_rw [show ∀ (i : Fin N_T) (s : Fin N_S),
        Complex.normSq (Q i s) = p s * Complex.normSq (Fbar i s) from fun i s ↦ by
      rw [show Q i s = Fbar i s * (Real.sqrt (p s) : ℂ) by
        simp only [Q, Matrix.mul_apply, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single s]; · simp
        · intro k _ hks; simp [hks]
        · intro hs; exact absurd (Finset.mem_univ s) hs,
        Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (hp_nonneg s), mul_comm]]
    exact hFp
  have hQQH : Q * Qᴴ = Fbar * Matrix.diagonal (fun s : Fin N_S ↦ (p s : ℂ)) * Fbarᴴ := by
    dsimp only [Q]; rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc]
    congr 2; ext s t; by_cases hst : s = t
    · subst hst; simp [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp_nonneg s)]
    · simp [hst]
  rw [show mimoMutualInfoBound H (((1 / 2 : ℂ)) • Fbar) p P_T σsq =
      Real.logb 2 (Matrix.det (1 + ((P_T / (4 * σsq) : ℝ) : ℂ) • (H * Q * Qᴴ * Hᴴ))).re by
    rw [mimoMutualInfoBound_def]; congr 3
    simp only [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Matrix.mul_assoc, hQQH]; congr 1
    rw [show star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) by norm_num,
      show (1 / 2 : ℂ) * (1 / 2 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul]
    exact congr_arg (· • _) (congr_arg Complex.ofReal (by ring))]
  exact logDet_precoder_le_milacCapacity hH hU hV hσ_anti hσ_nonneg hSR hST hσ_pos hQ_norm
    hPT hσ hμ hpStar

/-- Concrete `N_R = 2, N_T = 2, N_S = 2` counterexample showing that relaxing the per-column
unit-norm constraint solely to the Frobenius norm constraint `‖Fbar‖_F² ≤ N_S` allows `I(s, y)`
to strictly exceed `milacCapacity`. -/
theorem relaxedProblem_frobeniusOnly_counterexample :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℂ) (Fbar : Matrix (Fin 2) (Fin 2) ℂ) (p : Fin 2 → ℝ),
      (∑ i : Fin 2, ∑ s : Fin 2, Complex.normSq (Fbar i s) ≤ (2 : ℝ)) ∧ IsPowerAllocation p ∧
      milacCapacity 2 (fun _ ↦ 1) (waterfillingPower 2 (fun _ ↦ 1) 4 1 (3 / 2)) 4 1 <
        mimoMutualInfoBound H (((1 / 2 : ℂ)) • Fbar) p 4 1 := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := 1; let Fbar : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 1, 0]
  let p : Fin 2 → ℝ := ![1, 0]
  refine ⟨H, Fbar, p, by simp [Fbar, Fin.sum_univ_two]; norm_num,
    ⟨fun s ↦ by fin_cases s <;> simp [p], by simp [p, Fin.sum_univ_two]⟩, ?_⟩
  have hcap : milacCapacity 2 (fun _ ↦ 1) (waterfillingPower 2 (fun _ ↦ 1) 4 1 (3 / 2)) 4 1 =
      Real.logb 2 (9 / 4) := by
    rw [milacCapacity_def, Fin.sum_univ_two,
      show waterfillingPower 2 (fun _ ↦ 1) 4 1 (3 / 2) 0 = 1 / 2 by
        rw [waterfillingPower_apply_of_pos zero_lt_one]; norm_num,
      show waterfillingPower 2 (fun _ ↦ 1) 4 1 (3 / 2) 1 = 1 / 2 by
        rw [waterfillingPower_apply_of_pos zero_lt_one]; norm_num,
      show 1 + 4 * (1 / 2 : ℝ) * 1 / (4 * 1) = 3 / 2 by norm_num,
      Real.logb, Real.logb, ← add_div, ← Real.log_mul (by norm_num) (by norm_num)]
    congr 2; norm_num
  have hmi : mimoMutualInfoBound H (((1 / 2 : ℂ)) • Fbar) p 4 1 = Real.logb 2 3 := by
    rw [mimoMutualInfoBound_def]; congr 1
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((4 / 1 : ℝ) : ℂ) •
        (H * (((1 / 2 : ℂ)) • Fbar) * Matrix.diagonal (fun s ↦ (p s : ℂ)) *
          (((1 / 2 : ℂ)) • Fbar)ᴴ * Hᴴ) = !![2, 1; 1, 2] by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [H, Fbar, p, Fin.sum_univ_two, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Matrix.diagonal_apply, Matrix.conjTranspose_apply, Complex.conj_ofNat] <;> norm_num,
      Matrix.det_fin_two]; norm_num
  rw [hcap, hmi, Real.logb, Real.logb]
  exact div_lt_div_of_pos_right
    (Real.log_lt_log (by norm_num) (by norm_num)) (Real.log_pos one_lt_two)

end RelaxedWaterfilling

end Papers.arxiv_2506_05983
