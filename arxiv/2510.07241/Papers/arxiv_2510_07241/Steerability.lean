module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narayan S Iyer, Shraddha Sharma,
   "Quantum-Kaniadakis entropy as a measure of quantum correlations through implicit bounds",
   arXiv:2510.07241 (v1), https://arxiv.org/abs/2510.07241v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07241.QuditStates
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Section 5 & Appendix C: $k$-Copy Steerability and Conditional Quantum Kaniadakis Entropy

This module formalizes Section 5 (`sn-article.tex:591-643`, Eqs. (46)–(52)) and Appendix C
(`sn-article.tex:885-1055`), together with the 1-copy versus superactivation distinction from
Section 2.5.2 (`sn-article.tex:316`), of Narayan S Iyer and Shraddha Sharma,
*Quantum-Kaniadakis entropy as a measure of quantum correlations through implicit bounds*,
`arXiv:2510.07241v1` (`sn-article.tex`).

## Main definitions and results

1. **Conjugate-basis steering correlation and 1-copy projective steerability**:
   - `conjBasisAssemblageCorr_isotropicState`: for every $d \ge 2$, $F \in \mathbb{R}$, and
     unitary basis $U \in U(d)$, Bob's conjugate-basis assemblage correlation on
     `isotropicState d F` equals $(d F + 1)/(d + 1)$.
   - `isProjectivelySteerable_isotropicState_two_of_gt` and
     `isProjectivelySteerable_isotropicState_of_half_lt`: 1-copy projective steerability of
     two-qubit isotropic states above $(1 + 3/\sqrt{2})/4$ and of $d \otimes d$ isotropic states
     ($d \ge 6$) above $\frac{1}{2}$.
2. **Tighter lower bounds on $F$ from negative $\alpha$-CQKE (`sn-article.tex:615`, `632`,
   Appendix C.1–C.2)**:
   - `strictAntiOn_condVonNeumannEntropy_isotropicState`: strict antitonicity of
     $F \mapsto S_0^{\mathcal{K}}(A \mid B)_{\rho_d^{\mathrm{iso}}(F)}$ on $[d^{-2}, 1]$.
   - `half_lt_of_condKaniadakisEntropy_isotropicState_neg`: universal $F > \frac{1}{2}$ lower
     bound for all $d \ge 2$ and $\alpha \in (0, 1)$.
   - `lt_81_div_100_of_condKaniadakisEntropy_isotropicState_two_neg` ($F > 0.81$ at $d = 2$) and
     `lt_33_div_50_of_condKaniadakisEntropy_isotropicState_six_neg` ($F > 0.66$ at $d = 6$,
     Observation 1).
3. **Propositions 7 & 8, superactivation clarification, and Observations 2–3
   (`sn-article.tex:616-642`, `994-1054`)**:
   - `proposition7_twoQubit_isotropic_kCopySteerable` and `proposition7_witness` (Proposition 7).
   - `proposition8_qudit_isotropic_twoCopySteerable` and `proposition8_witness` (Proposition 8).
   - `isProjectivelySteerable_of_condKaniadakisEntropy_isotropicState_neg` and
     `not_hasProjectiveSteeringSuperactivation_of_condKaniadakisEntropy_isotropicState_neg`:
     negative $\alpha$-CQKE at $d = 2$ or $d \ge 6$ already forces 1-copy projective steerability,
     so strict $k$-copy superactivation (`sn-article.tex:316`) does not occur in that regime.
   - `tendsto_condVonNeumannEntropy_isotropicState_div_log_atTop`,
     `eventually_condVonNeumannEntropy_isotropicState_neg_atTop`, and
     `eventually_condVonNeumannEntropy_isotropicState_pos_of_lt_half`: asymptotic $(1 - 2F)\ln d$
     scaling as $\alpha \to 0^+$ and $d \to \infty$, flipping sign at $F = \frac{1}{2}$
     (Observation 3, Figure 4).
   - `eventually_condKaniadakisEntropy_isotropicState_pos_atTop`, `isotropicNegCritThreshold`,
     `tendsto_isotropicNegCritThreshold_atTop`, and
     `counterexample_observation2_unrestricted_dim_monotonicity`: for any fixed
     $\alpha \in (0, 1)$ the critical negativity threshold converges to $1$ as $d \to \infty$,
     with a concrete counterexample ($\alpha = \frac{1}{4} \in (0, 0.3)$, $d_2 = 6 < 625 = d_1$)
     to unrestricted dimension antitonicity in `sn-article.tex:633`.
4. **Section 5 steering thresholds and exact calculations (`sn-article.tex:595-631`, eqs. 46–49,
   51)**:
   - `qbhPrintedThreshold` (eq. 46), `wjdProjectiveThreshold` (eq. 47),
     `barrettPrintedPOVMThreshold`, and `barrettPOVMThreshold` (eq. 48).
   - `wjdProjectiveThreshold_min_k_eq_seven`: exact proof that $k = 7$ is the minimum copy count
     with $(F_{\mathrm{WJD}}(2))^k > F_{\mathrm{WJD}}(2^k)$ (eq. 49).
   - `discrepancy_eq46_k_eq_one`, `discrepancy_line615_three_fifths`,
     `barrettPrintedPOVMThreshold_two`, and `discrepancy_eq51_and_line631`: exact rational
     witnesses documenting the print exponent/harmonic-sum typos and numerical threshold errors in
     `sn-article.tex:596, 606, 615, 628-631`.

All results in this module depend only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_07241

open scoped BigOperators ComplexOrder Kronecker Matrix
open Filter Topology

/-! ### 1. Conjugate-Basis Assemblage Correlation and 1-Copy Projective Steerability -/

private lemma unitary_col_sum_mul_star {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (b : m) :
    ∑ r : m, U.1 r b * star (U.1 r b) = 1 := by
  have hU : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hbb := congrArg (fun M : Matrix m m ℂ ↦ M b b) hU
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using hbb

private lemma conjBasisAssemblageCorr_combo {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (a c : ℝ) (A B : Matrix (m × m) (m × m) ℂ) :
    Matrix.conjBasisAssemblageCorr U ((a : ℂ) • A + (c : ℂ) • (B - A)) =
      a * Matrix.conjBasisAssemblageCorr U A +
        c * (Matrix.conjBasisAssemblageCorr U B - Matrix.conjBasisAssemblageCorr U A) := by
  have hst (b r s : m) :
      Matrix.steeringAssemblage (Matrix.unitaryBasisPVM U)
          ((a : ℂ) • A + (c : ℂ) • (B - A)) b r s =
        (a : ℂ) * Matrix.steeringAssemblage (Matrix.unitaryBasisPVM U) A b r s +
          (c : ℂ) * (Matrix.steeringAssemblage (Matrix.unitaryBasisPVM U) B b r s -
            Matrix.steeringAssemblage (Matrix.unitaryBasisPVM U) A b r s) := by
    simp only [Matrix.steeringAssemblage_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ by ring
  rw [Matrix.conjBasisAssemblageCorr_def, Matrix.conjBasisAssemblageCorr_def,
    Matrix.conjBasisAssemblageCorr_def, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hsum :
      (∑ r : m, ∑ s : m, U.1 r b *
          Matrix.steeringAssemblage (Matrix.unitaryBasisPVM U)
            ((a : ℂ) • A + (c : ℂ) • (B - A)) b r s * star (U.1 s b)) =
        (a : ℂ) * (∑ r : m, ∑ s : m, U.1 r b *
            Matrix.steeringAssemblage (Matrix.unitaryBasisPVM U) A b r s * star (U.1 s b)) +
          (c : ℂ) * ((∑ r : m, ∑ s : m, U.1 r b *
              Matrix.steeringAssemblage (Matrix.unitaryBasisPVM U) B b r s * star (U.1 s b)) -
            (∑ r : m, ∑ s : m, U.1 r b *
              Matrix.steeringAssemblage (Matrix.unitaryBasisPVM U) A b r s *
                star (U.1 s b))) := by
    simp_rw [hst]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hsum]; simp

private lemma conjBasisAssemblageCorr_one {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    Matrix.conjBasisAssemblageCorr U (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) = d := by
  have hst (b r s : Fin d) :
      Matrix.steeringAssemblage (Matrix.unitaryBasisPVM U)
          (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) b r s =
        if r = s then 1 else 0 := by
    rw [Matrix.steeringAssemblage_apply]
    have hrow (k : Fin d) :
        (∑ k' : Fin d, Matrix.unitaryBasisPVM U b k k' *
            (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (k', r) (k, s)) =
          if r = s then U.1 k b * star (U.1 k b) else 0 := by
      rw [Finset.sum_eq_single k]
      · by_cases hrs : r = s <;> simp [hrs, Matrix.unitaryBasisPVM_apply, Matrix.one_apply]
      · intro k' _ hk'; simp [Prod.ext_iff, hk']
      · simp
    simp_rw [hrow]
    by_cases hrs : r = s
    · subst hrs; simp only [↓reduceIte]; exact unitary_col_sum_mul_star U b
    · simp [hrs]
  rw [Matrix.conjBasisAssemblageCorr_def]
  have hb (b : Fin d) :
      RCLike.re (∑ r : Fin d, ∑ s : Fin d, U.1 r b *
          Matrix.steeringAssemblage (Matrix.unitaryBasisPVM U)
            (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) b r s * star (U.1 s b)) = 1 := by
    simp_rw [hst]
    have hr (r : Fin d) :
        (∑ s : Fin d, U.1 r b * (if r = s then (1 : ℂ) else 0) * star (U.1 s b)) =
          U.1 r b * star (U.1 r b) := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hs; simp [hs.symm]
      · simp
    simp_rw [hr, unitary_col_sum_mul_star U b, RCLike.one_re]
  simp_rw [hb]; simp

private lemma conjBasisAssemblageCorr_maxEntangledProj {d : ℕ} (hd : 1 ≤ d)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    Matrix.conjBasisAssemblageCorr U (Matrix.maxEntangledProj (Fin d)) = 1 := by
  have hst (b r s : Fin d) :
      Matrix.steeringAssemblage (Matrix.unitaryBasisPVM U)
          (Matrix.maxEntangledProj (Fin d)) b r s =
        (d : ℂ)⁻¹ * U.1 s b * star (U.1 r b) := by
    rw [Matrix.steeringAssemblage_apply, Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single r]
      · simp only [Matrix.unitaryBasisPVM_apply, Matrix.maxEntangledProj_apply, Fintype.card_fin,
          and_self, ↓reduceIte]; ring
      · intro k' _ hk'; simp [Matrix.maxEntangledProj_apply, hk']
      · simp
    · intro k _ hk
      exact Finset.sum_eq_zero fun k' _ ↦ by simp [Matrix.maxEntangledProj_apply, hk]
    · simp
  rw [Matrix.conjBasisAssemblageCorr_def]
  have hb (b : Fin d) :
      (∑ r : Fin d, ∑ s : Fin d, U.1 r b *
          Matrix.steeringAssemblage (Matrix.unitaryBasisPVM U)
            (Matrix.maxEntangledProj (Fin d)) b r s * star (U.1 s b)) = (d : ℂ)⁻¹ := by
    simp_rw [hst]
    have hfactor :
        (∑ r : Fin d, ∑ s : Fin d,
            U.1 r b * ((d : ℂ)⁻¹ * U.1 s b * star (U.1 r b)) * star (U.1 s b)) =
          (d : ℂ)⁻¹ * ((∑ r : Fin d, U.1 r b * star (U.1 r b)) *
            (∑ s : Fin d, U.1 s b * star (U.1 s b))) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hfactor, unitary_col_sum_mul_star U b]; ring
  simp_rw [hb]
  have hre : RCLike.re ((d : ℂ)⁻¹) = (d : ℝ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]; exact RCLike.ofReal_re _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hre]
  exact mul_inv_cancel₀ (by exact_mod_cast (show d ≠ 0 by omega))

/-- For every dimension $d \ge 2$, real parameter $F$, and unitary basis $U \in U(d)$, Bob's
conjugate-basis steering correlation functional on `isotropicState d F` equals
$(d F + 1) / (d + 1)$. -/
theorem conjBasisAssemblageCorr_isotropicState {d : ℕ} (hd : 2 ≤ d) (F : ℝ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    Matrix.conjBasisAssemblageCorr U (isotropicState d F) =
      ((d : ℝ) * F + 1) / ((d : ℝ) + 1) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_sub_ne : (d : ℝ) - 1 ≠ 0 := by linarith
  have hd_add_ne : (d : ℝ) + 1 ≠ 0 := by linarith
  have hcast :
      isotropicState d F =
        (F : ℂ) • Matrix.maxEntangledProj (Fin d) +
          (((1 - F) / ((d : ℝ) ^ 2 - 1) : ℝ) : ℂ) •
            ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) -
              Matrix.maxEntangledProj (Fin d)) := by
    rw [isotropicState_def]; push_cast; rfl
  rw [hcast, conjBasisAssemblageCorr_combo, conjBasisAssemblageCorr_one U,
    conjBasisAssemblageCorr_maxEntangledProj (by omega) U,
    show (d : ℝ) ^ 2 - 1 = ((d : ℝ) - 1) * ((d : ℝ) + 1) by ring]
  field_simp [hd_sub_ne, hd_add_ne]; ring

/-- Every two-qubit isotropic density matrix with $F > (1 + 3/\sqrt{2}) / 4$ is 1-copy
projectively steerable. -/
theorem isProjectivelySteerable_isotropicState_two_of_gt {F : ℝ}
    (hF : F ∈ Set.Icc (0 : ℝ) 1) (hgt : (1 + 3 * (Real.sqrt 2)⁻¹) / 4 < F) :
    (isotropicState 2 F).IsProjectivelySteerable := by
  rw [Matrix.isProjectivelySteerable_iff]
  refine ⟨isDensityMatrix_isotropicState (by decide) hF,
    Matrix.not_hasProjectiveLHS_fin_two_of_forall_corr_eq
      (fun U ↦ conjBasisAssemblageCorr_isotropicState (by decide) F U) ?_⟩
  push_cast; linarith

/-- For every dimension $d \ge 6$ and $F \in (\frac{1}{2}, 1]$, the two-qudit isotropic density
matrix `isotropicState d F` is 1-copy projectively steerable. -/
theorem isProjectivelySteerable_isotropicState_of_half_lt {d : ℕ} (hd : 6 ≤ d) {F : ℝ}
    (hF : F ∈ Set.Icc (0 : ℝ) 1) (hgt : (2⁻¹ : ℝ) < F) :
    (isotropicState d F).IsProjectivelySteerable := by
  rw [Matrix.isProjectivelySteerable_iff]
  refine ⟨isDensityMatrix_isotropicState (by omega) hF,
    Matrix.not_hasProjectiveLHS_fin_of_forall_corr_eq (by omega)
      (fun U ↦ conjBasisAssemblageCorr_isotropicState (by omega) F U) ?_⟩
  have hd6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hd1_pos : 0 < (d : ℝ) + 1 := by linarith
  have hmid :
      ((d : ℝ) + 2) / (2 * ((d : ℝ) + 1)) < ((d : ℝ) * F + 1) / ((d : ℝ) + 1) := by
    rw [show ((d : ℝ) + 2) / (2 * ((d : ℝ) + 1)) = ((d : ℝ) * 2⁻¹ + 1) / ((d : ℝ) + 1) by
      field_simp [hd1_pos.ne']]
    exact div_lt_div_of_pos_right (by nlinarith) hd1_pos
  refine lt_trans ?_ hmid
  rw [div_lt_div_iff₀ hd_pos (by positivity)]
  have hpoly :
      (Real.sqrt (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1))) ^ 2 <
        (((d : ℝ) + 2) * (d : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    have hid :
        (((d : ℝ) + 2) * (d : ℝ)) ^ 2 - (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1)) ^ 2 =
          ((d : ℝ) - 6) * ((d : ℝ) ^ 3 + 2 * (d : ℝ) ^ 2 + 4 * (d : ℝ) + 24) + 148 := by ring
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hpoly

/-! ### 2. Strict Antitonicity and Tighter Lower Bounds on $F$ from Negative $\alpha$-CQKE -/

/-- For every $d \ge 2$, the conditional von Neumann entropy
$F \mapsto S_0^{\mathcal{K}}(A \mid B)_{\rho_d^{\mathrm{iso}}(F)}$ is strictly decreasing on
$[d^{-2}, 1]$. -/
theorem strictAntiOn_condVonNeumannEntropy_isotropicState {d : ℕ} (hd : 2 ≤ d) :
    StrictAntiOn (fun F : ℝ ↦ Matrix.condKaniadakisEntropy 0 (isotropicState d F))
      (Set.Icc (((d : ℝ) ^ 2)⁻¹) 1) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hd2_pos : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
  let g : ℝ → ℝ := fun F ↦
    Real.negMulLog F + ((d : ℝ) ^ 2 - 1) * Real.negMulLog ((1 - F) / ((d : ℝ) ^ 2 - 1)) -
      Real.log d
  have hg_cont : Continuous g := by
    refine ((Real.continuous_negMulLog.add (continuous_const.mul ?_)).sub continuous_const)
    exact Real.continuous_negMulLog.comp ((continuous_const.sub continuous_id).div_const _)
  have hg_anti : StrictAntiOn g (Set.Icc (((d : ℝ) ^ 2)⁻¹) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hg_cont.continuousOn fun F hF ↦ ?_
    rw [interior_Icc] at hF
    have hF_pos : 0 < F := lt_trans (by positivity) hF.1
    let u : ℝ := (1 - F) / ((d : ℝ) ^ 2 - 1)
    have hu_pos : 0 < u := div_pos (sub_pos.mpr hF.2) hd2_pos
    have hu_deriv : HasDerivAt (fun x : ℝ ↦ (1 - x) / ((d : ℝ) ^ 2 - 1))
        (-(((d : ℝ) ^ 2 - 1)⁻¹)) F := by
      simpa [div_eq_mul_inv, mul_comm] using
        ((hasDerivAt_const F (1 : ℝ)).sub (hasDerivAt_id F)).div_const ((d : ℝ) ^ 2 - 1)
    have hcomp :
        HasDerivAt (fun x : ℝ ↦ ((d : ℝ) ^ 2 - 1) * Real.negMulLog ((1 - x) / ((d : ℝ) ^ 2 - 1)))
          (Real.log u + 1) F := by
      have hc := ((Real.hasDerivAt_negMulLog hu_pos.ne').comp F hu_deriv).const_mul
        ((d : ℝ) ^ 2 - 1)
      have hsimp :
          ((d : ℝ) ^ 2 - 1) * ((-Real.log u - 1) * -(((d : ℝ) ^ 2 - 1)⁻¹)) =
            Real.log u + 1 := by
        field_simp [hd2_pos.ne']; ring
      rwa [hsimp] at hc
    have hg_deriv : HasDerivAt g (Real.log u - Real.log F) F := by
      have hsum := ((Real.hasDerivAt_negMulLog hF_pos.ne').add hcomp).sub
        (hasDerivAt_const F (Real.log d))
      convert hsum using 1; ring
    rw [hg_deriv.deriv, sub_neg]
    refine Real.log_lt_log hu_pos ?_
    rw [div_lt_iff₀ hd2_pos]
    have h1 : 1 < (d : ℝ) ^ 2 * F := by
      have := mul_lt_mul_of_pos_left hF.1 (sq_pos_of_pos hd_pos)
      rwa [mul_inv_cancel₀ (sq_pos_of_pos hd_pos).ne'] at this
    nlinarith
  refine hg_anti.congr fun F hF ↦ ?_
  have hF0 : 0 ≤ F := le_trans (by positivity) hF.1
  exact (condVonNeumannEntropy_isotropicState hd ⟨hF0, hF.2⟩).symm

private lemma lt_of_condVonNeumannEntropy_isotropicState_nonneg_of_neg {d : ℕ} (hd : 2 ≤ d)
    {c F : ℝ} (hc : c ∈ Set.Icc (((d : ℝ) ^ 2)⁻¹) 1) (hF : F ∈ Set.Icc (0 : ℝ) 1)
    (hc0 : 0 ≤ Matrix.condKaniadakisEntropy 0 (isotropicState d c))
    {α : ℝ} (hα : 0 < α) (hneg : Matrix.condKaniadakisEntropy α (isotropicState d F) < 0) :
    c < F := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hF_gt := inv_lt_of_condKaniadakisEntropy_isotropicState_neg hd hF hα hneg
  have hF_mem : F ∈ Set.Icc (((d : ℝ) ^ 2)⁻¹) 1 :=
    ⟨(inv_anti₀ hd_pos (by nlinarith)).trans hF_gt.le, hF.2⟩
  have hB : (isotropicState d F).partialTraceLeft = (Fintype.card (Fin d) : ℂ)⁻¹ • 1 := by
    simpa using partialTraceLeft_isotropicState hd F
  have h0_neg : Matrix.condKaniadakisEntropy 0 (isotropicState d F) < 0 :=
    (isDensityMatrix_isotropicState hd hF).condKaniadakisEntropy_zero_neg_of_neg hB hα.le hneg
  by_contra! hle
  have hanti := (strictAntiOn_condVonNeumannEntropy_isotropicState hd).antitoneOn hF_mem hc hle
  linarith

/-- Universal $\frac{1}{2}$ fidelity lower bound: for every $d \ge 2$, $F \in [0, 1]$, and
$\alpha \in (0, 1)$, if $S_\alpha^{\mathcal{K}}(A \mid B)_{\rho_d^{\mathrm{iso}}(F)} < 0$, then
$F > \frac{1}{2}$. -/
theorem half_lt_of_condKaniadakisEntropy_isotropicState_neg {d : ℕ} (hd : 2 ≤ d) {F : ℝ}
    (hF : F ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hneg : Matrix.condKaniadakisEntropy α (isotropicState d F) < 0) :
    (2⁻¹ : ℝ) < F := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hd2_pos : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hc_mem : (2⁻¹ : ℝ) ∈ Set.Icc (((d : ℝ) ^ 2)⁻¹) 1 :=
    ⟨inv_anti₀ two_pos (by nlinarith), by norm_num⟩
  refine lt_of_condVonNeumannEntropy_isotropicState_nonneg_of_neg hd hc_mem hF ?_ hα.1 hneg
  rw [condVonNeumannEntropy_isotropicState hd ⟨by norm_num, by norm_num⟩,
    Real.negMulLog, Real.negMulLog]
  have harg : (1 - (2⁻¹ : ℝ)) / ((d : ℝ) ^ 2 - 1) = (2 * ((d : ℝ) ^ 2 - 1))⁻¹ := by
    field_simp [hd2_pos.ne']; ring
  rw [harg, Real.log_inv, Real.log_inv]
  have hmul :
      ((d : ℝ) ^ 2 - 1) * (-(2 * ((d : ℝ) ^ 2 - 1))⁻¹ * -Real.log (2 * ((d : ℝ) ^ 2 - 1))) =
        2⁻¹ * Real.log (2 * ((d : ℝ) ^ 2 - 1)) := by
    field_simp [hd2_pos.ne']
  rw [hmul]
  have hrhs :
      Real.log (4 * ((d : ℝ) ^ 2 - 1) / (d : ℝ) ^ 2) =
        Real.log 2 + Real.log (2 * ((d : ℝ) ^ 2 - 1)) - 2 * Real.log d := by
    rw [Real.log_div (by positivity) (by positivity),
      show (4 : ℝ) * ((d : ℝ) ^ 2 - 1) = 2 * (2 * ((d : ℝ) ^ 2 - 1)) by ring,
      Real.log_mul two_ne_zero (by positivity), Real.log_pow, Nat.cast_ofNat]
  have hlog_eq :
      -(2⁻¹ : ℝ) * -Real.log 2 + 2⁻¹ * Real.log (2 * ((d : ℝ) ^ 2 - 1)) - Real.log d =
        2⁻¹ * Real.log (4 * ((d : ℝ) ^ 2 - 1) / (d : ℝ) ^ 2) := by
    rw [hrhs]; ring
  rw [hlog_eq]
  refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
  rw [one_le_div (sq_pos_of_pos hd_pos)]
  nlinarith

/-- Two-qubit $0.81$ lower bound: for every $F \in [0, 1]$ and $\alpha \in (0, 1)$, if
$S_\alpha^{\mathcal{K}}(A \mid B)_{\rho_2^{\mathrm{iso}}(F)} < 0$, then $F > \frac{81}{100}$. -/
theorem lt_81_div_100_of_condKaniadakisEntropy_isotropicState_two_neg {F : ℝ}
    (hF : F ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hneg : Matrix.condKaniadakisEntropy α (isotropicState 2 F) < 0) :
    (81 / 100 : ℝ) < F := by
  have hc_mem : (81 / 100 : ℝ) ∈ Set.Icc (((2 : ℝ) ^ 2)⁻¹) 1 := ⟨by norm_num, by norm_num⟩
  refine lt_of_condVonNeumannEntropy_isotropicState_nonneg_of_neg (by decide) hc_mem hF ?_
    hα.1 hneg
  rw [condVonNeumannEntropy_isotropicState (by decide) ⟨by norm_num, by norm_num⟩,
    Real.negMulLog, Real.negMulLog]
  push_cast
  rw [show ((2 : ℝ) ^ 2 - 1) = 3 by norm_num,
    show (1 - (81 / 100 : ℝ)) / 3 = 19 / 300 by norm_num]
  have hid :
      -(81 / 100 : ℝ) * Real.log (81 / 100) + 3 * (-(19 / 300 : ℝ) * Real.log (19 / 300)) -
          Real.log 2 =
        (100 : ℝ)⁻¹ *
          (Real.log ((50 : ℝ) ^ 100) - Real.log ((3 : ℝ) ^ 152 * 3 ^ 153 * 19 ^ 19)) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      show (81 : ℝ) = 3 ^ 4 by norm_num, show (100 : ℝ) = 2 * 50 by norm_num,
      show (300 : ℝ) = 2 * (3 * 50) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    simp only [Real.log_pow, Nat.cast_ofNat]
    ring
  rw [hid]
  exact mul_nonneg (by norm_num)
    (sub_nonneg.mpr (Real.log_lt_log (by positivity) (by norm_num)).le)

/-- Six-dimensional $0.66$ lower bound: for every $F \in [0, 1]$ and $\alpha \in (0, 1)$, if
$S_\alpha^{\mathcal{K}}(A \mid B)_{\rho_6^{\mathrm{iso}}(F)} < 0$, then $F > \frac{33}{50}$. -/
theorem lt_33_div_50_of_condKaniadakisEntropy_isotropicState_six_neg {F : ℝ}
    (hF : F ∈ Set.Icc (0 : ℝ) 1) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hneg : Matrix.condKaniadakisEntropy α (isotropicState 6 F) < 0) :
    (33 / 50 : ℝ) < F := by
  have hc_mem : (33 / 50 : ℝ) ∈ Set.Icc (((6 : ℝ) ^ 2)⁻¹) 1 := ⟨by norm_num, by norm_num⟩
  refine lt_of_condVonNeumannEntropy_isotropicState_nonneg_of_neg (by decide) hc_mem hF ?_
    hα.1 hneg
  rw [condVonNeumannEntropy_isotropicState (by decide) ⟨by norm_num, by norm_num⟩,
    Real.negMulLog, Real.negMulLog]
  push_cast
  rw [show ((6 : ℝ) ^ 2 - 1) = 35 by norm_num,
    show (1 - (33 / 50 : ℝ)) / 35 = 17 / (50 * 35) by norm_num]
  have hid :
      -(33 / 50 : ℝ) * Real.log (33 / 50) +
          35 * (-(17 / (50 * 35) : ℝ) * Real.log (17 / (50 * 35))) - Real.log 6 =
        (50 : ℝ)⁻¹ *
          (Real.log ((50 : ℝ) ^ 50 * 35 ^ 17) - Real.log ((6 : ℝ) ^ 50 * 33 ^ 33 * 17 ^ 17)) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    simp only [Real.log_pow, Nat.cast_ofNat]
    ring
  rw [hid]
  exact mul_nonneg (by norm_num)
    (sub_nonneg.mpr (Real.log_lt_log (by positivity) (by norm_num)).le)

/-! ### 3. Propositions 7 & 8, Superactivation Clarification, and Observations 2–3 -/

private lemma one_add_three_inv_sqrt_two_div_four_lt_81_div_100 :
    (1 + 3 * (Real.sqrt 2)⁻¹) / 4 < (81 / 100 : ℝ) := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hgt : (75 / 56 : ℝ) < Real.sqrt 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 hsqrt_pos.le ?_
    rw [Real.sq_sqrt two_pos.le]; norm_num
  have hinv : (Real.sqrt 2)⁻¹ < (56 / 75 : ℝ) := by
    simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 75 / 56) hgt
  linarith

private lemma rpow_sq_kaniadakis_half {t : ℝ} (ht : 0 < t) :
    (t ^ 2) ^ (1 - (2⁻¹ : ℝ)) - (t ^ 2) ^ (1 + (2⁻¹ : ℝ)) = t - t ^ 3 := by
  have h1 : (t ^ 2) ^ (1 - (2⁻¹ : ℝ)) = t := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]; norm_num
  have h2 : (t ^ 2) ^ (1 + (2⁻¹ : ℝ)) = t ^ 3 := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]; norm_num
  rw [h1, h2]

private lemma mul_inv_kaniadakis_half {a : ℝ} (ha : 0 < a) :
    a * ((a⁻¹) ^ (1 - (2⁻¹ : ℝ)) - (a⁻¹) ^ (1 + (2⁻¹ : ℝ))) = (a - 1) * (Real.sqrt a)⁻¹ := by
  have hsqrt : (a⁻¹) ^ (2⁻¹ : ℝ) = (Real.sqrt a)⁻¹ := by
    rw [show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  have h1 : (a⁻¹) ^ (1 - (2⁻¹ : ℝ)) = (Real.sqrt a)⁻¹ := by
    rw [show (1 - (2⁻¹ : ℝ)) = 2⁻¹ by norm_num, hsqrt]
  have h2 : (a⁻¹) ^ (1 + (2⁻¹ : ℝ)) = a⁻¹ * (Real.sqrt a)⁻¹ := by
    rw [Real.rpow_add (inv_pos.mpr ha), Real.rpow_one, hsqrt]
  rw [h1, h2]
  field_simp [ha.ne', (Real.sqrt_pos.mpr ha).ne']

/-- **Two-Qubit Isotropic $k$-Copy Projective Steerability from Negative $\alpha$-CQKE**: for all
$k \ge 7$, $\alpha \in (0, 1)$, and $F \in [0, 1]$, negative conditional quantum Kaniadakis
entropy of `isotropicState 2 F` implies $k$-copy projective steerability. -/
theorem proposition7_twoQubit_isotropic_kCopySteerable {k : ℕ} (hk : 7 ≤ k)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {F : ℝ} (hF : F ∈ Set.Icc (0 : ℝ) 1)
    (hneg : Matrix.condKaniadakisEntropy α (isotropicState 2 F) < 0) :
    Matrix.IsKCopyProjectivelySteerable k (isotropicState 2 F) := by
  have h81 := lt_81_div_100_of_condKaniadakisEntropy_isotropicState_two_neg hF hα hneg
  have hst := isProjectivelySteerable_isotropicState_two_of_gt hF
    (lt_trans one_add_three_inv_sqrt_two_div_four_lt_81_div_100 h81)
  exact hst.isKCopyProjectivelySteerable (by omega)

/-- **Full-Rank Intended-Domain Witness ($k = 7, d = 2$)**: at $k = 7$, $\alpha = \frac{1}{2}$,
and $F = (47/49)^2 \in (0, 1)$, `isotropicState 2 F` is a strictly positive-eigenvalue density
matrix with negative conditional Kaniadakis entropy that is $7$-copy projectively steerable. -/
theorem proposition7_witness :
    ∃ (k : ℕ) (α F : ℝ),
      7 ≤ k ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧ F ∈ Set.Ioo (0 : ℝ) 1 ∧
      (isotropicState 2 F).IsDensityMatrix ∧
      Matrix.condKaniadakisEntropy α (isotropicState 2 F) < 0 ∧
      Matrix.IsKCopyProjectivelySteerable k (isotropicState 2 F) := by
  have hF_Ioo : ((47 / 49 : ℝ) ^ 2) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hα_Ioo : (2⁻¹ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hneg : Matrix.condKaniadakisEntropy 2⁻¹ (isotropicState 2 ((47 / 49 : ℝ) ^ 2)) < 0 := by
    rw [condKaniadakisEntropy_isotropicState_of_mem_Ioo (by decide) hF_Ioo (by norm_num)]
    push_cast
    rw [show (1 - (47 / 49 : ℝ) ^ 2) / ((2 : ℝ) ^ 2 - 1) = (8 / 49 : ℝ) ^ 2 by norm_num,
      rpow_sq_kaniadakis_half (by norm_num : (0 : ℝ) < 47 / 49),
      rpow_sq_kaniadakis_half (by norm_num : (0 : ℝ) < 8 / 49),
      mul_inv_kaniadakis_half two_pos]
    have hinv_gt : (65112 / 117649 : ℝ) < (2 - 1) * (Real.sqrt 2)⁻¹ := by
      have hlt : Real.sqrt 2 < (117649 / 65112 : ℝ) := by
        refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
        rw [Real.sq_sqrt two_pos.le]; norm_num
      have hinv := inv_strictAnti₀ (Real.sqrt_pos.mpr two_pos) hlt
      norm_num at hinv ⊢; linarith
    linarith
  exact ⟨7, 2⁻¹, (47 / 49 : ℝ) ^ 2, le_rfl, hα_Ioo, hF_Ioo,
    isDensityMatrix_isotropicState (by decide) ⟨hF_Ioo.1.le, hF_Ioo.2.le⟩, hneg,
    proposition7_twoQubit_isotropic_kCopySteerable le_rfl hα_Ioo ⟨hF_Ioo.1.le, hF_Ioo.2.le⟩ hneg⟩

/-- **Two-Qudit Isotropic $2$-Copy Projective Steerability from Negative $\alpha$-CQKE**: for all
$d \ge 6$, $\alpha \in (0, 1)$, and $F \in [0, 1]$, negative conditional quantum Kaniadakis
entropy of `isotropicState d F` implies $2$-copy projective steerability. -/
theorem proposition8_qudit_isotropic_twoCopySteerable {d : ℕ} (hd : 6 ≤ d)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {F : ℝ} (hF : F ∈ Set.Icc (0 : ℝ) 1)
    (hneg : Matrix.condKaniadakisEntropy α (isotropicState d F) < 0) :
    Matrix.IsKCopyProjectivelySteerable 2 (isotropicState d F) := by
  have hhalf := half_lt_of_condKaniadakisEntropy_isotropicState_neg (by omega) hF hα hneg
  have hst := isProjectivelySteerable_isotropicState_of_half_lt hd hF hhalf
  exact hst.isKCopyProjectivelySteerable (by decide)

/-- **Full-Rank Intended-Domain Witness ($d = 6, k = 2$)**: at $d = 6$, $\alpha = \frac{1}{2}$,
and $F = (139/141)^2 \in (0, 1)$, `isotropicState 6 F` is a strictly positive-eigenvalue density
matrix with negative conditional Kaniadakis entropy that is $2$-copy projectively steerable. -/
theorem proposition8_witness :
    ∃ (d : ℕ) (α F : ℝ),
      6 ≤ d ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧ F ∈ Set.Ioo (0 : ℝ) 1 ∧
      (isotropicState d F).IsDensityMatrix ∧
      Matrix.condKaniadakisEntropy α (isotropicState d F) < 0 ∧
      Matrix.IsKCopyProjectivelySteerable 2 (isotropicState d F) := by
  have hF_Ioo : ((139 / 141 : ℝ) ^ 2) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hα_Ioo : (2⁻¹ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hneg : Matrix.condKaniadakisEntropy 2⁻¹ (isotropicState 6 ((139 / 141 : ℝ) ^ 2)) < 0 := by
    rw [condKaniadakisEntropy_isotropicState_of_mem_Ioo (by decide) hF_Ioo (by norm_num)]
    push_cast
    rw [show (1 - (139 / 141 : ℝ) ^ 2) / ((6 : ℝ) ^ 2 - 1) = (4 / 141 : ℝ) ^ 2 by norm_num,
      rpow_sq_kaniadakis_half (by norm_num : (0 : ℝ) < 139 / 141),
      rpow_sq_kaniadakis_half (by norm_num : (0 : ℝ) < 4 / 141),
      mul_inv_kaniadakis_half (by norm_num : (0 : ℝ) < 6)]
    have hinv_gt : (3 / 2 : ℝ) < (6 - 1) * (Real.sqrt 6)⁻¹ := by
      have hlt : Real.sqrt 6 < (10 / 3 : ℝ) := by
        refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      have hinv := inv_strictAnti₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)) hlt
      norm_num at hinv ⊢; linarith
    linarith
  exact ⟨6, 2⁻¹, (139 / 141 : ℝ) ^ 2, le_rfl, hα_Ioo, hF_Ioo,
    isDensityMatrix_isotropicState (by decide) ⟨hF_Ioo.1.le, hF_Ioo.2.le⟩, hneg,
    proposition8_qudit_isotropic_twoCopySteerable le_rfl hα_Ioo ⟨hF_Ioo.1.le, hF_Ioo.2.le⟩ hneg⟩

/-- **Already 1-Copy Projectively Steerable**: for $d = 2$ or $d \ge 6$, $\alpha \in (0, 1)$, and
$F \in [0, 1]$, negativity of $S_\alpha^{\mathcal{K}}(A \mid B)_{\rho_d^{\mathrm{iso}}(F)}$
already implies 1-copy projective steerability of `isotropicState d F`. -/
theorem isProjectivelySteerable_of_condKaniadakisEntropy_isotropicState_neg {d : ℕ}
    (hd : d = 2 ∨ 6 ≤ d) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {F : ℝ}
    (hF : F ∈ Set.Icc (0 : ℝ) 1)
    (hneg : Matrix.condKaniadakisEntropy α (isotropicState d F) < 0) :
    (isotropicState d F).IsProjectivelySteerable := by
  rcases hd with rfl | hd6
  · exact isProjectivelySteerable_isotropicState_two_of_gt hF
      (lt_trans one_add_three_inv_sqrt_two_div_four_lt_81_div_100
        (lt_81_div_100_of_condKaniadakisEntropy_isotropicState_two_neg hF hα hneg))
  · exact isProjectivelySteerable_isotropicState_of_half_lt hd6 hF
      (half_lt_of_condKaniadakisEntropy_isotropicState_neg (by omega) hF hα hneg)

/-- **Absence of Strict Steering Superactivation under Negative $\alpha$-CQKE**: for $d = 2$ or
$d \ge 6$, any $k \in \mathbb{N}$, $\alpha \in (0, 1)$, and $F \in [0, 1]$, negative conditional
quantum Kaniadakis entropy precludes strict $k$-copy projective steering superactivation because
the single-copy state `isotropicState d F` already admits no projective LHS model. -/
theorem not_hasProjectiveSteeringSuperactivation_of_condKaniadakisEntropy_isotropicState_neg
    {d : ℕ} (hd : d = 2 ∨ 6 ≤ d) (k : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {F : ℝ}
    (hF : F ∈ Set.Icc (0 : ℝ) 1)
    (hneg : Matrix.condKaniadakisEntropy α (isotropicState d F) < 0) :
    ¬ Matrix.HasProjectiveSteeringSuperactivation k (isotropicState d F) := by
  have hst := isProjectivelySteerable_of_condKaniadakisEntropy_isotropicState_neg hd hα hF hneg
  rw [Matrix.isProjectivelySteerable_iff] at hst
  rw [Matrix.hasProjectiveSteeringSuperactivation_iff]
  exact fun ⟨_, hLHS, _⟩ ↦ hst.2 hLHS

/-- **Asymptotic Sign-Reversal Law at $F = \frac{1}{2}$**: for every $F \in (0, 1)$, as
$d \to \infty$, $S_0^{\mathcal{K}}(A \mid B)_{\rho_d^{\mathrm{iso}}(F)} / \ln d$ converges to
$1 - 2F$. -/
theorem tendsto_condVonNeumannEntropy_isotropicState_div_log_atTop {F : ℝ}
    (hF : F ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto
      (fun d : ℕ ↦ Matrix.condKaniadakisEntropy 0 (isotropicState d F) / Real.log d)
      Filter.atTop (nhds (1 - 2 * F)) := by
  let C : ℝ := Real.negMulLog F + Real.negMulLog (1 - F)
  have hlog_atTop : Filter.Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_log : Filter.Tendsto (fun d : ℕ ↦ (Real.log (d : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hlog_atTop
  have hsq_atTop : Filter.Tendsto (fun d : ℕ ↦ (d : ℝ) ^ 2) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have h1_sub : Filter.Tendsto (fun d : ℕ ↦ 1 - ((d : ℝ) ^ 2)⁻¹) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hsq_atTop)
  have hlog_rem :
      Filter.Tendsto (fun d : ℕ ↦ Real.log (1 - ((d : ℝ) ^ 2)⁻¹)) Filter.atTop (nhds 0) := by
    have h0 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1_sub
    simpa [Function.comp_def] using h0
  have hlim :
      Filter.Tendsto
        (fun d : ℕ ↦
          C * (Real.log (d : ℝ))⁻¹ +
            (1 - F) * (Real.log (1 - ((d : ℝ) ^ 2)⁻¹) * (Real.log (d : ℝ))⁻¹) + (1 - 2 * F))
        Filter.atTop (nhds (1 - 2 * F)) := by
    have h1 : Filter.Tendsto (fun d : ℕ ↦ C * (Real.log (d : ℝ))⁻¹) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hinv_log
    have h2 :
        Filter.Tendsto
          (fun d : ℕ ↦ (1 - F) * (Real.log (1 - ((d : ℝ) ^ 2)⁻¹) * (Real.log (d : ℝ))⁻¹))
          Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (hlog_rem.mul hinv_log)
    simpa using (h1.add h2).add tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with d hd
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hd2_pos : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have h1F_pos : 0 < 1 - F := sub_pos.mpr hF.2
  rw [condVonNeumannEntropy_isotropicState hd ⟨hF.1.le, hF.2.le⟩]
  have hterm :
      ((d : ℝ) ^ 2 - 1) * Real.negMulLog ((1 - F) / ((d : ℝ) ^ 2 - 1)) =
        Real.negMulLog (1 - F) + (1 - F) * Real.log ((d : ℝ) ^ 2 - 1) := by
    simp only [Real.negMulLog, Real.log_div h1F_pos.ne' hd2_pos.ne']
    field_simp [hd2_pos.ne']; ring
  have hlog_d2 :
      Real.log ((d : ℝ) ^ 2 - 1) = 2 * Real.log (d : ℝ) + Real.log (1 - ((d : ℝ) ^ 2)⁻¹) := by
    have hfac : (d : ℝ) ^ 2 - 1 = (d : ℝ) ^ 2 * (1 - ((d : ℝ) ^ 2)⁻¹) := by
      field_simp [(sq_pos_of_pos hd_pos).ne']
    have hrem_pos : 0 < 1 - ((d : ℝ) ^ 2)⁻¹ := by
      rw [sub_pos, inv_lt_one_iff₀]; right; nlinarith
    rw [hfac, Real.log_mul (sq_pos_of_pos hd_pos).ne' hrem_pos.ne', Real.log_pow, Nat.cast_ofNat]
  rw [hterm, hlog_d2]
  simp only [C, div_eq_mul_inv]
  field_simp [hlog_pos.ne']; ring

/-- For every $F \in (\frac{1}{2}, 1)$, the conditional von Neumann entropy
$S_0^{\mathcal{K}}(A \mid B)_{\rho_d^{\mathrm{iso}}(F)}$ is eventually strictly negative as
$d \to \infty$. -/
theorem eventually_condVonNeumannEntropy_isotropicState_neg_atTop {F : ℝ}
    (hF : F ∈ Set.Ioo (2⁻¹ : ℝ) 1) :
    ∀ᶠ d : ℕ in Filter.atTop, Matrix.condKaniadakisEntropy 0 (isotropicState d F) < 0 := by
  have hF01 : F ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans (by norm_num) hF.1, hF.2⟩
  have hlim := tendsto_condVonNeumannEntropy_isotropicState_div_log_atTop hF01
  have hlt : 1 - 2 * F < 0 := by linarith [hF.1]
  filter_upwards [hlim.eventually (gt_mem_nhds hlt), Filter.eventually_ge_atTop 2] with d hdiv hd
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  exact ((div_neg_iff.mp hdiv).resolve_left fun ⟨_, hlt_log⟩ ↦ by linarith).1

/-- For every $F \in [0, \frac{1}{2})$, the conditional von Neumann entropy
$S_0^{\mathcal{K}}(A \mid B)_{\rho_d^{\mathrm{iso}}(F)}$ is eventually strictly positive as
$d \to \infty$. -/
theorem eventually_condVonNeumannEntropy_isotropicState_pos_of_lt_half {F : ℝ}
    (hF : F ∈ Set.Ico (0 : ℝ) (2⁻¹ : ℝ)) :
    ∀ᶠ d : ℕ in Filter.atTop, 0 < Matrix.condKaniadakisEntropy 0 (isotropicState d F) := by
  rcases hF.1.eq_or_lt with rfl | hF_pos
  · filter_upwards [Filter.eventually_ge_atTop 2] with d hd
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd_pos : 0 < (d : ℝ) := by linarith
    have hd2_pos : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
    rw [condVonNeumannEntropy_isotropicState hd ⟨le_rfl, zero_le_one⟩, Real.negMulLog_zero,
      zero_add, Real.negMulLog, show (1 - (0 : ℝ)) / ((d : ℝ) ^ 2 - 1) =
        ((d : ℝ) ^ 2 - 1)⁻¹ by ring, Real.log_inv, mul_neg, neg_mul, neg_neg,
      ← mul_assoc, mul_inv_cancel₀ hd2_pos.ne', one_mul, sub_pos]
    exact Real.log_lt_log hd_pos (by nlinarith)
  · have hF01 : F ∈ Set.Ioo (0 : ℝ) 1 := ⟨hF_pos, hF.2.trans (by norm_num)⟩
    have hlim := tendsto_condVonNeumannEntropy_isotropicState_div_log_atTop hF01
    have hgt : 0 < 1 - 2 * F := by linarith [hF.2]
    filter_upwards [hlim.eventually (lt_mem_nhds hgt), Filter.eventually_ge_atTop 2] with d hdiv hd
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
    exact ((div_pos_iff.mp hdiv).resolve_right fun ⟨_, hlt_log⟩ ↦ by linarith).1

private lemma kaniadakis_isotropic_lower_bound_of_le {d : ℕ} (hd : 2 ≤ d) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {c F : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1)
    (hF : F ∈ Set.Icc (0 : ℝ) c) :
    (2 * α)⁻¹ *
        (((1 - c) ^ (1 - α) * ((d : ℝ) ^ 2 - 1) ^ α - 1) - (d : ℝ) ^ α) ≤
      Matrix.condKaniadakisEntropy α (isotropicState d F) := by
  have hα_pos : 0 < α := hα.1
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hd2_pos : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hF01 : F ∈ Set.Icc (0 : ℝ) 1 := ⟨hF.1, hF.2.trans hc.2.le⟩
  have h1F_pos : 0 < 1 - F := by linarith [hF.2, hc.2]
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc.2
  let u : ℝ := (1 - F) / ((d : ℝ) ^ 2 - 1)
  have hu_pos : 0 < u := div_pos h1F_pos hd2_pos
  have hu_le_one : u ≤ 1 := (div_le_one hd2_pos).mpr (by nlinarith [hF.1])
  have hKF_nonneg : 0 ≤ InformationTheory.kaniadakisKernel α F := by
    rcases hF.1.eq_or_lt with rfl | hF_pos
    · simp
    · rw [InformationTheory.kaniadakisKernel_of_pos α hF_pos, sub_nonneg]
      exact Real.rpow_le_rpow_of_exponent_ge hF_pos hF01.2 (by linarith)
  have hu_term :
      (1 - c) ^ (1 - α) * ((d : ℝ) ^ 2 - 1) ^ α - 1 ≤
        ((d : ℝ) ^ 2 - 1) * InformationTheory.kaniadakisKernel α u := by
    rw [InformationTheory.kaniadakisKernel_of_pos α hu_pos, mul_sub]
    have hpos_part :
        ((d : ℝ) ^ 2 - 1) * u ^ (1 - α) = (1 - F) ^ (1 - α) * ((d : ℝ) ^ 2 - 1) ^ α := by
      rw [show u = (1 - F) / ((d : ℝ) ^ 2 - 1) from rfl,
        Real.div_rpow h1F_pos.le hd2_pos.le, div_eq_mul_inv, ← Real.rpow_neg hd2_pos.le]
      calc
        ((d : ℝ) ^ 2 - 1) * ((1 - F) ^ (1 - α) * ((d : ℝ) ^ 2 - 1) ^ (-(1 - α)))
            = (1 - F) ^ (1 - α) *
                (((d : ℝ) ^ 2 - 1) ^ (1 : ℝ) * ((d : ℝ) ^ 2 - 1) ^ (α - 1)) := by
              rw [Real.rpow_one, show -(1 - α) = α - 1 by ring]; ring
        _ = (1 - F) ^ (1 - α) * ((d : ℝ) ^ 2 - 1) ^ α := by
              rw [← Real.rpow_add hd2_pos, show (1 : ℝ) + (α - 1) = α by ring]
    have hmon : (1 - c) ^ (1 - α) ≤ (1 - F) ^ (1 - α) :=
      Real.rpow_le_rpow h1c_pos.le (by linarith [hF.2]) (by linarith [hα.2])
    have hneg_part : ((d : ℝ) ^ 2 - 1) * u ^ (1 + α) ≤ 1 := by
      have hsplit : u ^ (1 + α) = u * u ^ α := by rw [Real.rpow_add hu_pos, Real.rpow_one]
      have hmul_u : ((d : ℝ) ^ 2 - 1) * u = 1 - F := mul_div_cancel₀ _ hd2_pos.ne'
      have hu_α : u ^ α ≤ 1 := Real.rpow_le_one hu_pos.le hu_le_one hα_pos.le
      calc
        ((d : ℝ) ^ 2 - 1) * u ^ (1 + α) = (1 - F) * u ^ α := by rw [hsplit, ← mul_assoc, hmul_u]
        _ ≤ 1 * 1 := mul_le_mul (by linarith [hF.1]) hu_α (by positivity) zero_le_one
        _ = 1 := one_mul 1
    rw [hpos_part]
    nlinarith [mul_le_mul_of_nonneg_right hmon (Real.rpow_nonneg hd2_pos.le α)]
  have hd_term :
      (d : ℝ) * InformationTheory.kaniadakisKernel α ((d : ℝ)⁻¹) ≤ (d : ℝ) ^ α := by
    rw [InformationTheory.kaniadakisKernel_of_pos α (inv_pos.mpr hd_pos), mul_sub]
    have h1 : (d : ℝ) * ((d : ℝ)⁻¹) ^ (1 - α) = (d : ℝ) ^ α := by
      rw [Real.inv_rpow hd_pos.le, ← Real.rpow_neg hd_pos.le]
      calc
        (d : ℝ) * (d : ℝ) ^ (-(1 - α)) = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (α - 1) := by
          rw [Real.rpow_one, show -(1 - α) = α - 1 by ring]
        _ = (d : ℝ) ^ α := by rw [← Real.rpow_add hd_pos, show (1 : ℝ) + (α - 1) = α by ring]
    have h2 : 0 ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ (1 + α) := by positivity
    linarith
  rw [condKaniadakisEntropy_isotropicState hd hF01 hα_pos.ne']
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma eventually_forall_Icc_condKaniadakisEntropy_pos {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    ∀ᶠ d : ℕ in Filter.atTop,
      ∀ F ∈ Set.Icc (0 : ℝ) c, 0 < Matrix.condKaniadakisEntropy α (isotropicState d F) := by
  have hα_pos : 0 < α := hα.1
  have h1c_pos : 0 < (1 - c) ^ (1 - α) := Real.rpow_pos_of_pos (sub_pos.mpr hc.2) _
  have hrpow_sub :
      Filter.Tendsto (fun d : ℕ ↦ ((d : ℝ) - 1) ^ α) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hα_pos).comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)
  have hrpow_d : Filter.Tendsto (fun d : ℕ ↦ (d : ℝ) ^ α) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 2,
      hrpow_sub.eventually_gt_atTop (2 / (1 - c) ^ (1 - α)),
      hrpow_d.eventually_gt_atTop 1] with d hd hsub hdα F hF
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hd1_nonneg : 0 ≤ (d : ℝ) - 1 := by linarith
  have hfac_le : ((d : ℝ) - 1) ^ α * (d : ℝ) ^ α ≤ ((d : ℝ) ^ 2 - 1) ^ α := by
    rw [← Real.mul_rpow hd1_nonneg hd_pos.le]
    exact Real.rpow_le_rpow (mul_nonneg hd1_nonneg hd_pos.le) (by nlinarith) hα_pos.le
  have hcoef_gt : 2 < (1 - c) ^ (1 - α) * ((d : ℝ) - 1) ^ α :=
    (div_lt_iff₀' h1c_pos).mp hsub
  have hinner_pos :
      0 < ((1 - c) ^ (1 - α) * ((d : ℝ) ^ 2 - 1) ^ α - 1) - (d : ℝ) ^ α := by
    have hmul_le :
        (1 - c) ^ (1 - α) * (((d : ℝ) - 1) ^ α * (d : ℝ) ^ α) ≤
          (1 - c) ^ (1 - α) * ((d : ℝ) ^ 2 - 1) ^ α :=
      mul_le_mul_of_nonneg_left hfac_le h1c_pos.le
    nlinarith
  exact lt_of_lt_of_le (mul_pos (inv_pos.mpr (by positivity)) hinner_pos)
    (kaniadakis_isotropic_lower_bound_of_le hd hα hc hF)

/-- For any fixed $\alpha \in (0, 1)$ and fixed $F \in [0, 1)$, the conditional quantum Kaniadakis
entropy $S_\alpha^{\mathcal{K}}(A \mid B)_{\rho_d^{\mathrm{iso}}(F)}$ is eventually strictly
positive as $d \to \infty$. -/
theorem eventually_condKaniadakisEntropy_isotropicState_pos_atTop {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {F : ℝ} (hF : F ∈ Set.Ico (0 : ℝ) 1) :
    ∀ᶠ d : ℕ in Filter.atTop, 0 < Matrix.condKaniadakisEntropy α (isotropicState d F) := by
  filter_upwards [eventually_forall_Icc_condKaniadakisEntropy_pos hα hF] with d hd
  exact hd F ⟨hF.1, le_rfl⟩

/-- The critical fidelity threshold $\epsilon(d, \alpha) = \inf\{F \in [0, 1] \mid
S_\alpha^{\mathcal{K}}(A \mid B)_{\rho_d^{\mathrm{iso}}(F)} < 0\}$ above which the $d \otimes d$
isotropic state has negative conditional quantum Kaniadakis $\alpha$-entropy. -/
def isotropicNegCritThreshold (d : ℕ) (α : ℝ) : ℝ :=
  sInf {F ∈ Set.Icc (0 : ℝ) 1 | Matrix.condKaniadakisEntropy α (isotropicState d F) < 0}

/-- Definitional expansion of `isotropicNegCritThreshold`. -/
theorem isotropicNegCritThreshold_def (d : ℕ) (α : ℝ) :
    isotropicNegCritThreshold d α =
      sInf {F ∈ Set.Icc (0 : ℝ) 1 | Matrix.condKaniadakisEntropy α (isotropicState d F) < 0} := by
  rfl

private lemma one_mem_isotropicNegSet {d : ℕ} (hd : 2 ≤ d) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (1 : ℝ) ∈ {F ∈ Set.Icc (0 : ℝ) 1 |
      Matrix.condKaniadakisEntropy α (isotropicState d F) < 0} := by
  refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
  have hα_pos : 0 < α := hα.1
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  rw [condKaniadakisEntropy_isotropicState hd ⟨zero_le_one, le_rfl⟩ hα_pos.ne', sub_self,
    zero_div, InformationTheory.kaniadakisKernel_one, InformationTheory.kaniadakisKernel_zero,
    mul_zero, add_zero, zero_sub, mul_neg]
  refine neg_lt_zero.mpr (mul_pos (inv_pos.mpr (by positivity)) (mul_pos hd_pos ?_))
  rw [InformationTheory.kaniadakisKernel_of_pos α (inv_pos.mpr hd_pos), sub_pos]
  exact Real.rpow_lt_rpow_of_exponent_gt (inv_pos.mpr hd_pos)
    ((inv_lt_one_iff₀).mpr (Or.inr (by linarith))) (by linarith)

/-- For every fixed $\alpha \in (0, 1)$, the critical negativity threshold
`isotropicNegCritThreshold d α` converges to $1$ as $d \to \infty$. -/
theorem tendsto_isotropicNegCritThreshold_atTop {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun d : ℕ ↦ isotropicNegCritThreshold d α) Filter.atTop (nhds 1) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · let c : ℝ := max 0 ((b + 1) / 2)
    have hc : c ∈ Set.Ico (0 : ℝ) 1 := ⟨le_max_left _ _, max_lt zero_lt_one (by linarith)⟩
    have hbc : b < c := lt_of_lt_of_le (by linarith) (le_max_right 0 ((b + 1) / 2))
    filter_upwards [Filter.eventually_ge_atTop 2,
        eventually_forall_Icc_condKaniadakisEntropy_pos hα hc] with d hd hpos
    have hle : c ≤ isotropicNegCritThreshold d α := by
      rw [isotropicNegCritThreshold_def]
      refine le_csInf ⟨1, one_mem_isotropicNegSet hd hα⟩ fun F ⟨hF01, hFneg⟩ ↦ ?_
      by_contra! hlt
      linarith [hpos F ⟨hF01.1, hlt.le⟩]
    exact lt_of_lt_of_le hbc hle
  · filter_upwards [Filter.eventually_ge_atTop 2] with d hd
    have hle : isotropicNegCritThreshold d α ≤ 1 := by
      rw [isotropicNegCritThreshold_def]
      exact csInf_le ⟨0, fun _ hmem ↦ hmem.1.1⟩ (one_mem_isotropicNegSet hd hα)
    exact lt_of_le_of_lt hle hb

/-- **Counterexample to Unrestricted Dimension Antitonicity on $\alpha \in (0, 0.3)$**: at
$\alpha = \frac{1}{4} \in (0, \frac{3}{10})$, $d_2 = 6$, $d_1 = 625 > d_2$, and
$F_0 = \frac{4}{5}$, `isotropicState 6 (4/5)` has strictly negative conditional $\alpha$-entropy,
`isotropicState 625 F` has strictly positive conditional $\alpha$-entropy for all
$F \in [0, \frac{4}{5}]$, and `isotropicNegCritThreshold 6 (1/4) < isotropicNegCritThreshold 625
(1/4)`. -/
theorem counterexample_observation2_unrestricted_dim_monotonicity :
    (4⁻¹ : ℝ) ∈ Set.Ioo (0 : ℝ) (3 / 10) ∧
    (6 : ℕ) < 625 ∧
    Matrix.condKaniadakisEntropy (4⁻¹) (isotropicState 6 (4 / 5)) < 0 ∧
    (∀ F ∈ Set.Icc (0 : ℝ) (4 / 5),
      0 < Matrix.condKaniadakisEntropy (4⁻¹) (isotropicState 625 F)) ∧
    isotropicNegCritThreshold 6 (4⁻¹) < isotropicNegCritThreshold 625 (4⁻¹) := by
  have hα : (4⁻¹ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpow4 {x : ℝ} (hx : 0 ≤ x) (p : ℕ) : (x ^ ((p : ℝ) / 4)) ^ 4 = x ^ p := by
    rw [← Real.rpow_natCast (x ^ ((p : ℝ) / 4)) 4, ← Real.rpow_mul hx]
    push_cast
    rw [show (p : ℝ) / 4 * 4 = (p : ℝ) by ring, Real.rpow_natCast]
  have hrpow_lt {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) {p : ℕ} (hx_pow : x ^ p < r ^ 4) :
      x ^ ((p : ℝ) / 4) < r :=
    lt_of_pow_lt_pow_left₀ 4 hr (by rw [hpow4 hx p]; exact hx_pow)
  have hrpow_gt {x r : ℝ} (hx : 0 ≤ x) {p : ℕ} (hx_pow : r ^ 4 < x ^ p) :
      r < x ^ ((p : ℝ) / 4) :=
    lt_of_pow_lt_pow_left₀ 4 (Real.rpow_nonneg hx _) (by rw [hpow4 hx p]; exact hx_pow)
  have h6_neg : Matrix.condKaniadakisEntropy (4⁻¹) (isotropicState 6 (4 / 5)) < 0 := by
    rw [condKaniadakisEntropy_isotropicState_of_mem_Ioo (by decide) ⟨by norm_num, by norm_num⟩
      (by norm_num)]
    push_cast
    rw [show (1 - (4 / 5 : ℝ)) / ((6 : ℝ) ^ 2 - 1) = 1 / 175 by norm_num,
      show ((6 : ℝ) ^ 2 - 1) = 35 by norm_num,
      show (1 - (4⁻¹ : ℝ)) = ((3 : ℕ) : ℝ) / 4 by norm_num,
      show (1 + (4⁻¹ : ℝ)) = ((5 : ℕ) : ℝ) / 4 by norm_num]
    have h1 := hrpow_lt (x := 4 / 5) (r := 9 / 10) (p := 3) (by norm_num) (by norm_num)
      (by norm_num)
    have h2 := hrpow_gt (x := 4 / 5) (r := 3 / 4) (p := 5) (by norm_num) (by norm_num)
    have h3 := hrpow_lt (x := 1 / 175) (r := 1 / 48) (p := 3) (by norm_num) (by norm_num)
      (by norm_num)
    have h4 : 0 < (1 / 175 : ℝ) ^ (((5 : ℕ) : ℝ) / 4) := Real.rpow_pos_of_pos (by norm_num) _
    have h5 := hrpow_gt (x := 6⁻¹) (r := 13 / 50) (p := 3) (by norm_num) (by norm_num)
    have h6 := hrpow_lt (x := 6⁻¹) (r := 11 / 100) (p := 5) (by norm_num) (by norm_num)
      (by norm_num)
    linarith
  have h625_pos (F : ℝ) (hF : F ∈ Set.Icc (0 : ℝ) (41 / 50)) :
      0 < Matrix.condKaniadakisEntropy (4⁻¹) (isotropicState 625 F) := by
    have hlb := kaniadakis_isotropic_lower_bound_of_le (d := 625) (by decide) hα
      (c := 41 / 50) ⟨by norm_num, by norm_num⟩ hF
    push_cast at hlb
    have hc_gt : (13 / 50 : ℝ) < (1 - (41 / 50 : ℝ)) ^ (1 - (4⁻¹ : ℝ)) := by
      rw [show (1 - (41 / 50 : ℝ)) = 9 / 50 by norm_num,
        show (1 - (4⁻¹ : ℝ)) = ((3 : ℕ) : ℝ) / 4 by norm_num]
      exact hrpow_gt (x := 9 / 50) (r := 13 / 50) (p := 3) (by norm_num) (by norm_num)
    have hd2_gt : (24 : ℝ) < ((625 : ℝ) ^ 2 - 1) ^ (4⁻¹ : ℝ) := by
      rw [show (4⁻¹ : ℝ) = ((1 : ℕ) : ℝ) / 4 by norm_num]
      exact hrpow_gt (x := (625 : ℝ) ^ 2 - 1) (r := 24) (p := 1) (by norm_num) (by norm_num)
    have hd_eq : (625 : ℝ) ^ (4⁻¹ : ℝ) = 5 := by
      rw [show (625 : ℝ) = (5 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast 5 4,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hd_eq] at hlb
    have hinner : 0 < (2 * (4⁻¹ : ℝ))⁻¹ *
        (((1 - (41 / 50 : ℝ)) ^ (1 - (4⁻¹ : ℝ)) * ((625 : ℝ) ^ 2 - 1) ^ (4⁻¹ : ℝ) - 1) - 5) := by
      nlinarith
    linarith
  have hcrit_6 : isotropicNegCritThreshold 6 (4⁻¹) ≤ 4 / 5 := by
    rw [isotropicNegCritThreshold_def]
    exact csInf_le ⟨0, fun _ hmem ↦ hmem.1.1⟩ ⟨⟨by norm_num, by norm_num⟩, h6_neg⟩
  have hcrit_625 : (41 / 50 : ℝ) ≤ isotropicNegCritThreshold 625 (4⁻¹) := by
    rw [isotropicNegCritThreshold_def]
    refine le_csInf ⟨1, one_mem_isotropicNegSet (by decide) hα⟩ fun F ⟨hF01, hFneg⟩ ↦ ?_
    by_contra! hlt
    linarith [h625_pos F ⟨hF01.1, hlt.le⟩]
  exact ⟨⟨by norm_num, by norm_num⟩, by decide, h6_neg,
    fun F hF ↦ h625_pos F ⟨hF.1, hF.2.trans (by norm_num)⟩,
    lt_of_le_of_lt hcrit_6 (lt_of_lt_of_le (by norm_num) hcrit_625)⟩

/-! ### 4. Section 5 Steering Thresholds and Exact Calculations (Eqs. 46–49, 51) -/

/-- Printed $k$-copy projective/POVM steerability fidelity threshold in Equation (46)
(`sn-article.tex:596`),
$F_{\mathrm{QBH}}^{\mathrm{print}}(d, k) = \frac{(1 + d^k)(H_{d^k} - 1) - d^k}{d^{2k}}$. -/
def qbhPrintedThreshold (d k : ℕ) : ℝ :=
  ((1 + (d : ℝ) ^ k) * ((harmonic (d ^ k) : ℝ) - 1) - (d : ℝ) ^ k) / (d : ℝ) ^ (2 * k)

/-- Definitional expansion of `qbhPrintedThreshold`. -/
theorem qbhPrintedThreshold_def (d k : ℕ) :
    qbhPrintedThreshold d k =
      ((1 + (d : ℝ) ^ k) * ((harmonic (d ^ k) : ℝ) - 1) - (d : ℝ) ^ k) / (d : ℝ) ^ (2 * k) := by
  rfl

/-- Wiseman–Jones–Doherty projective LHS fidelity threshold for the $d \otimes d$ isotropic
state (`sn-article.tex:602`, eq. 47),
$F_{\mathrm{WJD}}(d) = \frac{(1 + d) H_d - d}{d^2}$. -/
def wjdProjectiveThreshold (d : ℕ) : ℝ :=
  ((1 + (d : ℝ)) * (harmonic d : ℝ) - (d : ℝ)) / (d : ℝ) ^ 2

/-- Definitional expansion of `wjdProjectiveThreshold`. -/
theorem wjdProjectiveThreshold_def (d : ℕ) :
    wjdProjectiveThreshold d =
      ((1 + (d : ℝ)) * (harmonic d : ℝ) - (d : ℝ)) / (d : ℝ) ^ 2 := by
  rfl

/-- Printed POVM LHS fidelity threshold in Equation (48) (`sn-article.tex:606`),
$\frac{1 + ((d + 1)/d)^d (3d - 1)}{d^2}$. -/
def barrettPrintedPOVMThreshold (d : ℕ) : ℝ :=
  (1 + (((d : ℝ) + 1) / (d : ℝ)) ^ d * (3 * (d : ℝ) - 1)) / (d : ℝ) ^ 2

/-- Definitional expansion of `barrettPrintedPOVMThreshold`. -/
theorem barrettPrintedPOVMThreshold_def (d : ℕ) :
    barrettPrintedPOVMThreshold d =
      (1 + (((d : ℝ) + 1) / (d : ℝ)) ^ d * (3 * (d : ℝ) - 1)) / (d : ℝ) ^ 2 := by
  rfl

/-- Corrected Almeida–Pironio–Barrett–Tóth–Acín (2007) POVM LHS fidelity threshold for the
$d \otimes d$ isotropic state (`sn-article.tex:606`, eq. 48),
$\frac{1 + ((d - 1)/d)^d (3d - 1)}{d^2}$. -/
def barrettPOVMThreshold (d : ℕ) : ℝ :=
  (1 + (((d : ℝ) - 1) / (d : ℝ)) ^ d * (3 * (d : ℝ) - 1)) / (d : ℝ) ^ 2

/-- Definitional expansion of `barrettPOVMThreshold`. -/
theorem barrettPOVMThreshold_def (d : ℕ) :
    barrettPOVMThreshold d =
      (1 + (((d : ℝ) - 1) / (d : ℝ)) ^ d * (3 * (d : ℝ) - 1)) / (d : ℝ) ^ 2 := by
  rfl

private lemma qbhPrintedThreshold_lt_wjdProjectiveThreshold {d k : ℕ} (hd : 1 ≤ d) :
    qbhPrintedThreshold d k < wjdProjectiveThreshold (d ^ k) := by
  rw [qbhPrintedThreshold_def, wjdProjectiveThreshold_def]
  push_cast
  rw [show (d : ℝ) ^ (2 * k) = ((d : ℝ) ^ k) ^ 2 by rw [mul_comm 2 k, pow_mul]]
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdk_pos : 0 < (d : ℝ) ^ k := pow_pos hd_pos k
  rw [div_lt_div_iff_of_pos_right (sq_pos_of_pos hdk_pos)]
  linarith

private lemma wjdProjectiveThreshold_two_eq : wjdProjectiveThreshold 2 = 5 / 8 := by
  have hH : harmonic 2 = 3 / 2 := by norm_num
  rw [wjdProjectiveThreshold_def, hH]
  norm_num

private lemma wjdProjectiveThreshold_five_eq : wjdProjectiveThreshold 5 = 87 / 250 := by
  have hH : harmonic 5 = 137 / 60 := by norm_num
  rw [wjdProjectiveThreshold_def, hH]
  norm_num

private lemma wjdProjectiveThreshold_six_eq : wjdProjectiveThreshold 6 = 223 / 720 := by
  have hH : harmonic 6 = 49 / 20 := by norm_num
  rw [wjdProjectiveThreshold_def, hH]
  norm_num

/-- **Minimum Copy Count $k = 7$ at $d = 2$ (Eq. 49)**: $k = 7$ is the smallest copy number for
which $(F_{\mathrm{WJD}}(2))^k > F_{\mathrm{WJD}}(2^k)$, so the single-copy projective LHS
boundary $F_{\mathrm{WJD}}(2) = \frac{5}{8}$ first clears the $2^k$-dimensional WJD threshold at
$k = 7$ (`sn-article.tex:612-613`). -/
theorem wjdProjectiveThreshold_min_k_eq_seven :
    wjdProjectiveThreshold (2 ^ 7) < (wjdProjectiveThreshold 2) ^ 7 ∧
      ∀ k < 7, ¬ (wjdProjectiveThreshold (2 ^ k) < (wjdProjectiveThreshold 2) ^ k) := by
  rw [wjdProjectiveThreshold_two_eq]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · have hHR : (harmonic 128 : ℝ) < ((572 / 100 : ℚ) : ℝ) :=
      by exact_mod_cast (by norm_num : harmonic 128 < (572 / 100 : ℚ))
    rw [wjdProjectiveThreshold_def, show (2 ^ 7 : ℕ) = 128 by decide, div_lt_iff₀ (by positivity)]
    push_cast at hHR ⊢
    linarith
  · interval_cases k
    · have hH : harmonic 1 = 1 := by norm_num
      rw [wjdProjectiveThreshold_def, pow_zero, pow_zero, hH]
      norm_num
    · rw [pow_one, pow_one, wjdProjectiveThreshold_def, show harmonic 2 = 3 / 2 by norm_num]
      norm_num
    · have hH : harmonic 4 = 25 / 12 := by norm_num
      rw [wjdProjectiveThreshold_def, show (2 ^ 2 : ℕ) = 4 by decide, hH]
      norm_num
    · have hH : harmonic 8 = 761 / 280 := by norm_num
      rw [wjdProjectiveThreshold_def, show (2 ^ 3 : ℕ) = 8 by decide, hH]
      norm_num
    · have hHR : ((33 / 10 : ℚ) : ℝ) < (harmonic 16 : ℝ) :=
        by exact_mod_cast (by norm_num : (33 / 10 : ℚ) < harmonic 16)
      rw [wjdProjectiveThreshold_def, show (2 ^ 4 : ℕ) = 16 by decide, not_lt,
        le_div_iff₀ (by positivity)]
      push_cast at hHR ⊢
      linarith
    · have hHR : ((4 : ℚ) : ℝ) < (harmonic 32 : ℝ) :=
        by exact_mod_cast (by norm_num : (4 : ℚ) < harmonic 32)
      rw [wjdProjectiveThreshold_def, show (2 ^ 5 : ℕ) = 32 by decide, not_lt,
        le_div_iff₀ (by positivity)]
      push_cast at hHR ⊢
      linarith
    · have hHR : ((4741 / 1000 : ℚ) : ℝ) < (harmonic 64 : ℝ) :=
        by exact_mod_cast (by norm_num : (4741 / 1000 : ℚ) < harmonic 64)
      rw [wjdProjectiveThreshold_def, show (2 ^ 6 : ℕ) = 64 by decide, not_lt,
        le_div_iff₀ (by positivity)]
      push_cast at hHR ⊢
      linarith

/-- **Equation (46) Print Discrepancy (`sn-article.tex:596`)**: because Equation (46) inserts
`- 1` inside $\bigl(\sum_{n=1}^{d^k} \frac{1}{n} - 1\bigr)$, at $d = 2, k = 1$ it evaluates to
$-\frac{1}{8} < 0$ (differing from `wjdProjectiveThreshold 2 = 5 / 8`), and for every
$1 \le k \le 6$ it strictly undercuts `(wjdProjectiveThreshold 2) ^ k` so Equation (49) would
minimize at $k = 1$ rather than $k = 7$ if evaluated literally with Equation (46). -/
theorem discrepancy_eq46_k_eq_one :
    qbhPrintedThreshold 2 1 = -(8⁻¹ : ℝ) ∧
      qbhPrintedThreshold 2 1 < 0 ∧
      qbhPrintedThreshold 2 1 ≠ wjdProjectiveThreshold 2 ∧
      ∀ k ∈ Set.Icc 1 6, qbhPrintedThreshold 2 k < (wjdProjectiveThreshold 2) ^ k := by
  have hq1 : qbhPrintedThreshold 2 1 = -(8⁻¹ : ℝ) := by
    have hH : harmonic 2 = 3 / 2 := by norm_num
    simp only [qbhPrintedThreshold_def, pow_one]
    rw [hH]
    norm_num
  refine ⟨hq1, by rw [hq1]; norm_num, by rw [hq1, wjdProjectiveThreshold_two_eq]; norm_num,
    fun k hk ↦ ?_⟩
  rw [wjdProjectiveThreshold_two_eq]
  obtain ⟨hk1, hk2⟩ := hk
  interval_cases k
  · rw [hq1]; norm_num
  · have hH : harmonic 4 = 25 / 12 := by norm_num
    rw [qbhPrintedThreshold_def, show (2 ^ 2 : ℕ) = 4 by decide, hH]
    norm_num
  · have hHR : (harmonic 8 : ℝ) < ((275 / 100 : ℚ) : ℝ) :=
      by exact_mod_cast (by norm_num : harmonic 8 < (275 / 100 : ℚ))
    rw [qbhPrintedThreshold_def, show (2 ^ 3 : ℕ) = 8 by decide, div_lt_iff₀ (by positivity)]
    push_cast at hHR ⊢
    linarith
  · have hHR : (harmonic 16 : ℝ) < ((34 / 10 : ℚ) : ℝ) :=
      by exact_mod_cast (by norm_num : harmonic 16 < (34 / 10 : ℚ))
    rw [qbhPrintedThreshold_def, show (2 ^ 4 : ℕ) = 16 by decide, div_lt_iff₀ (by positivity)]
    push_cast at hHR ⊢
    linarith
  · have hHR : (harmonic 32 : ℝ) < ((41 / 10 : ℚ) : ℝ) :=
      by exact_mod_cast (by norm_num : harmonic 32 < (41 / 10 : ℚ))
    rw [qbhPrintedThreshold_def, show (2 ^ 5 : ℕ) = 32 by decide, div_lt_iff₀ (by positivity)]
    push_cast at hHR ⊢
    linarith
  · have hHR : (harmonic 64 : ℝ) < ((48 / 10 : ℚ) : ℝ) :=
      by exact_mod_cast (by norm_num : harmonic 64 < (48 / 10 : ℚ))
    rw [qbhPrintedThreshold_def, show (2 ^ 6 : ℕ) = 64 by decide, div_lt_iff₀ (by positivity)]
    push_cast at hHR ⊢
    linarith

/-- **Line 615 Range Discrepancy (`sn-article.tex:615`)**: the text asserts $F > 0.6$ as the
7-copy projective steerability range from Equations (46)–(47). In fact $3/5 < 5/8 =
F_{\mathrm{WJD}}(2)$, and $F = 61/100 \in (0.6, F_{\mathrm{WJD}}(2))$ satisfies $F^7 <
F_{\mathrm{WJD}}(2^7)$, failing the 7-copy threshold while lying inside the claimed interval. -/
theorem discrepancy_line615_three_fifths :
    (3 / 5 : ℝ) < wjdProjectiveThreshold 2 ∧
      (61 / 100 : ℝ) ∈ Set.Ioo (3 / 5 : ℝ) (wjdProjectiveThreshold 2) ∧
      (61 / 100 : ℝ) ^ 7 < wjdProjectiveThreshold (2 ^ 7) := by
  rw [wjdProjectiveThreshold_two_eq]
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hHR : ((5 : ℚ) : ℝ) < (harmonic 128 : ℝ) :=
    by exact_mod_cast (by norm_num : (5 : ℚ) < harmonic 128)
  rw [wjdProjectiveThreshold_def, show (2 ^ 7 : ℕ) = 128 by decide, lt_div_iff₀ (by positivity)]
  push_cast at hHR ⊢
  linarith

/-- **Equation (48) POVM Threshold Typo (`sn-article.tex:600, 606`)**: Equation (48) prints
$(d + 1)/d$ instead of $(d - 1)/d$ inside the Almeida–Pironio–Barrett–Tóth–Acín (2007) POVM LHS
threshold. At $d = 2$ this evaluates to $49/16 > 1$ (and exceeds $1$ for every $2 \le d \le 7$),
whereas the corrected formula gives $9/16 < 5/8 = F_{\mathrm{WJD}}(2)$ at $d = 2$ and lies in
$(0, 1)$ for all $d \ge 2$. (Furthermore, `sn-article.tex:600` writes "if and only if" whereas
the 2007 POVM construction provides a sufficient condition for an LHS model.) -/
theorem barrettPrintedPOVMThreshold_two :
    barrettPrintedPOVMThreshold 2 = 49 / 16 ∧
      (∀ d ∈ Set.Icc 2 7, (1 : ℝ) < barrettPrintedPOVMThreshold d) ∧
      barrettPOVMThreshold 2 = 9 / 16 ∧
      barrettPOVMThreshold 2 < wjdProjectiveThreshold 2 ∧
      ∀ d, 2 ≤ d → barrettPOVMThreshold d ∈ Set.Ioo (0 : ℝ) 1 := by
  have hb_two : barrettPrintedPOVMThreshold 2 = 49 / 16 := by
    rw [barrettPrintedPOVMThreshold_def]; norm_num
  have hc_two : barrettPOVMThreshold 2 = 9 / 16 := by
    rw [barrettPOVMThreshold_def]; norm_num
  refine ⟨hb_two, fun d hd ↦ ?_, hc_two, by rw [hc_two, wjdProjectiveThreshold_two_eq]; norm_num,
    fun d hd ↦ ?_⟩
  · obtain ⟨hd2, hd7⟩ := hd
    interval_cases d <;> rw [barrettPrintedPOVMThreshold_def] <;> norm_num
  · have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd_pos : 0 < (d : ℝ) := by linarith
    have hratio_pos : 0 < ((d : ℝ) - 1) / (d : ℝ) := div_pos (by linarith) hd_pos
    have hratio_lt : ((d : ℝ) - 1) / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by linarith)
    rw [barrettPOVMThreshold_def]
    constructor
    · refine div_pos ?_ (sq_pos_of_pos hd_pos)
      have hpow_pos : 0 < (((d : ℝ) - 1) / (d : ℝ)) ^ d := pow_pos hratio_pos d
      nlinarith
    · rcases hd.eq_or_lt with rfl | hd3
      · norm_num
      · have hd3_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
        have hpow_lt : (((d : ℝ) - 1) / (d : ℝ)) ^ d < 1 :=
          pow_lt_one₀ hratio_pos.le hratio_lt (by omega)
        rw [div_lt_one (sq_pos_of_pos hd_pos)]
        nlinarith

/-- **Equation (51) and Line 631 Discrepancies (`sn-article.tex:628-631`)**:
(1) Under `wjdProjectiveThreshold`, $d = 5 < 6$ already satisfies
$F_{\mathrm{WJD}}(5^2) < (F_{\mathrm{WJD}}(5))^2$ (`0.118744 < 0.121104`);
(2) under literal `qbhPrintedThreshold`, $d = 2 < 6$ already satisfies
`qbhPrintedThreshold 2 2 < (wjdProjectiveThreshold 2) ^ 2` (`17/192 < 25/64`);
(3) at $d = 6, k = 2$, $F = 1/4 \in (0.24, F_{\mathrm{WJD}}(6))$ lies inside the line-631 claimed
range $F > 0.24$ while violating both $(1/4)^2 > F_{\mathrm{QBH}}^{\mathrm{print}}(6, 2)$ and
$(1/4)^2 > F_{\mathrm{WJD}}(6^2)$. -/
theorem discrepancy_eq51_and_line631 :
    ((5 : ℕ) < 6 ∧ wjdProjectiveThreshold (5 ^ 2) < (wjdProjectiveThreshold 5) ^ 2) ∧
      ((2 : ℕ) < 6 ∧ qbhPrintedThreshold 2 2 < (wjdProjectiveThreshold 2) ^ 2) ∧
      ((1 / 4 : ℝ) ∈ Set.Ioo (6 / 25 : ℝ) (wjdProjectiveThreshold 6) ∧
        (1 / 4 : ℝ) ^ 2 < qbhPrintedThreshold 6 2 ∧
        (1 / 4 : ℝ) ^ 2 < wjdProjectiveThreshold (6 ^ 2)) := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ?_⟩
  · have hHR : (harmonic 25 : ℝ) < ((385 / 100 : ℚ) : ℝ) :=
      by exact_mod_cast (by norm_num : harmonic 25 < (385 / 100 : ℚ))
    rw [wjdProjectiveThreshold_five_eq, wjdProjectiveThreshold_def,
      show (5 ^ 2 : ℕ) = 25 by decide, div_lt_iff₀ (by positivity)]
    push_cast at hHR ⊢
    linarith
  · have hH : harmonic 4 = 25 / 12 := by norm_num
    rw [wjdProjectiveThreshold_two_eq, qbhPrintedThreshold_def, show (2 ^ 2 : ℕ) = 4 by decide, hH]
    norm_num
  · have hHR : ((417 / 100 : ℚ) : ℝ) < (harmonic 36 : ℝ) :=
      by exact_mod_cast (by norm_num : (417 / 100 : ℚ) < harmonic 36)
    have hq : (1 / 4 : ℝ) ^ 2 < qbhPrintedThreshold 6 2 := by
      rw [qbhPrintedThreshold_def, show (6 ^ 2 : ℕ) = 36 by decide, lt_div_iff₀ (by positivity)]
      push_cast at hHR ⊢
      linarith
    refine ⟨⟨by norm_num, by rw [wjdProjectiveThreshold_six_eq]; norm_num⟩,
      hq, lt_trans hq (qbhPrintedThreshold_lt_wjdProjectiveThreshold (by decide))⟩

end Papers.arxiv_2510_07241

end

