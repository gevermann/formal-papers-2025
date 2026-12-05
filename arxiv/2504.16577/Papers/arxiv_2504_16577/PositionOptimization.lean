module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarui Zhang, Hao Xu, Chongjun Ouyang,
   Qiuyun Zou, Hongwen Yang, "Uplink Sum Rate Maximization for Pinching Antenna-Assisted
   Multiuser MISO", arXiv:2504.16577 (v1), https://arxiv.org/abs/2504.16577v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2504_16577.FractionalProgramming
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Pinching-Antenna Position Optimization and Backtracking Coordinate Ascent

This module formalizes Section III-A.2 (pinching-antenna position subproblem $\mathcal{P}_3$,
Eqs. 10–13, and Algorithm 1 backtracking gradient ascent) of Jiarui Zhang, Hao Xu, Chongjun
Ouyang, Qiuyun Zou, and Hongwen Yang, *"Uplink Sum-Rate Maximization for Pinching
Antenna-Assisted Multiuser MISO Communications"*, arXiv:2504.16577v1, under standard Lean axioms.

## Main declarations

* **Section 1 (Eqs. 10–11)**: `f1PositionObjective`,
  `f2Objective_eq_const_add_f1PositionObjective`, `p3_subproblem_equivalence`,
  `f2PositionExpanded`, `f1PositionObjective_eq_f2PositionExpanded`, `f2PositionPrinted`, and
  `f2PositionPrinted_ne_f1PositionObjective_simulationPass`.
* **Section 2 (Eqs. 12–13)**: `unitChannelCoordDeriv`, `hasDerivAt_unitChannel_coord`,
  `f1PositionCoordDeriv`, `hasDerivAt_f1PositionObjective_coord`, `printedDm`, `printedEm`,
  `printedFm`, `printedGradF2`, and `printedGradF2_ne_f1PositionCoordDeriv_simulationPass`.
* **Section 3 (Algorithm 1)**: `gdBacktrackTrials`, `div_three_pow_gdBacktrackTrials_lt`,
  `gdCoordStep`, `gdCoordStep_add_eq_of_gdBacktrackTrials`, `gdPositionSweep`, `gdPositionRun`,
  `exists_strict_ascent_step_of_not_stationary`, `strict_ascent_gdCoordStep_of_not_stationary`,
  and `isProjectedStationary_of_isMaxOn_f1PositionObjective`.

## Source correspondence & formalization notes

* Section III-A.2, Eqs. (10)–(13) & Algorithm 1.
* Eq. (11) prints $2\eta\sqrt{1+\alpha_m}\sqrt{p_m}$ instead of $2\eta^{1/2}\sqrt{1+\alpha_m}
  \sqrt{p_m}$ and $C_{m,n}\overline{C_{m,n'}}$ instead of $C_{i,n}\overline{C_{i,n'}}$; see
  `f1PositionObjective_eq_f2PositionExpanded` and
  `f2PositionPrinted_ne_f1PositionObjective_simulationPass`.
* Eqs. (12)–(13) omit the phase derivative and $\Re(\cdot)$ in $D_m, E_m$, and use index $m$, an
  uncancelled phase factor, and reversed numerator in $F_m$; see
  `hasDerivAt_f1PositionObjective_coord` and
  `printedGradF2_ne_f1PositionCoordDeriv_simulationPass`.
-/

public section

namespace Papers.arxiv_2504_16577

open Matrix Complex Filter Topology
open scoped BigOperators ComplexOrder Matrix

variable {N M : ℕ}

/-! ### Section 1: Problem $\mathcal{P}_3$ Objective & Repaired Expansion (Eqs. 10–11) -/

/-- Objective function $f_1(\bm{\Psi}^p)$ of the pinching-antenna position subproblem
$\mathcal{P}_3$ (Eq. 10a). -/
noncomputable def f1PositionObjective (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) : ℝ :=
  ∑ m : Fin M, (2 * Real.sqrt (1 + alpha m) *
        ((star (beta m) ⬝ᵥ effectiveChannel P xPa m) * (Real.sqrt (p m) : ℂ)).re -
      ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ m ≤ i), p i * (star (beta m) ⬝ᵥ
          (rankOneChannel (effectiveChannel P xPa i)).mulVec (beta m)).re)

/-- Definitional unfolding of `f1PositionObjective`. -/
theorem f1PositionObjective_def (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) :
    f1PositionObjective P p alpha beta xPa =
      ∑ m : Fin M, (2 * Real.sqrt (1 + alpha m) *
          ((star (beta m) ⬝ᵥ effectiveChannel P xPa m) * (Real.sqrt (p m) : ℂ)).re -
        ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ m ≤ i), p i * (star (beta m) ⬝ᵥ
            (rankOneChannel (effectiveChannel P xPa i)).mulVec (beta m)).re) := by rfl

/-- Exact decomposition of $\mathcal{F}_2(\bm{\alpha}, \bm{\beta}, \mathbf{P}, \bm{\Psi}^p)$
into a $\bm{\Psi}^p$-independent additive constant and `f1PositionObjective`. -/
theorem f2Objective_eq_const_add_f1PositionObjective (P : UplinkPass N M)
    (xPa : Fin N → ℝ) (p alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) :
    f2Objective P xPa p alpha beta =
      ((∑ m : Fin M, Real.log (1 + alpha m)) - (∑ m : Fin M, alpha m) -
        P.sigma ^ 2 * ∑ m : Fin M, (star (beta m) ⬝ᵥ beta m).re) +
      f1PositionObjective P p alpha beta xPa := by
  have hquad : ∀ m : Fin M,
      (star (beta m) ⬝ᵥ (sicTotalMatrix P xPa p m).mulVec (beta m)).re =
        (∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ m ≤ i), p i * (star (beta m) ⬝ᵥ
            (rankOneChannel (effectiveChannel P xPa i)).mulVec (beta m)).re) +
        P.sigma ^ 2 * (star (beta m) ⬝ᵥ beta m).re := fun m ↦ by
    simp only [sicTotalMatrix_def, interferenceMatrix_def, Matrix.add_mulVec, Matrix.sum_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  simp only [f2Objective_def, f2QuadTerm_def, f1PositionObjective_def, hquad,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Maximizing $\mathcal{F}_2(\bm{\alpha}, \bm{\beta}, \mathbf{P}, \bm{\Psi}^p)$ over feasible
PA positions is equivalent to maximizing $f_1(\bm{\Psi}^p)$ in subproblem $\mathcal{P}_3$. -/
theorem p3_subproblem_equivalence (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPaStar : Fin N → ℝ) :
    (IsFeasiblePosition P xPaStar ∧ ∀ xPa, IsFeasiblePosition P xPa →
        f2Objective P xPa p alpha beta ≤ f2Objective P xPaStar p alpha beta) ↔
    (IsFeasiblePosition P xPaStar ∧ ∀ xPa, IsFeasiblePosition P xPa →
        f1PositionObjective P p alpha beta xPa ≤
          f1PositionObjective P p alpha beta xPaStar) := by
  simp only [f2Objective_eq_const_add_f1PositionObjective, add_le_add_iff_left]

/-- Repaired componentwise expansion $f_2^{\mathrm{repaired}}(\bm{\Psi}^p)$ of Eq. (11) in terms
of normalized unit-path-loss channel coefficients $C_{m,n}$. -/
noncomputable def f2PositionExpanded (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) : ℝ :=
  ∑ m : Fin M, (2 * Real.sqrt (pathLossCoeff P) * Real.sqrt (1 + alpha m) * Real.sqrt (p m) *
        (∑ n : Fin N, star (beta m n) * unitChannel P xPa m n).re -
      ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ m ≤ i), ∑ n : Fin N, ∑ n' : Fin N,
          pathLossCoeff P * p i * (star (beta m n) * beta m n' *
              unitChannel P xPa i n * star (unitChannel P xPa i n')).re)

/-- Definitional unfolding of `f2PositionExpanded`. -/
theorem f2PositionExpanded_def (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) :
    f2PositionExpanded P p alpha beta xPa =
      ∑ m : Fin M, (2 * Real.sqrt (pathLossCoeff P) * Real.sqrt (1 + alpha m) * Real.sqrt (p m) *
          (∑ n : Fin N, star (beta m n) * unitChannel P xPa m n).re -
        ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ m ≤ i), ∑ n : Fin N, ∑ n' : Fin N,
            pathLossCoeff P * p i * (star (beta m n) * beta m n' *
                unitChannel P xPa i n * star (unitChannel P xPa i n')).re) := by rfl

/-- Exact identity $f_1(\bm{\Psi}^p) = f_2^{\mathrm{repaired}}(\bm{\Psi}^p)$ between Eq. (10a)
and the repaired componentwise expansion of Eq. (11). -/
theorem f1PositionObjective_eq_f2PositionExpanded (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) :
    f1PositionObjective P p alpha beta xPa = f2PositionExpanded P p alpha beta xPa := by
  rw [f1PositionObjective_def, f2PositionExpanded_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; congr 1
  · have hlin : star (beta m) ⬝ᵥ effectiveChannel P xPa m = (Real.sqrt (pathLossCoeff P) : ℂ) *
          ∑ n : Fin N, star (beta m n) * unitChannel P xPa m n := by
      simp only [dotProduct, Pi.star_apply,
        effectiveChannel_eq_sqrt_pathLossCoeff_mul_unitChannel, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hlin]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmat : star (beta m) ⬝ᵥ (rankOneChannel (effectiveChannel P xPa i)).mulVec (beta m) =
        ((Real.sqrt (pathLossCoeff P) ^ 2 : ℝ) : ℂ) * ∑ n : Fin N, ∑ n' : Fin N,
          star (beta m n) * beta m n' * unitChannel P xPa i n *
            star (unitChannel P xPa i n') := by
      simp only [dotProduct, mulVec, rankOneChannel_apply, Pi.star_apply,
        effectiveChannel_eq_sqrt_pathLossCoeff_mul_unitChannel, star_mul', Complex.star_def,
        Complex.conj_ofReal, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦ by push_cast; ring
    have hquad :
        (star (beta m) ⬝ᵥ (rankOneChannel (effectiveChannel P xPa i)).mulVec (beta m)).re =
          pathLossCoeff P * ∑ n : Fin N, ∑ n' : Fin N, (star (beta m n) * beta m n' *
              unitChannel P xPa i n * star (unitChannel P xPa i n')).re := by
      rw [hmat, Real.sq_sqrt (pathLossCoeff_nonneg P), Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      congr 1; exact Finset.sum_congr rfl fun n _ ↦ Complex.re_sum _ _
    rw [hquad, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun n' _ ↦ by ring

/-- Literal printed formula for $f_2(\bm{\Psi}^p)$ in Eq. (11). -/
noncomputable def f2PositionPrinted (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) : ℝ :=
  ∑ m : Fin M, (2 * pathLossCoeff P * Real.sqrt (1 + alpha m) * Real.sqrt (p m) *
        (∑ n : Fin N, star (beta m n) * unitChannel P xPa m n).re -
      ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ m ≤ i), ∑ n : Fin N, ∑ n' : Fin N,
          pathLossCoeff P * p i * (star (beta m n) * beta m n' *
              unitChannel P xPa m n * star (unitChannel P xPa m n')).re)

/-- Definitional unfolding of `f2PositionPrinted`. -/
theorem f2PositionPrinted_def (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) :
    f2PositionPrinted P p alpha beta xPa =
      ∑ m : Fin M, (2 * pathLossCoeff P * Real.sqrt (1 + alpha m) * Real.sqrt (p m) *
          (∑ n : Fin N, star (beta m n) * unitChannel P xPa m n).re -
        ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ m ≤ i), ∑ n : Fin N, ∑ n' : Fin N,
            pathLossCoeff P * p i * (star (beta m n) * beta m n' *
                unitChannel P xPa m n * star (unitChannel P xPa m n')).re) := by rfl

/-- Counterexample on `simulationPass` under strict feasibility ($x_n^p \in [-D_x, D_x]$,
$0 < p_m \le P_{\max}$, $\alpha_m > 0$) demonstrating that the printed Eq. (11) formula
`f2PositionPrinted` differs from `f1PositionObjective` of Eq. (10a). -/
theorem f2PositionPrinted_ne_f1PositionObjective_simulationPass :
    ∃ (xPa : Fin 4 → ℝ) (p alpha : Fin 4 → ℝ) (beta : Fin 4 → Fin 4 → ℂ),
      IsFeasibleAllocation simulationPass xPa p ∧ (∀ m, 0 < p m) ∧ (∀ m, 0 < alpha m) ∧
        f2PositionPrinted simulationPass p alpha beta xPa ≠
          f1PositionObjective simulationPass p alpha beta xPa := by
  let xPa := conventionalX 4; let p : Fin 4 → ℝ := fun _ ↦ simulationPass.Pmax
  let alpha : Fin 4 → ℝ := fun _ ↦ 1
  let beta : Fin 4 → Fin 4 → ℂ :=
    fun m n ↦ if m = 3 ∧ n = 0 then unitChannel simulationPass xPa 3 0 else 0
  have hAdm := admissiblePass_simulationPass
  refine ⟨xPa, p, alpha, beta, (isFeasibleAllocation_iff simulationPass xPa p).mpr
    ⟨isFeasiblePosition_conventionalX simulationPass hAdm.Dx_nonneg,
     (isFeasiblePower_iff simulationPass p).mpr fun _ ↦ ⟨hAdm.Pmax_nonneg, le_rfl⟩⟩,
    fun _ ↦ hAdm.hPmax, fun _ ↦ zero_lt_one, ?_⟩
  rw [f1PositionObjective_eq_f2PositionExpanded, f2PositionPrinted_def, f2PositionExpanded_def]
  have hsum : ∀ f : Fin 4 → ℝ, (∀ m ≠ 3, f m = 0) → (∑ m, f m) = f 3 := fun f hf ↦
    Finset.sum_eq_single 3 (fun m _ hm ↦ hf m hm) (fun h ↦ (h (Finset.mem_univ 3)).elim)
  rw [hsum _ (fun m hm ↦ by simp [beta, hm]), hsum _ (fun m hm ↦ by simp [beta, hm])]
  have hq :
      (∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ (3 : Fin 4) ≤ i), ∑ n, ∑ n',
          pathLossCoeff simulationPass * p i * (star (beta 3 n) * beta 3 n' *
            unitChannel simulationPass xPa 3 n * star (unitChannel simulationPass xPa 3 n')).re) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ (3 : Fin 4) ≤ i), ∑ n, ∑ n',
          pathLossCoeff simulationPass * p i * (star (beta 3 n) * beta 3 n' *
            unitChannel simulationPass xPa i n *
              star (unitChannel simulationPass xPa i n')).re) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi3 : i = 3 := le_antisymm (Fin.le_last i) (Finset.mem_filter.mp hi).2
      subst hi3; rfl
  have hlin : (∑ n, star (beta 3 n) * unitChannel simulationPass xPa 3 n).re =
      ((userPaDist simulationPass xPa 3 0) ^ 2)⁻¹ := by
    rw [Finset.sum_eq_single 0]
    · simp only [beta, and_self, ↓reduceIte, mul_comm (star _)]
      rw [unitChannel_mul_conj simulationPass xPa 3 0 hAdm.hd, ← Complex.ofReal_inv,
        Complex.ofReal_re]
    · intro n _ hn; simp [beta, hn]
    · intro h; exact (h (Finset.mem_univ 0)).elim
  rw [hq, hlin]
  have hsp := sqrt_pathLossCoeff_pos hAdm.hc hAdm.hfc
  have hsl : Real.sqrt (pathLossCoeff simulationPass) < 1 := by
    rw [sqrt_pathLossCoeff_eq hAdm.hc hAdm.hfc, wavelength_def]
    have hpi := Real.two_le_pi; rw [div_lt_one (by linarith)]
    simp only [simulationPass_c, simulationPass_fc]; nlinarith
  have heta : pathLossCoeff simulationPass < Real.sqrt (pathLossCoeff simulationPass) := by
    have := Real.sq_sqrt (pathLossCoeff_nonneg simulationPass); nlinarith
  have hfac : 0 < 2 * Real.sqrt (1 + alpha 3) * Real.sqrt (p 3) *
      ((userPaDist simulationPass xPa 3 0) ^ 2)⁻¹ := by
    have hr := userPaDist_pos simulationPass xPa 3 0 hAdm.hd
    have hp3 := hAdm.hPmax; have ha3 : 0 < 1 + alpha 3 := by simp [alpha]
    positivity
  intro heq
  have hdiff : (pathLossCoeff simulationPass - Real.sqrt (pathLossCoeff simulationPass)) *
      (2 * Real.sqrt (1 + alpha 3) * Real.sqrt (p 3) *
        ((userPaDist simulationPass xPa 3 0) ^ 2)⁻¹) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h1 | h2 <;> linarith

/-! ### Section 2: Exact Coordinate Derivatives & Counterexample to Printed Eqs. (12)–(13) -/

/-- Exact partial derivative $\frac{\partial C_{m,n}}{\partial x_n^p}$ of the normalized channel
coefficient $C_{m,n}$ with respect to $x_n^p$, including both amplitude and phase derivatives. -/
noncomputable def unitChannelCoordDeriv (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (m : Fin M) (n : Fin N) : ℂ :=
  unitChannel P xPa m n * ((((P.userX m - xPa n) / (userPaDist P xPa m n) ^ 2 : ℝ) : ℂ) -
      Complex.I * (((2 * Real.pi / guidedWavelength P -
          (2 * Real.pi / wavelength P) *
            ((P.userX m - xPa n) / userPaDist P xPa m n) : ℝ) : ℂ)))

/-- Definitional unfolding of `unitChannelCoordDeriv`. -/
theorem unitChannelCoordDeriv_def (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (m : Fin M) (n : Fin N) :
    unitChannelCoordDeriv P xPa m n =
      unitChannel P xPa m n * ((((P.userX m - xPa n) / (userPaDist P xPa m n) ^ 2 : ℝ) : ℂ) -
        Complex.I * (((2 * Real.pi / guidedWavelength P -
            (2 * Real.pi / wavelength P) *
              ((P.userX m - xPa n) / userPaDist P xPa m n) : ℝ) : ℂ))) := by rfl

/-- Exact coordinate derivative of $x \mapsto C_{m,n}(\mathrm{Function.update}\ xPa\ n\ x)$ at
$x_n^p$ whenever $d > 0$. -/
theorem hasDerivAt_unitChannel_coord (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (m : Fin M) (n : Fin N) (hd : 0 < P.d) :
    HasDerivAt (fun x ↦ unitChannel P (Function.update xPa n x) m n)
      (unitChannelCoordDeriv P xPa m n) (xPa n) := by
  let r : ℝ → ℝ := fun t ↦ userPaDist P (Function.update xPa n t) m n
  let r' := -(P.userX m - xPa n) / userPaDist P xPa m n
  have hpos := userPaDist_pos P xPa m n hd
  have hr : HasDerivAt r r' (xPa n) := by
    have hsq : HasDerivAt (fun t : ℝ ↦ (r t) ^ 2) (-2 * (P.userX m - xPa n)) (xPa n) := by
      have hfun : (fun t : ℝ ↦ (r t) ^ 2) =
          fun t : ℝ ↦ (P.userX m - t) ^ 2 + ((P.userY m - waveguideY P n) ^ 2 + P.d ^ 2) := by
        ext t; simp only [r, userPaDist_sq_eq]; simp [add_assoc]
      rw [hfun]
      have h1 : HasDerivAt (fun t : ℝ ↦ P.userX m - t) (-1) (xPa n) := by
        simpa using (hasDerivAt_id (xPa n)).const_sub (P.userX m)
      have h2 : HasDerivAt (fun t : ℝ ↦ (P.userX m - t) ^ 2)
          ((-2 : ℝ) * (P.userX m - xPa n)) (xPa n) := by convert (h1.pow 2) using 1; ring
      simpa using h2.add_const ((P.userY m - waveguideY P n) ^ 2 + P.d ^ 2)
    have hfun : r = fun t : ℝ ↦ Real.sqrt ((r t) ^ 2) := by
      ext t; exact (Real.sqrt_sq (userPaDist_nonneg P _ m n)).symm
    rw [hfun]
    convert hsq.sqrt (by simpa [r] using pow_ne_zero 2 hpos.ne') using 1
    rw [show r (xPa n) = userPaDist P xPa m n by simp [r], Real.sqrt_sq hpos.le]
    simp only [r']; field_simp [hpos.ne']
  have hr_c_ne : (r (xPa n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by simpa [r] using hpos.ne')
  let φ : ℝ → ℝ := fun t ↦ waveguidePhase P (Function.update xPa n t) n
  let φ' := 2 * Real.pi / guidedWavelength P
  have hφ : HasDerivAt φ φ' (xPa n) := by
    have hfun : φ = fun t : ℝ ↦ φ' * (t - P.x0) := by ext t; simp [φ, φ', waveguidePhase_def]
    rw [hfun]
    have hsub : HasDerivAt (fun t : ℝ ↦ t - P.x0) 1 (xPa n) := by
      simpa using (hasDerivAt_id (xPa n)).sub_const P.x0
    convert hsub.const_mul φ' using 1; ring
  have hexp1 : HasDerivAt (fun t : ℝ ↦ phaseShiftVec P (Function.update xPa n t) n)
      (phaseShiftVec P xPa n * (-Complex.I * (φ' : ℂ))) (xPa n) := by
    have h1 := (hφ.ofReal_comp.const_mul (-Complex.I)).cexp
    have hfun1 : (fun t : ℝ ↦ Complex.exp (-Complex.I * (φ t : ℂ))) =
        fun t : ℝ ↦ phaseShiftVec P (Function.update xPa n t) n := by
      ext t; simp [φ, phaseShiftVec_apply]
    rw [hfun1] at h1; simpa [φ, phaseShiftVec_apply] using h1
  let ψ : ℝ → ℝ := fun t ↦ 2 * Real.pi / wavelength P * r t
  have hexp2 :=
    ((hr.const_mul (2 * Real.pi / wavelength P)).ofReal_comp.const_mul (-Complex.I)).cexp
  have hfun : (fun t : ℝ ↦ unitChannel P (Function.update xPa n t) m n) =
      ((fun t : ℝ ↦ phaseShiftVec P (Function.update xPa n t) n) *
        (fun t : ℝ ↦ Complex.exp (-Complex.I * (ψ t : ℂ)))) *
      (fun t : ℝ ↦ (r t : ℂ))⁻¹ := by
    ext t; simp [unitChannel_def, div_eq_mul_inv, ψ, r]
  rw [hfun]; convert (hexp1.mul hexp2).mul (hr.ofReal_comp.inv hr_c_ne) using 1
  simp only [unitChannelCoordDeriv_def, unitChannel_def, div_eq_mul_inv,
    Pi.mul_apply, Pi.inv_apply, Function.update_eq_self, r, r', φ']
  push_cast; ring

private theorem hasDerivAt_unitChannel_coord_any (P : UplinkPass N M) (xPa : Fin N → ℝ)
    (m : Fin M) (n n' : Fin N) (hd : 0 < P.d) :
    HasDerivAt (fun x : ℝ ↦ unitChannel P (Function.update xPa n x) m n')
      (if n' = n then unitChannelCoordDeriv P xPa m n else 0) (xPa n) := by
  by_cases h : n' = n
  · subst h; simpa using hasDerivAt_unitChannel_coord P xPa m n' hd
  · have hconst : (fun x : ℝ ↦ unitChannel P (Function.update xPa n x) m n') =
        fun _ : ℝ ↦ unitChannel P xPa m n' := by
      ext x
      have hdist : userPaDist P (Function.update xPa n x) m n' = userPaDist P xPa m n' := by
        simp [userPaDist_eq_sqrt, h]
      simp [unitChannel_def, phaseShiftVec_apply, waveguidePhase_def, hdist, h]
    rw [hconst]; simp only [h, ↓reduceIte]; exact hasDerivAt_const (xPa n) _

/-- Exact partial derivative $\frac{\partial f_1}{\partial x_n^p}$ of the $\mathcal{P}_3$
objective $f_1(\bm{\Psi}^p)$ with respect to the $n$-th pinching-antenna coordinate $x_n^p$. -/
noncomputable def f1PositionCoordDeriv (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) (n : Fin N) : ℝ :=
  ∑ m : Fin M, (2 * Real.sqrt (pathLossCoeff P) * Real.sqrt (1 + alpha m) * Real.sqrt (p m) *
        (star (beta m n) * unitChannelCoordDeriv P xPa m n).re -
      ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ m ≤ i), pathLossCoeff P * p i *
          ((∑ n' : Fin N, (star (beta m n) * beta m n' *
                unitChannelCoordDeriv P xPa i n * star (unitChannel P xPa i n')).re) +
            (∑ n' : Fin N, (star (beta m n') * beta m n *
                unitChannel P xPa i n' * star (unitChannelCoordDeriv P xPa i n)).re)))

/-- Definitional unfolding of `f1PositionCoordDeriv`. -/
theorem f1PositionCoordDeriv_def (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) (n : Fin N) :
    f1PositionCoordDeriv P p alpha beta xPa n =
      ∑ m : Fin M, (2 * Real.sqrt (pathLossCoeff P) * Real.sqrt (1 + alpha m) * Real.sqrt (p m) *
          (star (beta m n) * unitChannelCoordDeriv P xPa m n).re -
        ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ m ≤ i), pathLossCoeff P * p i *
            ((∑ n' : Fin N, (star (beta m n) * beta m n' *
                  unitChannelCoordDeriv P xPa i n * star (unitChannel P xPa i n')).re) +
              (∑ n' : Fin N, (star (beta m n') * beta m n *
                  unitChannel P xPa i n' * star (unitChannelCoordDeriv P xPa i n)).re))) := by rfl

/-- Exact coordinate derivative of $x \mapsto f_1(\mathrm{Function.update}\ xPa\ n\ x)$ at
$x_n^p$ whenever $d > 0$. -/
theorem hasDerivAt_f1PositionObjective_coord (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) (n : Fin N) (hd : 0 < P.d) :
    HasDerivAt (fun x ↦ f1PositionObjective P p alpha beta (Function.update xPa n x))
      (f1PositionCoordDeriv P p alpha beta xPa n) (xPa n) := by
  have hfun : (fun x : ℝ ↦ f1PositionObjective P p alpha beta (Function.update xPa n x)) =
      fun x : ℝ ↦ f2PositionExpanded P p alpha beta (Function.update xPa n x) := by
    ext x; exact f1PositionObjective_eq_f2PositionExpanded P p alpha beta _
  rw [hfun, f1PositionCoordDeriv_def]; simp only [f2PositionExpanded_def]
  refine HasDerivAt.fun_sum fun m _ ↦ ?_
  have hsum : HasDerivAt
      (fun x : ℝ ↦ ∑ n' : Fin N, star (beta m n') * unitChannel P (Function.update xPa n x) m n')
      (star (beta m n) * unitChannelCoordDeriv P xPa m n) (xPa n) := by
    convert HasDerivAt.fun_sum (fun n' (_ : n' ∈ Finset.univ) ↦
      (hasDerivAt_unitChannel_coord_any P xPa m n n' hd).const_mul (star (beta m n'))) using 1
    simp [mul_ite]
  have hre : HasDerivAt (fun x : ℝ ↦
        (∑ n' : Fin N, star (beta m n') * unitChannel P (Function.update xPa n x) m n').re)
      (star (beta m n) * unitChannelCoordDeriv P xPa m n).re (xPa n) :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (xPa n) hsum
  refine (hre.const_mul _).sub (HasDerivAt.fun_sum fun i _ ↦ ?_)
  have hinner (n1 n2 : Fin N) : HasDerivAt (fun x : ℝ ↦ pathLossCoeff P * p i *
        (star (beta m n1) * beta m n2 * unitChannel P (Function.update xPa n x) i n1 *
          star (unitChannel P (Function.update xPa n x) i n2)).re)
      (pathLossCoeff P * p i * ((if n1 = n then
            (star (beta m n) * beta m n2 * unitChannelCoordDeriv P xPa i n *
              star (unitChannel P xPa i n2)).re else 0) +
         (if n2 = n then (star (beta m n1) * beta m n * unitChannel P xPa i n1 *
              star (unitChannelCoordDeriv P xPa i n)).re else 0))) (xPa n) := by
    have h1 := (hasDerivAt_unitChannel_coord_any P xPa i n n1 hd).const_mul
      (star (beta m n1) * beta m n2)
    have h2 : HasDerivAt (fun x : ℝ ↦ star (unitChannel P (Function.update xPa n x) i n2))
        (star (if n2 = n then unitChannelCoordDeriv P xPa i n else 0)) (xPa n) :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (xPa n)
        (hasDerivAt_unitChannel_coord_any P xPa i n n2 hd)
    have hre' : HasDerivAt (fun x : ℝ ↦ (star (beta m n1) * beta m n2 *
          unitChannel P (Function.update xPa n x) i n1 *
          star (unitChannel P (Function.update xPa n x) i n2)).re) _ (xPa n) :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (xPa n) (h1.mul h2)
    convert hre'.const_mul (pathLossCoeff P * p i) using 2
    by_cases hn1 : n1 = n <;> by_cases hn2 : n2 = n <;>
      simp [hn1, hn2, Function.update_eq_self]
  convert HasDerivAt.fun_sum (fun n1 (_ : n1 ∈ Finset.univ) ↦
    HasDerivAt.fun_sum (fun n2 (_ : n2 ∈ Finset.univ) ↦ hinner n1 n2)) using 1
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1; congr 1
  · rw [Finset.sum_comm]; simp
  · simp

/-- Literal printed expression $D_m$ from Eq. (13a). -/
noncomputable def printedDm (P : UplinkPass N M) (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N) : ℂ :=
  unitChannel P xPa m n * (((P.userX m - xPa n) / (userPaDist P xPa m n) ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `printedDm`. -/
theorem printedDm_def (P : UplinkPass N M) (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N) :
    printedDm P xPa m n =
      unitChannel P xPa m n * (((P.userX m - xPa n) / (userPaDist P xPa m n) ^ 2 : ℝ) : ℂ) := by
  rfl

/-- Literal printed expression $E_m$ from Eq. (13b). -/
noncomputable def printedEm (P : UplinkPass N M) (p : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N) : ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ m ≤ i), ∑ n' ∈ Finset.univ.erase n,
      ((pathLossCoeff P * p i : ℝ) : ℂ) * star (beta m n) * beta m n' *
        star (unitChannel P xPa m n') * printedDm P xPa m n

/-- Definitional unfolding of `printedEm`. -/
theorem printedEm_def (P : UplinkPass N M) (p : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N) :
    printedEm P p beta xPa m n =
      ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ m ≤ i), ∑ n' ∈ Finset.univ.erase n,
        ((pathLossCoeff P * p i : ℝ) : ℂ) * star (beta m n) * beta m n' *
          star (unitChannel P xPa m n') * printedDm P xPa m n := by rfl

/-- Literal printed expression $F_m$ from Eq. (13c). -/
noncomputable def printedFm (P : UplinkPass N M) (p : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N) : ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ m ≤ i),
    ((2 * pathLossCoeff P * p i * ‖beta m n‖ ^ 2 : ℝ) : ℂ) * (Complex.exp (-Complex.I *
        ((2 * Real.pi / wavelength P * (userPaDist P xPa m n) ^ 2 : ℝ) : ℂ)) *
        (((xPa n - P.userX m) / (userPaDist P xPa m n) ^ 4 : ℝ) : ℂ))

/-- Definitional unfolding of `printedFm`. -/
theorem printedFm_def (P : UplinkPass N M) (p : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) (m : Fin M) (n : Fin N) :
    printedFm P p beta xPa m n =
      ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ m ≤ i),
        ((2 * pathLossCoeff P * p i * ‖beta m n‖ ^ 2 : ℝ) : ℂ) * (Complex.exp (-Complex.I *
            ((2 * Real.pi / wavelength P * (userPaDist P xPa m n) ^ 2 : ℝ) : ℂ)) *
            (((xPa n - P.userX m) / (userPaDist P xPa m n) ^ 4 : ℝ) : ℂ)) := by rfl

/-- Literal printed coordinate gradient $\nabla_{x_n^p} f_2$ from Eq. (12). -/
noncomputable def printedGradF2 (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) (n : Fin N) : ℂ :=
  ∑ m : Fin M, (((pathLossCoeff P * Real.sqrt (1 + alpha m) * Real.sqrt (p m) : ℝ) : ℂ) *
      star (beta m n) * printedDm P xPa m n - printedEm P p beta xPa m n -
      printedFm P p beta xPa m n)

/-- Definitional unfolding of `printedGradF2`. -/
theorem printedGradF2_def (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) (n : Fin N) :
    printedGradF2 P p alpha beta xPa n =
      ∑ m : Fin M, (((pathLossCoeff P * Real.sqrt (1 + alpha m) * Real.sqrt (p m) : ℝ) : ℂ) *
          star (beta m n) * printedDm P xPa m n - printedEm P p beta xPa m n -
          printedFm P p beta xPa m n) := by rfl

/-- Counterexample on `simulationPass` under strict feasibility ($x_n^p \in [-D_x, D_x]$,
$0 < p_m \le P_{\max}$, $\alpha_m > 0$) demonstrating that `printedGradF2` in Eqs. (12)–(13)
does not equal `f1PositionCoordDeriv` (either in real part or as a complex number). -/
theorem printedGradF2_ne_f1PositionCoordDeriv_simulationPass :
    ∃ (xPa : Fin 4 → ℝ) (p alpha : Fin 4 → ℝ) (beta : Fin 4 → Fin 4 → ℂ) (n : Fin 4),
      IsFeasibleAllocation simulationPass xPa p ∧ (∀ m, 0 < p m) ∧ (∀ m, 0 < alpha m) ∧
        (printedGradF2 simulationPass p alpha beta xPa n).re ≠
          f1PositionCoordDeriv simulationPass p alpha beta xPa n ∧
        printedGradF2 simulationPass p alpha beta xPa n ≠
          (f1PositionCoordDeriv simulationPass p alpha beta xPa n : ℂ) := by
  let xPa : Fin 4 → ℝ := fun _ ↦ 12; let p : Fin 4 → ℝ := fun _ ↦ simulationPass.Pmax
  let alpha : Fin 4 → ℝ := fun _ ↦ 1
  let C := unitChannel simulationPass xPa 3 0; let w : ℂ := Complex.I * C
  let beta : Fin 4 → Fin 4 → ℂ := fun m n ↦ if m = 3 ∧ n = 0 then w else 0
  have hAdm := admissiblePass_simulationPass
  refine ⟨xPa, p, alpha, beta, 0, (isFeasibleAllocation_iff simulationPass xPa p).mpr
    ⟨(isFeasiblePosition_iff simulationPass xPa).mpr
      fun _ ↦ by simp only [xPa, simulationPass_Dx]; norm_num,
     (isFeasiblePower_iff simulationPass p).mpr fun _ ↦ ⟨hAdm.Pmax_nonneg, le_rfl⟩⟩,
    fun _ ↦ hAdm.hPmax, fun _ ↦ zero_lt_one, ?_⟩
  have hx3 : simulationPass.userX 3 - xPa 0 = 0 := by
    simp only [xPa, simulationPass_userX]; norm_num
  have hD3 : printedDm simulationPass xPa 3 0 = 0 := by rw [printedDm_def, hx3]; simp
  have hbm : ∀ m ≠ 3, beta m 0 = 0 := fun m hm ↦ by simp [beta, hm]
  have hprint0 : printedGradF2 simulationPass p alpha beta xPa 0 = 0 := by
    have hx3' : xPa 0 - simulationPass.userX 3 = 0 := by linarith
    have hF3 : printedFm simulationPass p beta xPa 3 0 = 0 := by
      simp only [printedFm_def, hx3', zero_div, Complex.ofReal_zero, mul_zero,
        Finset.sum_const_zero]
    have hE3 : printedEm simulationPass p beta xPa 3 0 = 0 := by simp [printedEm_def, hD3]
    have hEm : ∀ m ≠ 3, printedEm simulationPass p beta xPa m 0 = 0 :=
      fun m hm ↦ by simp [printedEm_def, hbm m hm]
    have hFm : ∀ m ≠ 3, printedFm simulationPass p beta xPa m 0 = 0 :=
      fun m hm ↦ by simp [printedFm_def, hbm m hm]
    rw [printedGradF2_def, Fin.sum_univ_four]; simp [hD3, hE3, hF3, hbm, hEm, hFm]
  have hderiv3 : unitChannelCoordDeriv simulationPass xPa 3 0 =
      C * (-Complex.I * ((2 * Real.pi / guidedWavelength simulationPass : ℝ) : ℂ)) := by
    rw [unitChannelCoordDeriv_def, hx3]; simp [C]
  have hCmul : C * star C = (((userPaDist simulationPass xPa 3 0) ^ 2)⁻¹ : ℝ) := by
    rw [unitChannel_mul_conj simulationPass xPa 3 0 hAdm.hd, Complex.ofReal_inv]
  have hstarw : star w = -Complex.I * star C := by simp [w]
  have hlin_re : (star w * unitChannelCoordDeriv simulationPass xPa 3 0).re =
      -(2 * Real.pi / guidedWavelength simulationPass) *
        ((userPaDist simulationPass xPa 3 0) ^ 2)⁻¹ := by
    have hmul : star w * unitChannelCoordDeriv simulationPass xPa 3 0 =
        ((-((2 * Real.pi / guidedWavelength simulationPass) *
          ((userPaDist simulationPass xPa 3 0) ^ 2)⁻¹) : ℝ) : ℂ) := by
      rw [hstarw, hderiv3]
      calc (-Complex.I * star C) *
            (C * (-Complex.I * ((2 * Real.pi / guidedWavelength simulationPass : ℝ) : ℂ)))
          = (Complex.I * Complex.I) * ((2 * Real.pi / guidedWavelength simulationPass : ℝ) : ℂ) *
              (C * star C) := by ring
        _ = _ := by rw [Complex.I_mul_I, hCmul]; push_cast; ring
    rw [hmul, Complex.ofReal_re]; ring
  have hquad0 :
      (star w * w * unitChannelCoordDeriv simulationPass xPa 3 0 * star C).re +
      (star w * w * C * star (unitChannelCoordDeriv simulationPass xPa 3 0)).re = 0 := by
    have hconj : star w * w * C * star (unitChannelCoordDeriv simulationPass xPa 3 0) =
        star (star w * w * unitChannelCoordDeriv simulationPass xPa 3 0 * star C) := by
      simp only [star_mul', star_star]; ring
    rw [show (star w * w * C * star (unitChannelCoordDeriv simulationPass xPa 3 0)).re =
        (star w * w * unitChannelCoordDeriv simulationPass xPa 3 0 * star C).re by
        rw [hconj, Complex.star_def, Complex.conj_re]]
    have hww : star w * w = (((userPaDist simulationPass xPa 3 0) ^ 2)⁻¹ : ℝ) := by
      rw [hstarw]; calc (-Complex.I * star C) * (Complex.I * C) =
          (-(Complex.I * Complex.I)) * (C * star C) := by ring
        _ = _ := by rw [Complex.I_mul_I, hCmul]; ring
    have hprod : star w * w * unitChannelCoordDeriv simulationPass xPa 3 0 * star C =
        Complex.I * (((-(((userPaDist simulationPass xPa 3 0) ^ 2)⁻¹ *
          (2 * Real.pi / guidedWavelength simulationPass) *
          ((userPaDist simulationPass xPa 3 0) ^ 2)⁻¹)) : ℝ) : ℂ) := by
      rw [hww, hderiv3]
      calc ((((userPaDist simulationPass xPa 3 0) ^ 2)⁻¹ : ℝ) : ℂ) *
            (C * (-Complex.I * ((2 * Real.pi / guidedWavelength simulationPass : ℝ) : ℂ))) *
            star C
          = Complex.I * (-((((userPaDist simulationPass xPa 3 0) ^ 2)⁻¹ : ℝ) : ℂ) *
              ((2 * Real.pi / guidedWavelength simulationPass : ℝ) : ℂ) * (C * star C)) := by ring
        _ = _ := by rw [hCmul]; push_cast; ring
    rw [hprod]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, Complex.ofReal_im,
      mul_zero, sub_self, add_zero]
  have htrue : f1PositionCoordDeriv simulationPass p alpha beta xPa 0 =
      2 * Real.sqrt (pathLossCoeff simulationPass) * Real.sqrt (1 + alpha 3) * Real.sqrt (p 3) *
        (-(2 * Real.pi / guidedWavelength simulationPass) *
          ((userPaDist simulationPass xPa 3 0) ^ 2)⁻¹) := by
    rw [f1PositionCoordDeriv_def, Finset.sum_eq_single 3]
    · have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ (3 : Fin 4) ≤ i) = {3} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ le_antisymm (Fin.le_last i) h, fun h ↦ h ▸ le_rfl⟩
      rw [hfilt, Finset.sum_singleton, Finset.sum_eq_single 0, Finset.sum_eq_single 0]
      · simp only [beta, and_self, ↓reduceIte, hlin_re]
        dsimp only [C] at hquad0
        rw [hquad0, mul_zero, sub_zero]
      · intro n' _ hn'; simp [beta, hn']
      · intro h; exact (h (Finset.mem_univ 0)).elim
      · intro n' _ hn'; simp [beta, hn']
      · intro h; exact (h (Finset.mem_univ 0)).elim
    · intro m _ hm; simp [beta, hm]
    · intro h; exact (h (Finset.mem_univ 3)).elim
  have hneg : f1PositionCoordDeriv simulationPass p alpha beta xPa 0 < 0 := by
    rw [htrue]
    have h1 := sqrt_pathLossCoeff_pos hAdm.hc hAdm.hfc
    have h2 : 0 < Real.sqrt (1 + alpha 3) := Real.sqrt_pos.mpr (by simp [alpha])
    have h3 : 0 < Real.sqrt (p 3) := Real.sqrt_pos.mpr hAdm.hPmax
    have h4 := div_pos (by positivity : 0 < 2 * Real.pi)
      (guidedWavelength_pos hAdm.hc hAdm.hfc hAdm.hneff)
    have h5 := inv_pos.mpr (sq_pos_of_pos (userPaDist_pos simulationPass xPa 3 0 hAdm.hd))
    have hpos : 0 < 2 * Real.sqrt (pathLossCoeff simulationPass) * Real.sqrt (1 + alpha 3) *
        Real.sqrt (p 3) * ((2 * Real.pi / guidedWavelength simulationPass) *
          ((userPaDist simulationPass xPa 3 0) ^ 2)⁻¹) := by positivity
    linarith
  have hre_ne : (printedGradF2 simulationPass p alpha beta xPa 0).re ≠
      f1PositionCoordDeriv simulationPass p alpha beta xPa 0 := by
    rw [hprint0, Complex.zero_re]; exact hneg.ne'
  exact ⟨hre_ne, fun h ↦ hre_ne (by rw [h, Complex.ofReal_re])⟩

/-! ### Section 3: Algorithm 1 — Backtracking Coordinate Ascent -/

/-- Exact backtracking iteration count $\lfloor \log_3(l_0 / l_{\min}) \rfloor + 1$ for
Algorithm 1 with geometric step-size reduction $l \leftarrow l / 3$. -/
noncomputable def gdBacktrackTrials (l0 lMin : ℝ) : ℕ :=
  Nat.floor (Real.log (l0 / lMin) / Real.log 3) + 1

/-- Definitional unfolding of `gdBacktrackTrials`. -/
theorem gdBacktrackTrials_def (l0 lMin : ℝ) :
    gdBacktrackTrials l0 lMin = Nat.floor (Real.log (l0 / lMin) / Real.log 3) + 1 := by rfl

/-- After `gdBacktrackTrials l0 lMin` divisions by $3$, the backtracking step size drops strictly
below $l_{\min}$ whenever $0 < l_{\min} \le l_0$. -/
theorem div_three_pow_gdBacktrackTrials_lt {l0 lMin : ℝ} (hlMin : 0 < lMin) (hle : lMin ≤ l0) :
    l0 / (3 : ℝ) ^ (gdBacktrackTrials l0 lMin) < lMin := by
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hlt_floor : Real.log (l0 / lMin) / Real.log 3 < (gdBacktrackTrials l0 lMin : ℝ) := by
    rw [gdBacktrackTrials_def, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  have hlog_lt : Real.log (l0 / lMin) < Real.log ((3 : ℝ) ^ gdBacktrackTrials l0 lMin) := by
    rw [Real.log_pow]; exact (div_lt_iff₀ hlog3).mp hlt_floor
  have hpow_pos : 0 < (3 : ℝ) ^ gdBacktrackTrials l0 lMin := by positivity
  have hratio : l0 / lMin < (3 : ℝ) ^ gdBacktrackTrials l0 lMin :=
    (Real.log_lt_log_iff (div_pos (lt_of_lt_of_le hlMin hle) hlMin) hpow_pos).mp hlog_lt
  rw [div_lt_iff₀ hpow_pos]; linarith [(div_lt_iff₀ hlMin).mp hratio]

/-- Backtracking line-search coordinate update in Algorithm 1, dividing
the step size by $3$ (`l ↦ l / 3`) for up to `numTrials` backtracking steps and retaining the
previous coordinate if no trial succeeds before $l < l_{\min}$. -/
noncomputable def gdCoordStep (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials : ℕ) (n : Fin N)
    (xPa : Fin N → ℝ) : Fin N → ℝ :=
  match numTrials with
  | 0 => xPa
  | k + 1 =>
    let xNew := xPa n + l0 * f1PositionCoordDeriv P p alpha beta xPa n
    let xPaNew := Function.update xPa n xNew
    if lMin ≤ l0 ∧ (-P.Dx ≤ xNew ∧ xNew ≤ P.Dx) ∧
        f1PositionObjective P p alpha beta xPa < f1PositionObjective P p alpha beta xPaNew then
      xPaNew
    else gdCoordStep P p alpha beta (l0 / 3) lMin k n xPa

/-- Base case (`numTrials = 0`) of `gdCoordStep`. -/
@[simp, grind =]
theorem gdCoordStep_zero (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (n : Fin N) (xPa : Fin N → ℝ) :
    gdCoordStep P p alpha beta l0 lMin 0 n xPa = xPa := by rfl

/-- Inductive step (`numTrials = k + 1`) of `gdCoordStep`. -/
theorem gdCoordStep_succ (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (k : ℕ) (n : Fin N) (xPa : Fin N → ℝ) :
    gdCoordStep P p alpha beta l0 lMin (k + 1) n xPa =
      let xNew := xPa n + l0 * f1PositionCoordDeriv P p alpha beta xPa n
      let xPaNew := Function.update xPa n xNew
      if lMin ≤ l0 ∧ (-P.Dx ≤ xNew ∧ xNew ≤ P.Dx) ∧
          f1PositionObjective P p alpha beta xPa < f1PositionObjective P p alpha beta xPaNew then
        xPaNew
      else gdCoordStep P p alpha beta (l0 / 3) lMin k n xPa := by rfl

private theorem gdCoordStep_eq_self_of_lt (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) {l0 lMin : ℝ} (hlMin : 0 < lMin) (hlt : l0 < lMin)
    (numTrials : ℕ) (n : Fin N) (xPa : Fin N → ℝ) :
    gdCoordStep P p alpha beta l0 lMin numTrials n xPa = xPa := by
  induction numTrials generalizing l0 with
  | zero => exact gdCoordStep_zero P p alpha beta l0 lMin n xPa
  | succ k ih =>
    rw [gdCoordStep_succ]; dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ (hlt.not_ge h.1).elim]; exact ih (by linarith)

/-- Running `gdCoordStep` for more than `gdBacktrackTrials l0 lMin` trials produces the exact
same iterate when $0 < l_{\min} \le l_0$, because the step size falls strictly below $l_{\min}$. -/
theorem gdCoordStep_add_eq_of_gdBacktrackTrials (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) {l0 lMin : ℝ} (hlMin : 0 < lMin) (hle : lMin ≤ l0)
    (r : ℕ) (n : Fin N) (xPa : Fin N → ℝ) :
    gdCoordStep P p alpha beta l0 lMin (gdBacktrackTrials l0 lMin + r) n xPa =
      gdCoordStep P p alpha beta l0 lMin (gdBacktrackTrials l0 lMin) n xPa := by
  have aux : ∀ k l0, l0 / (3 : ℝ) ^ k < lMin →
      gdCoordStep P p alpha beta l0 lMin (k + r) n xPa =
        gdCoordStep P p alpha beta l0 lMin k n xPa := by
    intro k
    induction k with
    | zero =>
      intro l0 hlt; simp only [pow_zero, div_one] at hlt
      rw [zero_add, gdCoordStep_zero]
      exact gdCoordStep_eq_self_of_lt P p alpha beta hlMin hlt r n xPa
    | succ k ih =>
      intro l0 hlt; rw [Nat.succ_add, gdCoordStep_succ, gdCoordStep_succ]; dsimp only
      split_ifs with h
      · rfl
      · apply ih; rw [div_div, ← pow_succ']; exact hlt
  exact aux (gdBacktrackTrials l0 lMin) l0 (div_three_pow_gdBacktrackTrials_lt hlMin hle)

/-- Full $N$-waveguide sweep of Algorithm 1 updating
$x_1^p, \dots, x_N^p$ sequentially by backtracking gradient ascent. -/
noncomputable def gdPositionSweep (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials : ℕ) (xPa : Fin N → ℝ) : Fin N → ℝ :=
  Fin.foldl N (fun x n ↦ gdCoordStep P p alpha beta l0 lMin numTrials n x) xPa

/-- Definitional unfolding of `gdPositionSweep`. -/
theorem gdPositionSweep_def (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials : ℕ) (xPa : Fin N → ℝ) :
    gdPositionSweep P p alpha beta l0 lMin numTrials xPa =
      Fin.foldl N (fun x n ↦ gdCoordStep P p alpha beta l0 lMin numTrials n x) xPa := by rfl

/-- `T` outer iterations of Algorithm 1's `Repeat` loop, applying
`gdPositionSweep` `T` times starting from `xPa`. -/
noncomputable def gdPositionRun (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials T : ℕ) (xPa : Fin N → ℝ) : Fin N → ℝ :=
  (gdPositionSweep P p alpha beta l0 lMin numTrials)^[T] xPa

/-- Definitional unfolding of `gdPositionRun`. -/
theorem gdPositionRun_def (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials T : ℕ) (xPa : Fin N → ℝ) :
    gdPositionRun P p alpha beta l0 lMin numTrials T xPa =
      (gdPositionSweep P p alpha beta l0 lMin numTrials)^[T] xPa := by rfl

/-- Zero outer iterations of `gdPositionRun` return the initial PA position vector. -/
@[simp, grind =]
theorem gdPositionRun_zero (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials : ℕ) (xPa : Fin N → ℝ) :
    gdPositionRun P p alpha beta l0 lMin numTrials 0 xPa = xPa := by rfl

/-- One additional outer iteration of `gdPositionRun` applies `gdPositionSweep`. -/
theorem gdPositionRun_succ (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials T : ℕ) (xPa : Fin N → ℝ) :
    gdPositionRun P p alpha beta l0 lMin numTrials (T + 1) xPa =
      gdPositionSweep P p alpha beta l0 lMin numTrials
        (gdPositionRun P p alpha beta l0 lMin numTrials T xPa) :=
  Function.iterate_succ_apply' _ T xPa

/-- Every backtracking coordinate update in Algorithm 1 preserves PA position feasibility. -/
theorem isFeasiblePosition_gdCoordStep (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials : ℕ) (n : Fin N)
    {xPa : Fin N → ℝ} (hxPa : IsFeasiblePosition P xPa) :
    IsFeasiblePosition P (gdCoordStep P p alpha beta l0 lMin numTrials n xPa) := by
  induction numTrials generalizing l0 with
  | zero => exact hxPa
  | succ k ih =>
    rw [gdCoordStep_succ]; dsimp only
    split_ifs with h
    · rw [isFeasiblePosition_iff] at hxPa ⊢
      intro n'; by_cases hn' : n' = n
      · subst hn'; simp only [Function.update_self]; exact h.2.1
      · simp only [Function.update_of_ne hn']; exact hxPa n'
    · exact ih (l0 / 3)

/-- Every backtracking coordinate update monotonically increases or preserves
`f1PositionObjective`. -/
theorem f1PositionObjective_le_gdCoordStep (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials : ℕ) (n : Fin N) (xPa : Fin N → ℝ) :
    f1PositionObjective P p alpha beta xPa ≤
      f1PositionObjective P p alpha beta
        (gdCoordStep P p alpha beta l0 lMin numTrials n xPa) := by
  induction numTrials generalizing l0 with
  | zero => exact le_rfl
  | succ k ih =>
    rw [gdCoordStep_succ]; dsimp only
    split_ifs with h
    · exact h.2.2.le
    · exact ih (l0 / 3)

/-- Every backtracking coordinate update monotonically increases or preserves `f2Objective`. -/
theorem f2Objective_le_gdCoordStep (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials : ℕ) (n : Fin N) (xPa : Fin N → ℝ) :
    f2Objective P xPa p alpha beta ≤
      f2Objective P (gdCoordStep P p alpha beta l0 lMin numTrials n xPa) p alpha beta := by
  rw [f2Objective_eq_const_add_f1PositionObjective P xPa,
    f2Objective_eq_const_add_f1PositionObjective P (gdCoordStep _ _ _ _ _ _ _ _ _)]
  gcongr; exact f1PositionObjective_le_gdCoordStep P p alpha beta l0 lMin numTrials n xPa

private theorem foldl_invariant {α : Type*} (Q : α → Prop) (k : ℕ) (step : α → Fin k → α)
    (hstep : ∀ x n, Q x → Q (step x n)) (x0 : α) (hx0 : Q x0) :
    Q (Fin.foldl k step x0) := by
  induction k generalizing x0 with
  | zero => simpa [Fin.foldl_zero] using hx0
  | succ k ih =>
    rw [Fin.foldl_succ]
    exact ih (fun x i ↦ step x i.succ) (fun x i hx ↦ hstep x i.succ hx) (step x0 0)
      (hstep x0 0 hx0)

/-- A full $N$-waveguide sweep of Algorithm 1 preserves PA position feasibility. -/
theorem isFeasiblePosition_gdPositionSweep (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials : ℕ)
    {xPa : Fin N → ℝ} (hxPa : IsFeasiblePosition P xPa) :
    IsFeasiblePosition P (gdPositionSweep P p alpha beta l0 lMin numTrials xPa) := by
  rw [gdPositionSweep_def]
  exact foldl_invariant (IsFeasiblePosition P) N
    (fun x n ↦ gdCoordStep P p alpha beta l0 lMin numTrials n x)
    (fun _ n hx ↦ isFeasiblePosition_gdCoordStep P p alpha beta l0 lMin numTrials n hx) xPa hxPa

/-- A full $N$-waveguide sweep monotonically increases or preserves `f1PositionObjective`. -/
theorem f1PositionObjective_le_gdPositionSweep (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials : ℕ) (xPa : Fin N → ℝ) :
    f1PositionObjective P p alpha beta xPa ≤
      f1PositionObjective P p alpha beta
        (gdPositionSweep P p alpha beta l0 lMin numTrials xPa) := by
  rw [gdPositionSweep_def]
  refine foldl_invariant
    (fun x ↦ f1PositionObjective P p alpha beta xPa ≤ f1PositionObjective P p alpha beta x) N
    (fun x n ↦ gdCoordStep P p alpha beta l0 lMin numTrials n x) ?_ xPa le_rfl
  intro x n hle
  exact hle.trans (f1PositionObjective_le_gdCoordStep P p alpha beta l0 lMin numTrials n x)

/-- A full $N$-waveguide sweep monotonically increases or preserves `f2Objective`. -/
theorem f2Objective_le_gdPositionSweep (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials : ℕ) (xPa : Fin N → ℝ) :
    f2Objective P xPa p alpha beta ≤
      f2Objective P (gdPositionSweep P p alpha beta l0 lMin numTrials xPa) p alpha beta := by
  rw [f2Objective_eq_const_add_f1PositionObjective P xPa,
    f2Objective_eq_const_add_f1PositionObjective P (gdPositionSweep _ _ _ _ _ _ _ _)]
  gcongr; exact f1PositionObjective_le_gdPositionSweep P p alpha beta l0 lMin numTrials xPa

/-- `T` outer iterations of Algorithm 1 preserve PA position feasibility. -/
theorem isFeasiblePosition_gdPositionRun (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials T : ℕ)
    {xPa : Fin N → ℝ} (hxPa : IsFeasiblePosition P xPa) :
    IsFeasiblePosition P (gdPositionRun P p alpha beta l0 lMin numTrials T xPa) := by
  induction T with
  | zero => exact hxPa
  | succ T ih =>
    rw [gdPositionRun_succ]
    exact isFeasiblePosition_gdPositionSweep P p alpha beta l0 lMin numTrials ih

/-- `T` outer iterations of Algorithm 1 monotonically increase or preserve `f1PositionObjective`. -/
theorem f1PositionObjective_le_gdPositionRun (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials T : ℕ) (xPa : Fin N → ℝ) :
    f1PositionObjective P p alpha beta xPa ≤
      f1PositionObjective P p alpha beta
        (gdPositionRun P p alpha beta l0 lMin numTrials T xPa) := by
  induction T with
  | zero => exact le_rfl
  | succ T ih =>
    rw [gdPositionRun_succ]
    exact ih.trans (f1PositionObjective_le_gdPositionSweep P p alpha beta l0 lMin numTrials _)

/-- `T` outer iterations of Algorithm 1 monotonically increase or preserve `f2Objective`. -/
theorem f2Objective_le_gdPositionRun (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (l0 lMin : ℝ) (numTrials T : ℕ) (xPa : Fin N → ℝ) :
    f2Objective P xPa p alpha beta ≤
      f2Objective P (gdPositionRun P p alpha beta l0 lMin numTrials T xPa) p alpha beta := by
  rw [f2Objective_eq_const_add_f1PositionObjective P xPa,
    f2Objective_eq_const_add_f1PositionObjective P (gdPositionRun _ _ _ _ _ _ _ _ _)]
  gcongr; exact f1PositionObjective_le_gdPositionRun P p alpha beta l0 lMin numTrials T xPa

/-! #### Projected KKT Stationarity and Strict Ascent at Non-Stationary Points -/

/-- First-order projected KKT stationarity for maximizing $f_1(\bm{\Psi}^p)$ over the feasible
box $x_n^p \in [-D_x, D_x]$ ($n \in \mathcal{N}$): the partial derivative vanishes at interior
coordinates, is nonpositive at $-D_x$, and is nonnegative at $+D_x$. -/
def IsProjectedStationary (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) : Prop :=
  IsFeasiblePosition P xPa ∧
    ∀ n : Fin N,
      (xPa n < P.Dx → f1PositionCoordDeriv P p alpha beta xPa n ≤ 0) ∧
      (-P.Dx < xPa n → 0 ≤ f1PositionCoordDeriv P p alpha beta xPa n)

/-- Definitional unfolding of `IsProjectedStationary`. -/
@[simp, grind =]
theorem isProjectedStationary_iff (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) (xPa : Fin N → ℝ) :
    IsProjectedStationary P p alpha beta xPa ↔
      IsFeasiblePosition P xPa ∧
        ∀ n : Fin N,
          (xPa n < P.Dx → f1PositionCoordDeriv P p alpha beta xPa n ≤ 0) ∧
          (-P.Dx < xPa n → 0 ≤ f1PositionCoordDeriv P p alpha beta xPa n) := by rfl

private theorem exists_strict_ascent_interval_coord (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) {xPa : Fin N → ℝ} {n : Fin N}
    (hd : 0 < P.d) (hxPa : IsFeasiblePosition P xPa)
    (hviol : (xPa n < P.Dx ∧ 0 < f1PositionCoordDeriv P p alpha beta xPa n) ∨
      (-P.Dx < xPa n ∧ f1PositionCoordDeriv P p alpha beta xPa n < 0)) :
    ∃ δ > 0, ∀ l ∈ Set.Ioo (0 : ℝ) δ,
      let x' := Function.update xPa n (xPa n + l * f1PositionCoordDeriv P p alpha beta xPa n)
      IsFeasiblePosition P x' ∧
        f1PositionObjective P p alpha beta xPa < f1PositionObjective P p alpha beta x' := by
  rw [isFeasiblePosition_iff] at hxPa
  set g : ℝ := f1PositionCoordDeriv P p alpha beta xPa n
  have hg_ne : g ≠ 0 := by rcases hviol with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h.ne'; exact h.ne]
  let f : ℝ → ℝ := fun x ↦ f1PositionObjective P p alpha beta (Function.update xPa n x)
  let φ : ℝ → ℝ := fun l ↦ f (xPa n + l * g)
  have hlin : HasDerivAt (fun l : ℝ ↦ xPa n + l * g) g (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const g).const_add (xPa n)
  have hφ : HasDerivAt φ (g * g) (0 : ℝ) := by
    have hf0 : HasDerivAt f g (xPa n + (0 : ℝ) * g) := by
      simpa only [zero_mul, add_zero] using
        hasDerivAt_f1PositionObjective_coord P p alpha beta xPa n hd
    simpa [φ, Function.comp_def] using HasDerivAt.comp (0 : ℝ) hf0 hlin
  have htend : Tendsto (fun l : ℝ ↦ l⁻¹ * (φ l - φ 0)) (𝓝[>] 0) (𝓝 (g * g)) := by
    simpa [slope_def_field, div_eq_inv_mul] using hφ.tendsto_slope_zero_right
  have hev := htend.eventually (Ioi_mem_nhds (mul_self_pos.mpr hg_ne))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hev
  have hfeas_int : ∃ δ₂ > 0, ∀ l ∈ Set.Ioo (0 : ℝ) δ₂,
      xPa n + l * g ∈ Set.Icc (-P.Dx) P.Dx := by
    rcases hviol with ⟨hlt, hpos⟩ | ⟨hlt, hneg⟩
    · refine ⟨(P.Dx - xPa n) / g, div_pos (sub_pos.mpr hlt) hpos, fun l ⟨hl0, hl_lt⟩ ↦ ?_⟩
      have hlg_lt := (lt_div_iff₀ hpos).mp hl_lt
      exact ⟨by linarith [(hxPa n).1, mul_pos hl0 hpos], by linarith⟩
    · refine ⟨(xPa n - (-P.Dx)) / (-g), div_pos (by linarith) (neg_pos.mpr hneg),
        fun l ⟨hl0, hl_lt⟩ ↦ ?_⟩
      have hlg_gt : -(xPa n - (-P.Dx)) < l * g := by
        have h := (lt_div_iff₀ (neg_pos.mpr hneg)).mp hl_lt; linarith
      exact ⟨by linarith, by linarith [(hxPa n).2, mul_neg_of_pos_of_neg hl0 hneg]⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hfeas_int
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun l ⟨hl0, hl_lt⟩ ↦ ?_⟩
  have hmem_Icc := hδ₂ l ⟨hl0, lt_of_lt_of_le hl_lt (min_le_right _ _)⟩
  have hfeas' : IsFeasiblePosition P (Function.update xPa n (xPa n + l * g)) := by
    rw [isFeasiblePosition_iff]; intro n'; by_cases hn' : n' = n
    · subst hn'; simpa using hmem_Icc
    · simp only [Function.update_of_ne hn']; exact hxPa n'
  have hslope : 0 < l⁻¹ * (φ l - φ 0) := hδ₁ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hl0]; exact lt_of_lt_of_le hl_lt (min_le_left _ _)) hl0
  have hsub : 0 < φ l - φ 0 := by
    have := mul_pos hl0 hslope; rwa [← mul_assoc, mul_inv_cancel₀ hl0.ne', one_mul] at this
  have hφ0 : φ 0 = f1PositionObjective P p alpha beta xPa := by simp [φ, f]
  exact ⟨hfeas', by linarith⟩

/-- At any feasible PA position failing `IsProjectedStationary`, there exists a coordinate $n$
and a positive step-size threshold $\delta > 0$ such that every step $l \in (0, \delta)$ along
the coordinate gradient stays feasible and strictly increases `f1PositionObjective`. -/
theorem exists_strict_ascent_step_of_not_stationary (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) {xPa : Fin N → ℝ}
    (hd : 0 < P.d) (hxPa : IsFeasiblePosition P xPa)
    (hnot : ¬ IsProjectedStationary P p alpha beta xPa) :
    ∃ (n : Fin N) (δ : ℝ), 0 < δ ∧ ∀ l ∈ Set.Ioo (0 : ℝ) δ,
      let x' := Function.update xPa n (xPa n + l * f1PositionCoordDeriv P p alpha beta xPa n)
      IsFeasiblePosition P x' ∧
        f1PositionObjective P p alpha beta xPa < f1PositionObjective P p alpha beta x' := by
  rw [isProjectedStationary_iff] at hnot; push Not at hnot
  obtain ⟨n, hviol⟩ := hnot hxPa
  have hviol' : (xPa n < P.Dx ∧ 0 < f1PositionCoordDeriv P p alpha beta xPa n) ∨
      (-P.Dx < xPa n ∧ f1PositionCoordDeriv P p alpha beta xPa n < 0) := by
    by_cases h1 : xPa n < P.Dx ∧ 0 < f1PositionCoordDeriv P p alpha beta xPa n
    · exact Or.inl h1
    · refine Or.inr (hviol fun hlt ↦ ?_); by_contra hgt; exact h1 ⟨hlt, lt_of_not_ge hgt⟩
  obtain ⟨δ, hδ, hstep⟩ := exists_strict_ascent_interval_coord P p alpha beta hd hxPa hviol'
  exact ⟨n, δ, hδ, hstep⟩

/-- At a feasible coordinate violating projected stationarity, Algorithm 1's backtracking update
`gdCoordStep` with `gdBacktrackTrials l0 lMin` trials achieves strict ascent in
`f1PositionObjective` for every sufficiently small positive threshold $l_{\min} \le l_0$. -/
theorem strict_ascent_gdCoordStep_of_not_stationary (P : UplinkPass N M) (p alpha : Fin M → ℝ)
    (beta : Fin M → Fin N → ℂ) {xPa : Fin N → ℝ} {n : Fin N} {l0 : ℝ}
    (hd : 0 < P.d) (hxPa : IsFeasiblePosition P xPa)
    (hviol : (xPa n < P.Dx ∧ 0 < f1PositionCoordDeriv P p alpha beta xPa n) ∨
      (-P.Dx < xPa n ∧ f1PositionCoordDeriv P p alpha beta xPa n < 0))
    (hl0 : 0 < l0) :
    ∃ lMin0 > 0, ∀ lMin, 0 < lMin → lMin ≤ min l0 lMin0 →
      f1PositionObjective P p alpha beta xPa <
        f1PositionObjective P p alpha beta
          (gdCoordStep P p alpha beta l0 lMin (gdBacktrackTrials l0 lMin) n xPa) := by
  obtain ⟨δ, hδ, hstep⟩ := exists_strict_ascent_interval_coord P p alpha beta hd hxPa hviol
  refine ⟨δ / 3, div_pos hδ (by norm_num), fun lMin hlMin hle_min ↦ ?_⟩
  have hle_l0 : lMin ≤ l0 := le_trans hle_min (min_le_left _ _)
  have hle_δ : lMin ≤ δ / 3 := le_trans hle_min (min_le_right _ _)
  let j : ℕ := Nat.floor (Real.log (l0 / lMin) / Real.log 3)
  have hj_lt : j < gdBacktrackTrials l0 lMin := by
    rw [gdBacktrackTrials_def]; exact Nat.lt_succ_self j
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hnonneg : 0 ≤ Real.log (l0 / lMin) / Real.log 3 :=
    div_nonneg (Real.log_nonneg ((one_le_div hlMin).mpr hle_l0)) hlog3.le
  have hpow_le : (3 : ℝ) ^ j ≤ l0 / lMin := by
    have hlog_le : Real.log ((3 : ℝ) ^ j) ≤ Real.log (l0 / lMin) := by
      rw [Real.log_pow]; exact (le_div_iff₀ hlog3).mp (Nat.floor_le hnonneg)
    exact (Real.log_le_log_iff (by positivity) (div_pos hl0 hlMin)).mp hlog_le
  have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ j := by positivity
  have hl_ge : lMin ≤ l0 / (3 : ℝ) ^ j := by
    rw [le_div_iff₀ hpow_pos]; have := (le_div_iff₀ hlMin).mp hpow_le; linarith
  have hl_lt_3 : l0 / (3 : ℝ) ^ j < 3 * lMin := by
    have hlt_succ := div_three_pow_gdBacktrackTrials_lt hlMin hle_l0
    rw [gdBacktrackTrials_def] at hlt_succ
    change l0 / (3 : ℝ) ^ (j + 1) < lMin at hlt_succ
    rw [pow_succ, ← div_div] at hlt_succ; linarith
  obtain ⟨hfeas', hlt'⟩ := hstep (l0 / (3 : ℝ) ^ j) ⟨lt_of_lt_of_le hlMin hl_ge, by linarith⟩
  have hbox : -P.Dx ≤ xPa n + (l0 / (3 : ℝ) ^ j) * f1PositionCoordDeriv P p alpha beta xPa n ∧
      xPa n + (l0 / (3 : ℝ) ^ j) * f1PositionCoordDeriv P p alpha beta xPa n ≤ P.Dx := by
    rw [isFeasiblePosition_iff] at hfeas'; simpa using hfeas' n
  have hgood : ∀ numTrials l, (∃ k < numTrials,
      let step := l / (3 : ℝ) ^ k
      let xNew := xPa n + step * f1PositionCoordDeriv P p alpha beta xPa n
      lMin ≤ step ∧ (-P.Dx ≤ xNew ∧ xNew ≤ P.Dx) ∧
        f1PositionObjective P p alpha beta xPa <
          f1PositionObjective P p alpha beta (Function.update xPa n xNew)) →
      f1PositionObjective P p alpha beta xPa <
        f1PositionObjective P p alpha beta (gdCoordStep P p alpha beta l lMin numTrials n xPa) := by
    intro numTrials
    induction numTrials with
    | zero => intro l ⟨k, hk, _⟩; exact (Nat.not_lt_zero k hk).elim
    | succ m ih =>
      intro l ⟨k, hk, hkl⟩; rw [gdCoordStep_succ]; dsimp only
      split_ifs with h
      · exact h.2.2
      · cases k with
        | zero => simp only [pow_zero, div_one] at hkl; exact (h hkl).elim
        | succ k' =>
          apply ih (l / 3); refine ⟨k', Nat.lt_of_succ_lt_succ hk, ?_⟩
          simpa only [div_div, ← pow_succ'] using hkl
  exact hgood (gdBacktrackTrials l0 lMin) l0 ⟨j, hj_lt, hl_ge, hbox, hlt'⟩

/-- Every global maximizer of `f1PositionObjective` over the feasible PA position box
`{x | IsFeasiblePosition P x}` satisfies `IsProjectedStationary`. -/
theorem isProjectedStationary_of_isMaxOn_f1PositionObjective (P : UplinkPass N M)
    (p alpha : Fin M → ℝ) (beta : Fin M → Fin N → ℂ) {xPa : Fin N → ℝ}
    (hd : 0 < P.d) (hxPa : IsFeasiblePosition P xPa)
    (hmax : IsMaxOn (f1PositionObjective P p alpha beta) {x | IsFeasiblePosition P x} xPa) :
    IsProjectedStationary P p alpha beta xPa := by
  by_contra hnot
  obtain ⟨n, δ, hδ, hstep⟩ :=
    exists_strict_ascent_step_of_not_stationary P p alpha beta hd hxPa hnot
  obtain ⟨hfeas', hlt⟩ := hstep (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩
  exact hlt.not_ge (hmax hfeas')

end Papers.arxiv_2504_16577
