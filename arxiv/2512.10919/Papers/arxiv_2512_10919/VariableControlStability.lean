module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina, "Global
   stabilization of the planar Ricker system with noisy PBC", arXiv:2512.10919,
   https://arxiv.org/abs/2512.10919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2512_10919.Defs
public import Papers.arxiv_2512_10919.Linearization

import Mathlib.Tactic.FinCases

/-!
# Variable-Control Local Stability and Operator-Norm Criteria

Local asymptotic stability of the positive coexistence equilibrium $K = (p, q)$ under
step-dependent variable PBC controls $(\alpha_n, \beta_n)$ via arbitrary operator norms on
$\mathbb{R}^2$, the $\ell^\infty$ (maximum) norm, the $\ell^1$ (traffic) norm, and the
$\ell^2$ (spectral) Gram-matrix criterion for Braverman and Rodkina, *Global stabilization of the
planar Ricker system with noisy PBC* (`arXiv:2512.10919v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_10919.RickerParams.IsVarLyapunovStable`,
  `RickerParams.IsVarLocallyAsymptoticallyStable`: non-autonomous stability definitions along
  `RickerParams.varTrajectory`.
* `RickerParams.conjCLM`, `RickerParams.linftyOpNorm_fin_two`, `RickerParams.l1OpNorm_fin_two`,
  `RickerParams.l2OpNorm_sq_fin_two`: continuous linear conjugation on an arbitrary normed plane
  `E` and exact $2 \times 2$ formulas for $\ell^\infty$, $\ell^1$, and $\ell^2$ operator norms.
* `RickerParams.exists_norm_varTrajectory_sub_le_of_conjCLM_le`,
  `RickerParams.lem_locstabst1_var_a`, `RickerParams.lem_locstabst1_var_b` (and `*_Icc`
  variants): variable-control local asymptotic stability under arbitrary norms and $\ell^\infty$.
* `RickerParams.pbcJacobian_l1OpNorm_le_iff`,
  `RickerParams.isVarLocallyAsymptoticallyStable_of_l1OpNorm_le`,
  `RickerParams.pbcGram`, `RickerParams.l2OpNorm_pbcJacobian_le_of_gram`,
  `RickerParams.isVarLocallyAsymptoticallyStable_of_gram`: $\ell^1$ traffic-norm and $\ell^2$
  spectral-norm criteria.

## Source correspondence

Corresponds to Section 3.2 and Appendix Section 8.6 of
`Pl_Rick_Dec_9_2025_0213_R1_clean.tex`:
* `\label{lem:locstabst1_var}`, `\label{subsec:var}`.
* `\label{rem:othernorms}`, `\label{eq:spectral_norm}`.
-/

public section

open Filter Matrix
open scoped Topology Matrix NNReal Matrix.Norms.Operator

namespace Papers.arxiv_2512_10919

namespace RickerParams

section VariableControlAndNorms

/-- Continuous linear endomorphism on a normed plane `E` induced by `M` via `e`. -/
noncomputable def conjCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) (M : Matrix (Fin 2) (Fin 2) ℝ) : E →L[ℝ] E :=
  let _ : FiniteDimensional ℝ E :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  let eL : (Fin 2 → ℝ) ≃L[ℝ] E := e.toContinuousLinearEquiv
  eL.toContinuousLinearMap.comp
    ((Matrix.mulVecLin M).toContinuousLinearMap.comp eL.symm.toContinuousLinearMap)

/-- Definitional equation for `RickerParams.conjCLM`. -/
theorem conjCLM_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    conjCLM e M =
      let _ : FiniteDimensional ℝ E :=
        FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
      let eL : (Fin 2 → ℝ) ≃L[ℝ] E := e.toContinuousLinearEquiv
      eL.toContinuousLinearMap.comp
        ((Matrix.mulVecLin M).toContinuousLinearMap.comp eL.symm.toContinuousLinearMap) := by rfl

/-- Evaluation of `conjCLM e M` on `e v`. -/
@[simp] theorem conjCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    conjCLM e M (e v) = e (M *ᵥ v) := by
  let _ : FiniteDimensional ℝ E :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  change e (M *ᵥ e.symm (e v)) = e (M *ᵥ v); rw [e.symm_apply_apply]

/-- Explicit row-sum formula for `Matrix.linftyOpNorm` on $2 \times 2$ real matrices. -/
theorem linftyOpNorm_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.linftyOpNorm = max (|M 0 0| + |M 0 1|) (|M 1 0| + |M 1 1|) := by
  rw [Matrix.linftyOpNorm_def]
  let r₀ : ℝ≥0 := ‖M 0 0‖₊ + ‖M 0 1‖₊; let r₁ : ℝ≥0 := ‖M 1 0‖₊ + ‖M 1 1‖₊
  have hsup : (Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖M i j‖₊) = r₀ ⊔ r₁ := by
    refine le_antisymm
      (Finset.sup_le fun i _ ↦ by fin_cases i <;> simp [Fin.sum_univ_two, r₀, r₁]) (sup_le ?_ ?_)
    · simpa only [Fin.sum_univ_two, r₀] using
        Finset.le_sup (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ‖M i j‖₊) (Finset.mem_univ (0 : Fin 2))
    · simpa only [Fin.sum_univ_two, r₁] using
        Finset.le_sup (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ‖M i j‖₊) (Finset.mem_univ (1 : Fin 2))
  rw [hsup, NNReal.coe_max, NNReal.coe_add, NNReal.coe_add]
  simp only [coe_nnNorm, Real.norm_eq_abs]

/-- On `Fin 2 → ℝ` with its supremum norm, `‖conjCLM (.refl ℝ _) M‖ = M.linftyOpNorm`. -/
theorem norm_conjCLM_refl (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖conjCLM (LinearEquiv.refl ℝ (Fin 2 → ℝ)) M‖ = M.linftyOpNorm := by
  let e₀ := LinearEquiv.refl ℝ (Fin 2 → ℝ)
  have happ : ∀ v : Fin 2 → ℝ, conjCLM e₀ M v = M *ᵥ v := fun v ↦ conjCLM_apply e₀ M v
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (Matrix.linftyOpNorm_nonneg M) fun v ↦ ?_
    rw [happ, linftyOpNorm_fin_two]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Matrix.linftyOpNorm_nonneg M |>.trans_eq
      (linftyOpNorm_fin_two M)) (norm_nonneg v))).mpr fun i ↦ ?_
    have hv0 : |v 0| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v 0
    have hv1 : |v 1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v 1
    have hrow_le : |M i 0| + |M i 1| ≤ max (|M 0 0| + |M 0 1|) (|M 1 0| + |M 1 1|) := by
      fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
    rw [Real.norm_eq_abs]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have htri := abs_add_le (M i 0 * v 0) (M i 1 * v 1); rw [abs_mul, abs_mul] at htri
    linarith [mul_le_mul_of_nonneg_right hrow_le (norm_nonneg v),
      mul_le_mul_of_nonneg_left hv0 (abs_nonneg (M i 0)),
      mul_le_mul_of_nonneg_left hv1 (abs_nonneg (M i 1))]
  · rw [linftyOpNorm_fin_two]
    let sgn : ℝ → ℝ := fun t ↦ if 0 ≤ t then 1 else -1
    have hsgn_abs : ∀ t, |sgn t| = 1 := fun t ↦ by dsimp [sgn]; split_ifs <;> norm_num
    have hsgn_mul : ∀ t, t * sgn t = |t| := fun t ↦ by
      dsimp [sgn]; split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · push Not at h; rw [mul_neg_one, abs_of_neg h]
    have hrow : ∀ i : Fin 2, |M i 0| + |M i 1| ≤ ‖conjCLM e₀ M‖ := fun i ↦ by
      let v : Fin 2 → ℝ := ![sgn (M i 0), sgn (M i 1)]
      have hv_le : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
        fin_cases j <;> simp [v, Real.norm_eq_abs, hsgn_abs]
      have hcoord : ‖(M *ᵥ v) i‖ ≤ ‖conjCLM e₀ M v‖ := by rw [happ]; exact norm_le_pi_norm _ i
      rw [Real.norm_eq_abs] at hcoord
      have hi : |M i 0| + |M i 1| ≤ ‖conjCLM e₀ M v‖ := by
        simpa only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, hsgn_mul,
          abs_of_nonneg (add_nonneg (abs_nonneg (M i 0)) (abs_nonneg (M i 1)))] using hcoord
      exact hi.trans (((conjCLM e₀ M).le_opNorm v).trans
        (mul_le_of_le_one_right (norm_nonneg _) hv_le))
    exact max_le (hrow 0) (hrow 1)

/-- Explicit column-sum formula for `Matrix.l1OpNorm` on $2 \times 2$ real matrices. -/
theorem l1OpNorm_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.l1OpNorm = max (|M 0 0| + |M 1 0|) (|M 0 1| + |M 1 1|) := by
  simpa only [Matrix.l1OpNorm_def, Matrix.transpose_apply] using linftyOpNorm_fin_two Mᵀ

/-- On `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`, `conjCLM` has operator norm equal to `M.l1OpNorm`. -/
theorem norm_conjCLM_piLp_one (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖conjCLM (WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)).symm M‖ = M.l1OpNorm := by
  let e₁ : (Fin 2 → ℝ) ≃ₗ[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
    (WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)).symm
  have hnorm : ∀ v : Fin 2 → ℝ, ‖e₁ v‖ = |v 0| + |v 1| := fun v ↦ by
    change ‖WithLp.toLp 1 v‖ = |v 0| + |v 1|
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (Matrix.l1OpNorm_nonneg M) fun x ↦ ?_
    have hx : x = e₁ x.ofLp := rfl
    rw [hx, conjCLM_apply, hnorm, hnorm, l1OpNorm_fin_two]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h0 := abs_add_le (M 0 0 * x.ofLp 0) (M 0 1 * x.ofLp 1)
    have h1 := abs_add_le (M 1 0 * x.ofLp 0) (M 1 1 * x.ofLp 1)
    rw [abs_mul, abs_mul] at h0 h1
    linarith [mul_le_mul_of_nonneg_right (le_max_left (|M 0 0| + |M 1 0|) (|M 0 1| + |M 1 1|))
        (abs_nonneg (x.ofLp 0)),
      mul_le_mul_of_nonneg_right (le_max_right (|M 0 0| + |M 1 0|) (|M 0 1| + |M 1 1|))
        (abs_nonneg (x.ofLp 1))]
  · rw [l1OpNorm_fin_two]; refine max_le ?_ ?_
    · have hb := (conjCLM e₁ M).le_opNorm (e₁ ![1, 0]); rw [conjCLM_apply, hnorm, hnorm] at hb
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hb
    · have hb := (conjCLM e₁ M).le_opNorm (e₁ ![0, 1]); rw [conjCLM_apply, hnorm, hnorm] at hb
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hb

/-- On `EuclideanSpace ℝ (Fin 2)`, `conjCLM` has operator norm equal to `M.l2OpNorm`. -/
theorem norm_conjCLM_euclidean (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖conjCLM (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm M‖ = M.l2OpNorm := by
  have heq : conjCLM (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm M = M.toEuclideanRectCLM := by
    ext x i; have hx : x = (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm x.ofLp := rfl
    rw [hx, conjCLM_apply]; rfl
  rw [heq, Matrix.l2OpNorm_def]

private lemma gram_disc_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (Mᵀ * M).trace ^ 2 - 4 * (Mᵀ * M).det =
      4 * ((((Mᵀ * M) 0 0 - (Mᵀ * M) 1 1) / 2) ^ 2 + (Mᵀ * M) 0 1 ^ 2) := by
  have hsymm : (Mᵀ * M) 1 0 = (Mᵀ * M) 0 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  rw [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]
  simp only [Matrix.diag_apply, hsymm]; ring

/-- Spectral-norm square formula for a $2 \times 2$ real matrix `M` via `Mᵀ * M`. -/
theorem l2OpNorm_sq_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.l2OpNorm ^ 2 =
      ((Mᵀ * M).trace + √((Mᵀ * M).trace ^ 2 - 4 * (Mᵀ * M).det)) / 2 := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := Mᵀ * M
  have hA00 : 0 ≤ A 0 0 := by
    simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hA11 : 0 ≤ A 1 1 := by
    simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  set δ : ℝ := (A 0 0 - A 1 1) / 2; set c : ℝ := A 0 1
  set R : ℝ := √(δ ^ 2 + c ^ 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = δ ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hrt_eq : √(A.trace ^ 2 - 4 * A.det) = 2 * R := by
    rw [gram_disc_eq M, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  set μ : ℝ := (A.trace + 2 * R) / 2
  have htr : A.trace = A 0 0 + A 1 1 := by rw [Matrix.trace, Fin.sum_univ_two]; rfl
  have hμ_nn : 0 ≤ μ := by dsimp [μ]; rw [htr]; positivity
  have hnorm_x : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 :=
    fun x ↦ by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
  have hquad_eq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖M.toEuclideanRectCLM x‖ ^ 2 =
      A 0 0 * (x.ofLp 0) ^ 2 + 2 * c * (x.ofLp 0) * (x.ofLp 1) + A 1 1 * (x.ofLp 1) ^ 2 := by
    intro x; rw [hnorm_x]
    change (M *ᵥ x.ofLp) 0 ^ 2 + (M *ᵥ x.ofLp) 1 ^ 2 = _
    simp only [A, c, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.transpose_apply]; ring
  have hRδ_nn : 0 ≤ R + δ := by
    have habs : |δ| ≤ R := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
    linarith [(abs_le.mp habs).1]
  rw [hrt_eq]; change M.l2OpNorm ^ 2 = μ
  refine le_antisymm ?_ ?_
  · have hop : M.l2OpNorm ≤ √μ := by
      rw [Matrix.l2OpNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg μ) fun x ↦ ?_
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg μ) (norm_nonneg x))
      rw [mul_pow, Real.sq_sqrt hμ_nn, hquad_eq x, hnorm_x x]
      set u : ℝ := x.ofLp 0; set v : ℝ := x.ofLp 1
      have hdiff : μ * (u ^ 2 + v ^ 2) - (A 0 0 * u ^ 2 + 2 * c * u * v + A 1 1 * v ^ 2) =
          (R - δ) * u ^ 2 - 2 * c * u * v + (R + δ) * v ^ 2 := by
        dsimp [μ, δ]; rw [htr]; ring
      rcases eq_or_lt_of_le hRδ_nn with hzero | hpos
      · have hc0 : c = 0 := by nlinarith [hR_sq, sq_nonneg c]
        rw [hc0, ← hzero] at hdiff; rw [hc0]; nlinarith [sq_nonneg u]
      · have hid : (R + δ) * ((R - δ) * u ^ 2 - 2 * c * u * v + (R + δ) * v ^ 2) =
            (c * u - (R + δ) * v) ^ 2 + (R ^ 2 - δ ^ 2 - c ^ 2) * u ^ 2 := by ring
        have hprod : 0 ≤ (R + δ) * ((R - δ) * u ^ 2 - 2 * c * u * v + (R + δ) * v ^ 2) := by
          rw [hid, show R ^ 2 - δ ^ 2 - c ^ 2 = 0 by linarith [hR_sq], zero_mul, add_zero]
          exact sq_nonneg _
        linarith [nonneg_of_mul_nonneg_right hprod hpos]
    exact (pow_le_pow_left₀ (Matrix.l2OpNorm_nonneg M) hop 2).trans_eq (Real.sq_sqrt hμ_nn)
  · rcases eq_or_lt_of_le hRδ_nn with hzero | hpos
    · let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
      have hx_sq : ‖x‖ ^ 2 = 1 := by rw [hnorm_x]; simp [x]
      have hMx_sq : ‖M.toEuclideanRectCLM x‖ ^ 2 = μ := by
        rw [hquad_eq]; simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
        dsimp [μ, δ] at hzero ⊢; rw [htr]; linarith
      have hsq_le := pow_le_pow_left₀ (norm_nonneg _) (M.toEuclideanRectCLM.le_opNorm x) 2
      rwa [← Matrix.l2OpNorm_def, mul_pow, hx_sq, mul_one, hMx_sq] at hsq_le
    · let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![R + δ, c]
      have hx_pos : 0 < ‖x‖ ^ 2 := by
        rw [hnorm_x]; simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]; positivity
      have hMx_sq : ‖M.toEuclideanRectCLM x‖ ^ 2 = μ * ‖x‖ ^ 2 := by
        rw [hquad_eq, hnorm_x]; simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
        dsimp [μ, δ]; rw [htr]; linear_combination -(R + δ) * hR_sq
      have hsq_le := pow_le_pow_left₀ (norm_nonneg _) (M.toEuclideanRectCLM.le_opNorm x) 2
      rw [← Matrix.l2OpNorm_def, mul_pow, hMx_sq] at hsq_le
      exact le_of_mul_le_mul_right hsq_le hx_pos

variable (P : RickerParams)

/-- Non-autonomous Lyapunov stability of `P.equilibrium` along `P.varTrajectory α β`. -/
def IsVarLyapunovStable (α β : ℕ → ℝ) : Prop :=
  ∀ U ∈ 𝓝 P.equilibrium, ∃ V ∈ 𝓝 P.equilibrium,
    ∀ u₀ ∈ V, ∀ n : ℕ, P.varTrajectory α β u₀ n ∈ U

/-- Definitional equation for `RickerParams.IsVarLyapunovStable`. -/
theorem isVarLyapunovStable_def (α β : ℕ → ℝ) :
    P.IsVarLyapunovStable α β = (∀ U ∈ 𝓝 P.equilibrium, ∃ V ∈ 𝓝 P.equilibrium,
      ∀ u₀ ∈ V, ∀ n : ℕ, P.varTrajectory α β u₀ n ∈ U) := by rfl

/-- Characterization of `RickerParams.IsVarLyapunovStable`. -/
theorem isVarLyapunovStable_iff (α β : ℕ → ℝ) :
    P.IsVarLyapunovStable α β ↔ ∀ U ∈ 𝓝 P.equilibrium, ∃ V ∈ 𝓝 P.equilibrium,
      ∀ u₀ ∈ V, ∀ n : ℕ, P.varTrajectory α β u₀ n ∈ U := by rfl

/-- Non-autonomous local asymptotic stability of `P.equilibrium` along `P.varTrajectory α β`. -/
def IsVarLocallyAsymptoticallyStable (α β : ℕ → ℝ) : Prop :=
  P.IsVarLyapunovStable α β ∧
    ∃ W ∈ 𝓝 P.equilibrium, ∀ u₀ ∈ W,
      Tendsto (fun n : ℕ ↦ P.varTrajectory α β u₀ n) atTop (𝓝 P.equilibrium)

/-- Definitional equation for `RickerParams.IsVarLocallyAsymptoticallyStable`. -/
theorem isVarLocallyAsymptoticallyStable_def (α β : ℕ → ℝ) :
    P.IsVarLocallyAsymptoticallyStable α β = (P.IsVarLyapunovStable α β ∧
      ∃ W ∈ 𝓝 P.equilibrium, ∀ u₀ ∈ W,
        Tendsto (fun n : ℕ ↦ P.varTrajectory α β u₀ n) atTop (𝓝 P.equilibrium)) := by rfl

/-- Characterization of `RickerParams.IsVarLocallyAsymptoticallyStable`. -/
theorem isVarLocallyAsymptoticallyStable_iff (α β : ℕ → ℝ) :
    P.IsVarLocallyAsymptoticallyStable α β ↔ P.IsVarLyapunovStable α β ∧
      ∃ W ∈ 𝓝 P.equilibrium, ∀ u₀ ∈ W,
        Tendsto (fun n : ℕ ↦ P.varTrajectory α β u₀ n) atTop (𝓝 P.equilibrium) := by rfl

/-- Constant-control specialization of `IsVarLocallyAsymptoticallyStable`. -/
@[simp] theorem isVarLocallyAsymptoticallyStable_const_iff (α β : ℝ) :
    P.IsVarLocallyAsymptoticallyStable (fun _ ↦ α) (fun _ ↦ β) ↔
      Dynamics.IsDiscreteLocallyAsymptoticallyStable (P.pbcMap α β) P.equilibrium := by
  simp [isVarLocallyAsymptoticallyStable_iff, isVarLyapunovStable_iff, P.varTrajectory_const]

/-- Quantitative exponential contraction of `P.varTrajectory α β` near $K$ whenever all step
Jacobians have operator norm at most $\lambda < 1$ with respect to any norm on $\mathbb{R}^2$. -/
theorem exists_norm_varTrajectory_sub_le_of_conjCLM_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E)
    {α β : ℕ → ℝ} {B lam : ℝ} (hB : 0 ≤ B) (hlam_nn : 0 ≤ lam) (hlam_lt : lam < 1)
    (hα : ∀ n, |1 - α (n + 1)| ≤ B) (hβ : ∀ n, |1 - β (n + 1)| ≤ B)
    (hJ : ∀ n, ‖conjCLM e (P.pbcJacobian (α (n + 1)) (β (n + 1)))‖ ≤ lam) :
    ∃ δ > 0, ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ u₀ : Fin 2 → ℝ, ‖u₀ - P.equilibrium‖ < δ → ∀ n : ℕ,
        ‖P.varTrajectory α β u₀ n - P.equilibrium‖ ≤ C * γ ^ n * ‖u₀ - P.equilibrium‖ := by
  let _ : FiniteDimensional ℝ E :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  let eL : (Fin 2 → ℝ) ≃L[ℝ] E := e.toContinuousLinearEquiv
  let c₁ : ℝ := ‖eL.toContinuousLinearMap‖ + 1
  let c₂ : ℝ := ‖eL.symm.toContinuousLinearMap‖ + 1
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₂_pos : 0 < c₂ := by positivity
  have he_le : ∀ z : Fin 2 → ℝ, ‖e z‖ ≤ c₁ * ‖z‖ := fun z ↦
    (eL.toContinuousLinearMap.le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (by dsimp [c₁]; linarith) (norm_nonneg z))
  have hz_le : ∀ z : Fin 2 → ℝ, ‖z‖ ≤ c₂ * ‖e z‖ := fun z ↦ by
    have h := eL.symm.toContinuousLinearMap.le_opNorm (e z)
    change ‖e.symm (e z)‖ ≤ ‖eL.symm.toContinuousLinearMap‖ * ‖e z‖ at h
    rw [e.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [c₂]; linarith) (norm_nonneg _))
  obtain ⟨M, hM_pos, hrem⟩ := P.uniform_taylor_remainder_pbcMap B hB
  let γ : ℝ := (1 + lam) / 2
  have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [γ]; linarith, by dsimp [γ]; linarith⟩
  let η : ℝ := min (1 / c₂) ((γ - lam) / (c₁ * M * c₂ ^ 2))
  have hη_pos : 0 < η :=
    lt_min (div_pos zero_lt_one hc₂_pos) (div_pos (by dsimp [γ]; linarith) (by positivity))
  refine ⟨η / c₁, div_pos hη_pos hc₁_pos, c₂ * c₁, mul_pos hc₂_pos hc₁_pos, γ, hγ_mem, ?_⟩
  intro u₀ hu₀
  have he₀_lt : ‖e (u₀ - P.equilibrium)‖ < η :=
    (he_le _).trans_lt ((mul_lt_mul_of_pos_left hu₀ hc₁_pos).trans_eq
      (mul_div_cancel₀ η hc₁_pos.ne'))
  have hiter : ∀ n : ℕ, ‖e (P.varTrajectory α β u₀ n - P.equilibrium)‖ ≤
      γ ^ n * ‖e (u₀ - P.equilibrium)‖ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      let zn : Fin 2 → ℝ := P.varTrajectory α β u₀ n - P.equilibrium
      have hezn_le : ‖e zn‖ ≤ η := ih.trans
        ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hγ_mem.1.le hγ_mem.2.le)).trans
          he₀_lt.le)
      have hzn_le1 : ‖zn‖ ≤ 1 := (hz_le zn).trans
        ((mul_le_mul_of_nonneg_left (hezn_le.trans (min_le_left _ _)) hc₂_pos.le).trans_eq
          (mul_one_div_cancel hc₂_pos.ne'))
      let rn : Fin 2 → ℝ :=
        P.pbcMap (α (n + 1)) (β (n + 1)) (P.varTrajectory α β u₀ n) - P.equilibrium -
          P.pbcJacobian (α (n + 1)) (β (n + 1)) *ᵥ zn
      have hstep_eq : e (P.varTrajectory α β u₀ (n + 1) - P.equilibrium) =
          conjCLM e (P.pbcJacobian (α (n + 1)) (β (n + 1))) (e zn) + e rn := by
        rw [varTrajectory_succ, conjCLM_apply, ← map_add]; congr 1; dsimp [rn, zn]; abel
      have hern : ‖e rn‖ ≤ c₁ * M * c₂ ^ 2 * ‖e zn‖ ^ 2 :=
        (he_le rn).trans <| (mul_le_mul_of_nonneg_left (hrem (hα n) (hβ n) hzn_le1)
          hc₁_pos.le).trans <| (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hz_le zn) 2) hM_pos.le) hc₁_pos.le).trans_eq
            (by ring)
      have hlin_b : ‖conjCLM e (P.pbcJacobian (α (n + 1)) (β (n + 1))) (e zn)‖ ≤ lam * ‖e zn‖ :=
        ((conjCLM e _).le_opNorm (e zn)).trans
          (mul_le_mul_of_nonneg_right (hJ n) (norm_nonneg _))
      have hquad_b : c₁ * M * c₂ ^ 2 * ‖e zn‖ ≤ γ - lam :=
        (mul_le_mul_of_nonneg_left (hezn_le.trans (min_le_right _ _)) (by positivity)).trans_eq
          (mul_div_cancel₀ _ (by positivity))
      rw [hstep_eq]
      calc ‖conjCLM e (P.pbcJacobian (α (n + 1)) (β (n + 1))) (e zn) + e rn‖
          ≤ (lam + c₁ * M * c₂ ^ 2 * ‖e zn‖) * ‖e zn‖ := by
            linarith [(norm_add_le (conjCLM e (P.pbcJacobian (α (n + 1)) (β (n + 1))) (e zn))
              (e rn)).trans (add_le_add hlin_b hern)]
        _ ≤ γ * (γ ^ n * ‖e (u₀ - P.equilibrium)‖) :=
            (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
              (mul_le_mul_of_nonneg_left ih hγ_mem.1.le)
        _ = γ ^ (n + 1) * ‖e (u₀ - P.equilibrium)‖ := by rw [pow_succ']; ring
  intro n
  exact (hz_le _).trans <| (mul_le_mul_of_nonneg_left (hiter n) hc₂_pos.le).trans <|
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he_le _)
      (pow_nonneg hγ_mem.1.le n)) hc₂_pos.le).trans_eq (by ring)

private lemma isVarLocallyAsymptoticallyStable_of_exists_exp_bound {α β : ℕ → ℝ}
    (hexp : ∃ δ > 0, ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ u₀ : Fin 2 → ℝ, ‖u₀ - P.equilibrium‖ < δ → ∀ n : ℕ,
        ‖P.varTrajectory α β u₀ n - P.equilibrium‖ ≤ C * γ ^ n * ‖u₀ - P.equilibrium‖) :
    P.IsVarLocallyAsymptoticallyStable α β := by
  obtain ⟨δ, hδ_pos, C, hC_pos, γ, hγ_mem, hbound⟩ := hexp
  refine ⟨fun U hU ↦ ?_, Metric.ball P.equilibrium δ,
    Metric.ball_mem_nhds _ hδ_pos, fun u₀ hu₀ ↦ ?_⟩
  · obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨Metric.ball P.equilibrium (min δ (ε / C)),
      Metric.ball_mem_nhds _ (lt_min hδ_pos (div_pos hε_pos hC_pos)), fun u₀ hu₀ n ↦ hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hu₀ ⊢
    exact (hbound u₀ (hu₀.trans_le (min_le_left _ _)) n).trans_lt <|
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC_pos.le
        (pow_le_one₀ hγ_mem.1.le hγ_mem.2.le)) (norm_nonneg _)).trans_lt <|
        (mul_lt_mul_of_pos_left (hu₀.trans_le (min_le_right _ _)) hC_pos).trans_eq
          (mul_div_cancel₀ ε hC_pos.ne')
  · rw [Metric.mem_ball, dist_eq_norm] at hu₀; rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hbound u₀ hu₀ n) ?_
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ_mem.1.le hγ_mem.2).const_mul
      C).mul_const ‖u₀ - P.equilibrium‖

/-- Arbitrary-norm variable-control linearization criterion for local asymptotic stability along
`P.varTrajectory α β` on closed control intervals $[\alpha_*, \alpha^*] \times
[\beta_*, \beta^*]$. -/
theorem lem_locstabst1_var_a_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) {α β : ℕ → ℝ} {α_lo α_hi β_lo β_hi lam : ℝ}
    (hα_bounds : 0 ≤ α_lo ∧ α_lo ≤ α_hi ∧ α_hi < 1)
    (hβ_bounds : 0 ≤ β_lo ∧ β_lo ≤ β_hi ∧ β_hi < 1)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hα : ∀ n, α (n + 1) ∈ Set.Icc α_lo α_hi)
    (hβ : ∀ n, β (n + 1) ∈ Set.Icc β_lo β_hi)
    (hJ : ∀ n, ‖conjCLM e (P.pbcJacobian (α (n + 1)) (β (n + 1)))‖ ≤ lam) :
    P.IsVarLocallyAsymptoticallyStable α β := by
  refine P.isVarLocallyAsymptoticallyStable_of_exists_exp_bound
    (P.exists_norm_varTrajectory_sub_le_of_conjCLM_le e (B := 1) zero_le_one hlam.1.le hlam.2
      (fun n ↦ ?_) (fun n ↦ ?_) hJ)
  · rw [abs_le]
    exact ⟨by linarith [(hα n).2, hα_bounds.2.2], by linarith [(hα n).1, hα_bounds.1]⟩
  · rw [abs_le]
    exact ⟨by linarith [(hβ n).2, hβ_bounds.2.2], by linarith [(hβ n).1, hβ_bounds.1]⟩

/-- Arbitrary-norm variable-control linearization criterion for local asymptotic stability along
`P.varTrajectory α β` on open control intervals $(\alpha_*, \alpha^*) \times
(\beta_*, \beta^*)$. -/
theorem lem_locstabst1_var_a {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin 2 → ℝ) ≃ₗ[ℝ] E) {α β : ℕ → ℝ} {α_lo α_hi β_lo β_hi lam : ℝ}
    (hα_bounds : 0 ≤ α_lo ∧ α_lo < α_hi ∧ α_hi < 1)
    (hβ_bounds : 0 ≤ β_lo ∧ β_lo < β_hi ∧ β_hi < 1)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hα : ∀ n, α (n + 1) ∈ Set.Ioo α_lo α_hi)
    (hβ : ∀ n, β (n + 1) ∈ Set.Ioo β_lo β_hi)
    (hJ : ∀ n, ‖conjCLM e (P.pbcJacobian (α (n + 1)) (β (n + 1)))‖ ≤ lam) :
    P.IsVarLocallyAsymptoticallyStable α β :=
  P.lem_locstabst1_var_a_Icc e ⟨hα_bounds.1, hα_bounds.2.1.le, hα_bounds.2.2⟩
    ⟨hβ_bounds.1, hβ_bounds.2.1.le, hβ_bounds.2.2⟩ hlam
    (fun n ↦ Set.Ioo_subset_Icc_self (hα n)) (fun n ↦ Set.Ioo_subset_Icc_self (hβ n)) hJ

/-- Explicit $\ell^\infty$ operator norm of `P.pbcJacobian α β` for $\alpha < 1$, $\beta < 1$. -/
theorem pbcJacobian_linftyOpNorm {α β : ℝ} (hα : α < 1) (hβ : β < 1) :
    (P.pbcJacobian α β).linftyOpNorm =
      max (|1 - P.pAlpha α| + P.a * P.pAlpha α) (|1 - P.qBeta β| + P.b * P.qBeta β) := by
  have hpα : 0 < P.pAlpha α := by rw [pAlpha_def]; exact mul_pos (sub_pos.mpr hα) P.p_pos
  have hqβ : 0 < P.qBeta β := by rw [qBeta_def]; exact mul_pos (sub_pos.mpr hβ) P.q_pos
  rw [linftyOpNorm_fin_two]
  simp only [pbcJacobian_zero_zero, pbcJacobian_zero_one, pbcJacobian_one_zero,
    pbcJacobian_one_one, neg_mul, abs_neg, abs_of_pos (mul_pos P.a_pos hpα),
    abs_of_pos (mul_pos P.b_pos hqβ), add_comm (P.b * P.qBeta β)]

private lemma abs_one_sub_add_mul_eq_max {c x : ℝ} :
    |1 - x| + c * x = max (1 - (1 - c) * x) ((1 + c) * x - 1) := by
  rcases le_total x 1 with hx | hx
  · rw [abs_of_nonneg (sub_nonneg.mpr hx), max_eq_left (by linarith)]; ring
  · rw [abs_of_nonpos (sub_nonpos.mpr hx), max_eq_right (by linarith)]; ring

private lemma row_max_lt_one {p c lo hi : ℝ} (hp : 0 < p) (hc0 : 0 < c) (hc1 : c < 1)
    (hlo : max (1 - 2 / (p * (1 + c))) 0 < lo) (hhi : hi < 1) :
    max (1 - (1 - c) * ((1 - hi) * p)) ((1 + c) * ((1 - lo) * p) - 1) < 1 := by
  refine max_lt (by linarith [mul_pos (sub_pos.mpr hc1) (mul_pos (sub_pos.mpr hhi) hp)]) ?_
  have h2 : (1 - lo) * (p * (1 + c)) < 2 :=
    (lt_div_iff₀ (mul_pos hp (by linarith))).mp (by linarith [(le_max_left _ _).trans_lt hlo])
  linarith

/-- Uniform sub-unit $\ell^\infty$ norm bound on `P.pbcJacobian α β` on closed control intervals. -/
theorem exists_linftyOpNorm_pbcJacobian_le_lt_one {α_lo α_hi β_lo β_hi : ℝ}
    (hα_lo : max (1 - 2 / (P.p * (1 + P.a))) 0 < α_lo) (hα_hi : α_hi < 1)
    (hβ_lo : max (1 - 2 / (P.q * (1 + P.b))) 0 < β_lo) (hβ_hi : β_hi < 1) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ α ∈ Set.Icc α_lo α_hi, ∀ β ∈ Set.Icc β_lo β_hi,
      (P.pbcJacobian α β).linftyOpNorm ≤ lam := by
  let bα : ℝ := max (1 - (1 - P.a) * P.pAlpha α_hi) ((1 + P.a) * P.pAlpha α_lo - 1)
  let bβ : ℝ := max (1 - (1 - P.b) * P.qBeta β_hi) ((1 + P.b) * P.qBeta β_lo - 1)
  have hbα : bα < 1 := by
    dsimp [bα]; rw [pAlpha_def, pAlpha_def]
    exact row_max_lt_one P.p_pos P.a_pos P.a_lt_one hα_lo hα_hi
  have hbβ : bβ < 1 := by
    dsimp [bβ]; rw [qBeta_def, qBeta_def]
    exact row_max_lt_one P.q_pos P.b_pos P.b_lt_one hβ_lo hβ_hi
  refine ⟨max (max bα bβ) (1 / 2), ⟨lt_max_of_lt_right (by norm_num),
    max_lt (max_lt hbα hbβ) (by norm_num)⟩, fun α hα β hβ ↦ ?_⟩
  rw [P.pbcJacobian_linftyOpNorm (hα.2.trans_lt hα_hi) (hβ.2.trans_lt hβ_hi),
    abs_one_sub_add_mul_eq_max, abs_one_sub_add_mul_eq_max]
  have hp_hi : P.pAlpha α_hi ≤ P.pAlpha α := by
    rw [pAlpha_def, pAlpha_def]; exact mul_le_mul_of_nonneg_right (by linarith [hα.2]) P.p_pos.le
  have hp_lo : P.pAlpha α ≤ P.pAlpha α_lo := by
    rw [pAlpha_def, pAlpha_def]; exact mul_le_mul_of_nonneg_right (by linarith [hα.1]) P.p_pos.le
  have hq_hi : P.qBeta β_hi ≤ P.qBeta β := by
    rw [qBeta_def, qBeta_def]; exact mul_le_mul_of_nonneg_right (by linarith [hβ.2]) P.q_pos.le
  have hq_lo : P.qBeta β ≤ P.qBeta β_lo := by
    rw [qBeta_def, qBeta_def]; exact mul_le_mul_of_nonneg_right (by linarith [hβ.1]) P.q_pos.le
  exact (max_le_max (max_le_max (by nlinarith [P.a_lt_one]) (by nlinarith [P.a_pos]))
    (max_le_max (by nlinarith [P.b_lt_one]) (by nlinarith [P.b_pos]))).trans (le_max_left _ _)

/-- Explicit $\ell^\infty$-norm variable-control local stability criterion on closed intervals
$[\alpha_*, \alpha^*] \times [\beta_*, \beta^*]$. -/
theorem lem_locstabst1_var_b_Icc {α β : ℕ → ℝ} {α_lo α_hi β_lo β_hi : ℝ}
    (hα_lo : α_lo ∈ Set.Ioo (max (1 - 2 / (P.p * (1 + P.a))) 0) 1)
    (hβ_lo : β_lo ∈ Set.Ioo (max (1 - 2 / (P.q * (1 + P.b))) 0) 1)
    (hα_bounds : α_lo ≤ α_hi ∧ α_hi < 1)
    (hβ_bounds : β_lo ≤ β_hi ∧ β_hi < 1)
    (hα : ∀ n, α (n + 1) ∈ Set.Icc α_lo α_hi)
    (hβ : ∀ n, β (n + 1) ∈ Set.Icc β_lo β_hi) :
    P.IsVarLocallyAsymptoticallyStable α β := by
  obtain ⟨lam, hlam, hnorm⟩ := P.exists_linftyOpNorm_pbcJacobian_le_lt_one
    hα_lo.1 hα_bounds.2 hβ_lo.1 hβ_bounds.2
  refine P.lem_locstabst1_var_a_Icc (LinearEquiv.refl ℝ (Fin 2 → ℝ))
    ⟨(le_max_right _ _).trans hα_lo.1.le, hα_bounds⟩
    ⟨(le_max_right _ _).trans hβ_lo.1.le, hβ_bounds⟩ hlam hα hβ fun n ↦ ?_
  rw [norm_conjCLM_refl]
  exact hnorm _ (hα n) _ (hβ n)

/-- Explicit $\ell^\infty$-norm variable-control local stability criterion. -/
theorem lem_locstabst1_var_b {α β : ℕ → ℝ} {α_lo α_hi β_lo β_hi : ℝ}
    (hα_lo : α_lo ∈ Set.Ioo (max (1 - 2 / (P.p * (1 + P.a))) 0) 1)
    (hβ_lo : β_lo ∈ Set.Ioo (max (1 - 2 / (P.q * (1 + P.b))) 0) 1)
    (hα_bounds : α_lo < α_hi ∧ α_hi < 1)
    (hβ_bounds : β_lo < β_hi ∧ β_hi < 1)
    (hα : ∀ n, α (n + 1) ∈ Set.Ioo α_lo α_hi)
    (hβ : ∀ n, β (n + 1) ∈ Set.Ioo β_lo β_hi) :
    P.IsVarLocallyAsymptoticallyStable α β :=
  P.lem_locstabst1_var_b_Icc hα_lo hβ_lo ⟨hα_bounds.1.le, hα_bounds.2⟩
    ⟨hβ_bounds.1.le, hβ_bounds.2⟩ (fun n ↦ Set.Ioo_subset_Icc_self (hα n))
    (fun n ↦ Set.Ioo_subset_Icc_self (hβ n))

/-- Traffic-norm ($\ell^1$ operator norm) characterization of $\|J_{\alpha,\beta}\|_1 \le \lambda$
for $\alpha < 1$, $\beta < 1$. -/
theorem pbcJacobian_l1OpNorm_le_iff {α β lam : ℝ} (hα : α < 1) (hβ : β < 1) :
    (P.pbcJacobian α β).l1OpNorm ≤ lam ↔
      |1 - (1 - α) * P.p| + (1 - β) * P.b * P.q ≤ lam ∧
        |1 - (1 - β) * P.q| + (1 - α) * P.a * P.p ≤ lam := by
  rw [l1OpNorm_fin_two, max_le_iff]
  simp only [pbcJacobian_zero_zero, pbcJacobian_one_zero, pbcJacobian_zero_one,
    pbcJacobian_one_one, pAlpha_def, qBeta_def, neg_mul, abs_neg,
    (abs_of_pos (mul_pos P.b_pos (mul_pos (sub_pos.mpr hβ) P.q_pos))).trans (by ring :
      P.b * ((1 - β) * P.q) = (1 - β) * P.b * P.q),
    (abs_of_pos (mul_pos P.a_pos (mul_pos (sub_pos.mpr hα) P.p_pos))).trans (by ring :
      P.a * ((1 - α) * P.p) = (1 - α) * P.a * P.p)]
  exact ⟨fun ⟨ha, hb⟩ ↦ ⟨ha, by linarith⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, by linarith⟩⟩

/-- Variable-control local asymptotic stability from the traffic-norm ($\ell^1$) bound on closed
control intervals. -/
theorem isVarLocallyAsymptoticallyStable_of_l1OpNorm_le_Icc {α β : ℕ → ℝ}
    {α_lo α_hi β_lo β_hi lam : ℝ}
    (hα_bounds : 0 ≤ α_lo ∧ α_lo ≤ α_hi ∧ α_hi < 1)
    (hβ_bounds : 0 ≤ β_lo ∧ β_lo ≤ β_hi ∧ β_hi < 1)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hα : ∀ n, α (n + 1) ∈ Set.Icc α_lo α_hi)
    (hβ : ∀ n, β (n + 1) ∈ Set.Icc β_lo β_hi)
    (hl1 : ∀ n, (P.pbcJacobian (α (n + 1)) (β (n + 1))).l1OpNorm ≤ lam) :
    P.IsVarLocallyAsymptoticallyStable α β :=
  P.lem_locstabst1_var_a_Icc (WithLp.linearEquiv 1 ℝ (Fin 2 → ℝ)).symm
    hα_bounds hβ_bounds hlam hα hβ fun n ↦ (norm_conjCLM_piLp_one _).trans_le (hl1 n)

/-- Variable-control local asymptotic stability from the traffic-norm ($\ell^1$) bound. -/
theorem isVarLocallyAsymptoticallyStable_of_l1OpNorm_le {α β : ℕ → ℝ}
    {α_lo α_hi β_lo β_hi lam : ℝ}
    (hα_bounds : 0 ≤ α_lo ∧ α_lo < α_hi ∧ α_hi < 1)
    (hβ_bounds : 0 ≤ β_lo ∧ β_lo < β_hi ∧ β_hi < 1)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hα : ∀ n, α (n + 1) ∈ Set.Ioo α_lo α_hi)
    (hβ : ∀ n, β (n + 1) ∈ Set.Ioo β_lo β_hi)
    (hl1 : ∀ n, (P.pbcJacobian (α (n + 1)) (β (n + 1))).l1OpNorm ≤ lam) :
    P.IsVarLocallyAsymptoticallyStable α β :=
  P.isVarLocallyAsymptoticallyStable_of_l1OpNorm_le_Icc
    ⟨hα_bounds.1, hα_bounds.2.1.le, hα_bounds.2.2⟩
    ⟨hβ_bounds.1, hβ_bounds.2.1.le, hβ_bounds.2.2⟩ hlam
    (fun n ↦ Set.Ioo_subset_Icc_self (hα n)) (fun n ↦ Set.Ioo_subset_Icc_self (hβ n)) hl1

/-- Gram matrix $A_{\alpha, \beta} = J_{\alpha, \beta}^\top J_{\alpha, \beta}$ governing the
spectral ($\ell^2$) norm of `P.pbcJacobian α β`. -/
noncomputable def pbcGram (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (P.pbcJacobian α β)ᵀ * P.pbcJacobian α β

/-- Definitional equation for `RickerParams.pbcGram`. -/
theorem pbcGram_def (α β : ℝ) :
    P.pbcGram α β = (P.pbcJacobian α β)ᵀ * P.pbcJacobian α β := by rfl

/-- Entry $(0, 0)$ of `RickerParams.pbcGram`. -/
@[simp] theorem pbcGram_zero_zero (α β : ℝ) :
    P.pbcGram α β 0 0 = (1 - P.pAlpha α) ^ 2 + P.b ^ 2 * P.qBeta β ^ 2 := by
  simp [pbcGram_def, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Entry $(0, 1)$ of `RickerParams.pbcGram`. -/
@[simp] theorem pbcGram_zero_one (α β : ℝ) :
    P.pbcGram α β 0 1 =
      -P.a * P.pAlpha α * (1 - P.pAlpha α) - P.b * P.qBeta β * (1 - P.qBeta β) := by
  simp [pbcGram_def, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Entry $(1, 0)$ of `RickerParams.pbcGram`. -/
@[simp] theorem pbcGram_one_zero (α β : ℝ) :
    P.pbcGram α β 1 0 =
      -P.a * P.pAlpha α * (1 - P.pAlpha α) - P.b * P.qBeta β * (1 - P.qBeta β) := by
  simp [pbcGram_def, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Entry $(1, 1)$ of `RickerParams.pbcGram`. -/
@[simp] theorem pbcGram_one_one (α β : ℝ) :
    P.pbcGram α β 1 1 = (1 - P.qBeta β) ^ 2 + P.a ^ 2 * P.pAlpha α ^ 2 := by
  simp [pbcGram_def, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Trace formula for `RickerParams.pbcGram`. -/
theorem pbcGram_trace (α β : ℝ) :
    (P.pbcGram α β).trace =
      (1 - P.pAlpha α) ^ 2 + P.b ^ 2 * P.qBeta β ^ 2 +
        (1 - P.qBeta β) ^ 2 + P.a ^ 2 * P.pAlpha α ^ 2 := by
  rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply,
    pbcGram_zero_zero, pbcGram_one_one]; ring

/-- Determinant formula for `RickerParams.pbcGram`. -/
theorem pbcGram_det (α β : ℝ) :
    (P.pbcGram α β).det =
      ((1 - P.pAlpha α) * (1 - P.qBeta β) - P.a * P.b * P.pAlpha α * P.qBeta β) ^ 2 := by
  rw [pbcGram_def, Matrix.det_mul, Matrix.det_transpose, P.pbcJacobian_det]; ring

/-- Spectral-norm criterion via the Gram matrix `P.pbcGram α β`: if
$\mathrm{tr}\, A - \det A \le 1 - \varepsilon_1$ and $\det A \le 1 - \varepsilon_2$ for
$\varepsilon_1, \varepsilon_2 \in (0, 1)$, then
$\|J_{\alpha,\beta}\|_2 \le \sqrt{1 - \min(\varepsilon_1, \varepsilon_2)/2} < 1$. -/
theorem l2OpNorm_pbcJacobian_le_of_gram {α β ε₁ ε₂ : ℝ}
    (hε₁ : ε₁ ∈ Set.Ioo (0 : ℝ) 1) (hε₂ : ε₂ ∈ Set.Ioo (0 : ℝ) 1)
    (htr_det : (P.pbcGram α β).trace - (P.pbcGram α β).det ≤ 1 - ε₁)
    (hdet : (P.pbcGram α β).det ≤ 1 - ε₂) :
    (P.pbcJacobian α β).l2OpNorm ≤ √(1 - min ε₁ ε₂ / 2) ∧
      √(1 - min ε₁ ε₂ / 2) < 1 := by
  let η : ℝ := min ε₁ ε₂ / 2
  have hη_pos : 0 < η := div_pos (lt_min hε₁.1 hε₂.1) (by norm_num)
  have hη_lt : η < 1 / 2 := by dsimp [η]; linarith [min_le_left ε₁ ε₂, hε₁.2]
  let lam : ℝ := 1 - η
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  refine ⟨le_of_sq_le_sq ?_ (Real.sqrt_nonneg lam),
    (Real.sqrt_lt_sqrt hlam_pos.le (by dsimp [lam]; linarith)).trans_eq Real.sqrt_one⟩
  rw [Real.sq_sqrt hlam_pos.le, l2OpNorm_sq_fin_two, ← pbcGram_def]
  set t : ℝ := (P.pbcGram α β).trace; set d : ℝ := (P.pbcGram α β).det
  have ht_nn : 0 ≤ t := by dsimp [t]; rw [P.pbcGram_trace]; positivity
  have h2η_le : 2 * η ≤ ε₁ := by dsimp [η]; linarith [min_le_left ε₁ ε₂]
  have ht_lt : t ≤ 2 * lam := by dsimp [lam]; linarith [hε₂.1]
  have hsq_le : t ^ 2 - 4 * d ≤ (2 * lam - t) ^ 2 := by
    have hid : (2 * lam - t) ^ 2 - (t ^ 2 - 4 * d) =
        4 * ((1 - (t - d)) - 2 * η + η ^ 2 + η * t) := by dsimp [lam]; ring
    nlinarith [sq_nonneg η, mul_nonneg hη_pos.le ht_nn]
  linarith [(Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by linarith))]

/-- Variable-control local asymptotic stability from the spectral-norm Gram-matrix criterion on
closed control intervals. -/
theorem isVarLocallyAsymptoticallyStable_of_gram_Icc {α β : ℕ → ℝ}
    {α_lo α_hi β_lo β_hi ε₁ ε₂ : ℝ}
    (hα_bounds : 0 ≤ α_lo ∧ α_lo ≤ α_hi ∧ α_hi < 1)
    (hβ_bounds : 0 ≤ β_lo ∧ β_lo ≤ β_hi ∧ β_hi < 1)
    (hε₁ : ε₁ ∈ Set.Ioo (0 : ℝ) 1) (hε₂ : ε₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hα : ∀ n, α (n + 1) ∈ Set.Icc α_lo α_hi)
    (hβ : ∀ n, β (n + 1) ∈ Set.Icc β_lo β_hi)
    (htr_det : ∀ n, (P.pbcGram (α (n + 1)) (β (n + 1))).trace -
      (P.pbcGram (α (n + 1)) (β (n + 1))).det ≤ 1 - ε₁)
    (habs_det : ∀ n, |(1 - P.pAlpha (α (n + 1))) * (1 - P.qBeta (β (n + 1))) -
      P.a * P.b * P.pAlpha (α (n + 1)) * P.qBeta (β (n + 1))| ≤ 1 - ε₂) :
    P.IsVarLocallyAsymptoticallyStable α β := by
  have hlam_pos : 0 < √(1 - min ε₁ ε₂ / 2) :=
    Real.sqrt_pos.mpr (by linarith [min_le_left ε₁ ε₂, hε₁.2])
  have hstep : ∀ n, (P.pbcJacobian (α (n + 1)) (β (n + 1))).l2OpNorm ≤ √(1 - min ε₁ ε₂ / 2) ∧
      √(1 - min ε₁ ε₂ / 2) < 1 := fun n ↦ by
    refine P.l2OpNorm_pbcJacobian_le_of_gram hε₁ hε₂ (htr_det n) ?_
    rw [P.pbcGram_det, ← sq_abs]
    nlinarith [habs_det n, abs_nonneg ((1 - P.pAlpha (α (n + 1))) * (1 - P.qBeta (β (n + 1))) -
      P.a * P.b * P.pAlpha (α (n + 1)) * P.qBeta (β (n + 1))), hε₂.1, hε₂.2]
  exact P.lem_locstabst1_var_a_Icc (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
    hα_bounds hβ_bounds ⟨hlam_pos, (hstep 0).2⟩ hα hβ fun n ↦
      (norm_conjCLM_euclidean _).trans_le (hstep n).1

/-- Variable-control local asymptotic stability from the spectral-norm Gram-matrix criterion. -/
theorem isVarLocallyAsymptoticallyStable_of_gram {α β : ℕ → ℝ}
    {α_lo α_hi β_lo β_hi ε₁ ε₂ : ℝ}
    (hα_bounds : 0 ≤ α_lo ∧ α_lo < α_hi ∧ α_hi < 1)
    (hβ_bounds : 0 ≤ β_lo ∧ β_lo < β_hi ∧ β_hi < 1)
    (hε₁ : ε₁ ∈ Set.Ioo (0 : ℝ) 1) (hε₂ : ε₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hα : ∀ n, α (n + 1) ∈ Set.Ioo α_lo α_hi)
    (hβ : ∀ n, β (n + 1) ∈ Set.Ioo β_lo β_hi)
    (htr_det : ∀ n, (P.pbcGram (α (n + 1)) (β (n + 1))).trace -
      (P.pbcGram (α (n + 1)) (β (n + 1))).det ≤ 1 - ε₁)
    (habs_det : ∀ n, |(1 - P.pAlpha (α (n + 1))) * (1 - P.qBeta (β (n + 1))) -
      P.a * P.b * P.pAlpha (α (n + 1)) * P.qBeta (β (n + 1))| ≤ 1 - ε₂) :
    P.IsVarLocallyAsymptoticallyStable α β :=
  P.isVarLocallyAsymptoticallyStable_of_gram_Icc
    ⟨hα_bounds.1, hα_bounds.2.1.le, hα_bounds.2.2⟩
    ⟨hβ_bounds.1, hβ_bounds.2.1.le, hβ_bounds.2.2⟩ hε₁ hε₂
    (fun n ↦ Set.Ioo_subset_Icc_self (hα n)) (fun n ↦ Set.Ioo_subset_Icc_self (hβ n))
    htr_det habs_det

end VariableControlAndNorms

end RickerParams

end Papers.arxiv_2512_10919
