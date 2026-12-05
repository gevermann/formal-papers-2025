module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizamudheen V, Riyasudheen TK, Noufal
   Asharaf, Shefeeq T, "Modified Cubic B-spline Based Differential Quadrature Methods for
   Time-fractional Black-Scholes Equation", arXiv:2508.06780, https://arxiv.org/abs/2508.06780.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06780.Discretization

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Theoretical $\ell_\infty$ Stability of the Implicit L1-DQM Scheme

Formalizes Section 3 of Nizamudheen, Riyasudheen, Asharaf, and Shefeeq (`arXiv:2508.06780`):

- **Lemma 3.1** (`spatialStiffOp_norm_le`, `exists_spatialStiffOp_norm_bounds`, equation (3.1)):
  mesh-scaled $\ell_\infty$ operator-norm bound
  $$\|\mathbf{P}\|_\infty \le \frac{|a|}{h^2} R_Y + \frac{|b|}{h} R_X$$
  for $\mathbf{P} = \frac{a}{h^2}\mathbf{Y}_M + \frac{b}{h}\mathbf{X}_M$ with mesh-independent
  constants $R_X = 5322 / 259$ and $R_Y = (5322 / 259)^2$ for all $M \ge 7$ and $h > 0$.
- **Lemma 3.2** (`neumann_isUnit`, `neumann_summable`, `neumann_inv_eq_tsum`,
  `neumann_inv_norm_le`, `neumann_bijective_and_bound`, and matrix specialization
  `matrix_one_sub_isUnit_and_norm_le`): the Neumann series theorem on real Banach spaces for
  operators $A \in \mathcal{L}(\mathscr{X})$ with $\|A\| < 1$.
- **Theorem 3.1** (`schemeMatrix_isUnit_and_inv_norm_le`, `schemeMatrix_uniform_inv_bound`,
  `scheme_step_stability`, `scheme_multi_step_stability`,
  `scheme_multi_step_stability_of_le_one`, `scheme_multi_step_stability_uniform`, equation (3.2)):
  invertibility and uniform $\ell_\infty$ inverse bound
  $\|\mathbf{L}^{-1}\|_\infty \le (1 - \theta)^{-1}$ for the implicit $L1$-DQM system matrix
  $\mathbf{L} = (1 + c d)\mathbf{I} - d\,\mathbf{P}$, single-step and multi-step $\ell_\infty$
  stability estimates, and counterexample bounds (`schemeMatrix_inv_norm_lower_bound_linear`,
  `exists_small_h_refuting_uniform_inv_bound`, `ex1Params_small_h_refutes_uniform_inv_bound`)
  showing why a coupled mesh condition cannot be omitted as $h \to 0^+$.

All declarations are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2508_06780

/-! ### Lemma 3.1: Operator Norm Bound on the Spatial Stiffness Matrix (eq. (3.1)) -/

/-- **Lemma 3.1 (explicit mesh-scaled bound, eq. (3.1))**: for $M \ge 7$, $a, b \in \mathbb{R}$,
and $h > 0$, the discrete spatial stiffness operator
$\mathbf{P} = \frac{a}{h^2}\mathbf{Y}_M + \frac{b}{h}\mathbf{X}_M$ satisfies
$$\|\mathbf{P}\|_\infty \le \frac{|a|}{h^2} R_Y + \frac{|b|}{h} R_X$$
with $R_X = \mathrm{BSpline.modifiedCubicWeightBound1}$ and
$R_Y = \mathrm{BSpline.modifiedCubicWeightBound2}$. -/
theorem spatialStiffOp_norm_le {M : ℕ} (hM : 7 ≤ M) (a b : ℝ) {h : ℝ} (hh : 0 < h) :
    ‖spatialStiffOp a b h M‖ ≤
      (|a| / h ^ 2) * BSpline.modifiedCubicWeightBound2 +
        (|b| / h) * BSpline.modifiedCubicWeightBound1 := by
  rw [spatialStiffOp_def]
  exact BSpline.linfty_opNorm_linear_comb_modifiedCubicDQM_le hM a b hh

/-- **Lemma 3.1 (existential form)**: there exist mesh-independent positive constants $R_X > 0$
and $R_Y > 0$ such that for every $M \ge 7$, $a, b \in \mathbb{R}$, and $h > 0$,
$$\|\mathbf{P}\|_\infty \le \frac{|a|}{h^2} R_Y + \frac{|b|}{h} R_X.$$ -/
theorem exists_spatialStiffOp_norm_bounds :
    ∃ R_X > 0, ∃ R_Y > 0, ∀ {M : ℕ}, 7 ≤ M → ∀ (a b : ℝ) {h : ℝ}, 0 < h →
      ‖spatialStiffOp a b h M‖ ≤ (|a| / h ^ 2) * R_Y + (|b| / h) * R_X := by
  refine ⟨BSpline.modifiedCubicWeightBound1, ?_, BSpline.modifiedCubicWeightBound2, ?_,
    fun {M} hM a b {h} hh ↦ spatialStiffOp_norm_le hM a b hh⟩
  · rw [BSpline.modifiedCubicWeightBound1_def]; norm_num
  · rw [BSpline.modifiedCubicWeightBound2_def]; norm_num

/-! ### Lemma 3.2: Neumann Series Theorem on Real Banach Spaces -/

private lemma tsum_pow_norm_le_inv_one_sub {R : Type*} [NormedRing R]
    (h1 : ‖(1 : R)‖ ≤ 1) {x : R} (hx : ‖x‖ < 1) :
    ‖∑' n : ℕ, x ^ n‖ ≤ (1 - ‖x‖)⁻¹ := by
  have hpow_le : ∀ n : ℕ, ‖x ^ n‖ ≤ ‖x‖ ^ n := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      calc ‖x ^ (n + 1)‖ = ‖x ^ n * x‖ := by rw [pow_succ]
        _ ≤ ‖x ^ n‖ * ‖x‖ := norm_mul_le _ _
        _ ≤ ‖x‖ ^ n * ‖x‖ := mul_le_mul_of_nonneg_right ih (norm_nonneg x)
        _ = ‖x‖ ^ (n + 1) := by rw [pow_succ]
  have hgeom : Summable (fun n : ℕ ↦ ‖x‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg x) hx
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖x ^ n‖) :=
    hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpow_le
  calc ‖∑' n : ℕ, x ^ n‖
      ≤ ∑' n : ℕ, ‖x ^ n‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ‖x‖ ^ n := hnorm_sum.tsum_le_tsum hpow_le hgeom
    _ = (1 - ‖x‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg x) hx

/-- **Lemma 3.2 (1) (Neumann series invertibility)**: if $\mathscr{X}$ is a real Banach space and
$A \in \mathcal{L}(\mathscr{X})$ satisfies $\|A\| < 1$, then $I - A$ is a unit in
$\mathcal{L}(\mathscr{X})$. -/
theorem neumann_isUnit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {A : X →L[ℝ] X} (hA : ‖A‖ < 1) :
    IsUnit (ContinuousLinearMap.id ℝ X - A) :=
  isUnit_one_sub_of_norm_lt_one hA

/-- **Lemma 3.2 (2a) (Neumann series summability)**: if $\|A\| < 1$ on a real Banach space, the
operator power series $\sum_{n=0}^\infty A^n$ is summable in $\mathcal{L}(\mathscr{X})$. -/
theorem neumann_summable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {A : X →L[ℝ] X} (hA : ‖A‖ < 1) :
    Summable (fun n : ℕ ↦ A ^ n) :=
  summable_geometric_of_norm_lt_one hA

/-- **Lemma 3.2 (2b) (Neumann series inverse formula)**: under $\|A\| < 1$,
$$(I - A)^{-1} = \sum_{n=0}^\infty A^n.$$ -/
theorem neumann_inv_eq_tsum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {A : X →L[ℝ] X} (hA : ‖A‖ < 1) :
    (((neumann_isUnit hA).unit⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) = ∑' n : ℕ, A ^ n := by
  have hu : (neumann_isUnit hA).unit = Units.oneSub A hA :=
    Units.ext (neumann_isUnit hA).unit_spec
  rw [hu]
  rfl

/-- **Lemma 3.2 (3) (Neumann series norm bound)**: under $\|A\| < 1$,
$$\|(I - A)^{-1}\| \le \frac{1}{1 - \|A\|}.$$ -/
theorem neumann_inv_norm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {A : X →L[ℝ] X} (hA : ‖A‖ < 1) :
    ‖(((neumann_isUnit hA).unit⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X)‖ ≤ (1 - ‖A‖)⁻¹ := by
  rw [neumann_inv_eq_tsum hA]
  exact tsum_pow_norm_le_inv_one_sub ContinuousLinearMap.norm_id_le hA

/-- **Lemma 3.2 (4) (Bijectivity and continuous solution bound)**: if $\|A\| < 1$ on a real
Banach space $\mathscr{X}$, then $I - A : \mathscr{X} \to \mathscr{X}$ is bijective, and for
every $y \in \mathscr{X}$ there exists a unique $x \in \mathscr{X}$ solving $x - A x = y$ with
$$\|x\| \le \frac{1}{1 - \|A\|}\|y\|.$$ -/
theorem neumann_bijective_and_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {A : X →L[ℝ] X} (hA : ‖A‖ < 1) :
    Function.Bijective (ContinuousLinearMap.id ℝ X - A) ∧
      ∀ y : X, ∃! x : X, x - A x = y ∧ ‖x‖ ≤ (1 - ‖A‖)⁻¹ * ‖y‖ := by
  obtain ⟨u, hu_val⟩ := neumann_isUnit hA
  have hleft : ∀ x : X, ((u⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) (x - A x) = x := by
    intro x
    have hmul : ((u⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) * (u : X →L[ℝ] X) = 1 := Units.inv_mul u
    have h1 := DFunLike.congr_fun hmul x
    simpa [hu_val, mul_apply_eq_comp, sub_apply] using h1
  have hright : ∀ y : X,
      ((u⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) y - A (((u⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) y) = y := by
    intro y
    have hmul : (u : X →L[ℝ] X) * ((u⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) = 1 := Units.mul_inv u
    have h1 := DFunLike.congr_fun hmul y
    simpa [hu_val, mul_apply_eq_comp, sub_apply] using h1
  have hnorm_u : ‖((u⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X)‖ ≤ (1 - ‖A‖)⁻¹ := by
    have hu_eq : u = (neumann_isUnit hA).unit :=
      Units.ext (hu_val.trans (neumann_isUnit hA).unit_spec.symm)
    rw [hu_eq]
    exact neumann_inv_norm_le hA
  refine ⟨⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ⟨((u⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) y, hright y⟩⟩,
    fun y ↦ ?_⟩
  · have h' : x₁ - A x₁ = x₂ - A x₂ := h
    rw [← hleft x₁, h', hleft x₂]
  · refine ⟨((u⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) y, ⟨hright y, ?_⟩, fun x hx ↦ ?_⟩
    · calc ‖((u⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X) y‖
          ≤ ‖((u⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X)‖ * ‖y‖ :=
            ((u⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X).le_opNorm y
        _ ≤ (1 - ‖A‖)⁻¹ * ‖y‖ :=
            mul_le_mul_of_nonneg_right hnorm_u (norm_nonneg y)
    · rw [← hleft x, hx.1]

/-- **Matrix specialization of Lemma 3.2**: for any finite real matrix $\mathbf{Q}$ with
$\ell_\infty$ operator norm $\|\mathbf{Q}\|_\infty < 1$, $\mathbf{I} - \mathbf{Q}$ is
invertible and $\|(\mathbf{I} - \mathbf{Q})^{-1}\|_\infty \le (1 - \|\mathbf{Q}\|_\infty)^{-1}$. -/
theorem matrix_one_sub_isUnit_and_norm_le {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : ‖Q‖ < 1) :
    IsUnit (1 - Q) ∧ ‖(1 - Q)⁻¹‖ ≤ (1 - ‖Q‖)⁻¹ := by
  let u : (Matrix n n ℝ)ˣ := Units.oneSub Q hQ
  have hu : IsUnit (1 - Q) := ⟨u, rfl⟩
  have hmul : (1 - Q) * (u⁻¹ : (Matrix n n ℝ)ˣ) = 1 := u.mul_inv
  have hinv : (1 - Q)⁻¹ = (u⁻¹ : (Matrix n n ℝ)ˣ) :=
    Matrix.inv_eq_right_inv hmul
  have hone : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
    rw [Matrix.linfty_opNorm_def]
    suffices hsup : (Finset.univ.sup fun i : n ↦ ∑ j : n, ‖(1 : Matrix n n ℝ) i j‖₊) ≤ 1 by
      exact_mod_cast hsup
    refine Finset.sup_le fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [Matrix.one_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (hj.symm : i ≠ j), nnNorm_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  refine ⟨hu, ?_⟩
  rw [hinv]
  exact tsum_pow_norm_le_inv_one_sub hone hQ

/-! ### Theorem 3.1: Invertibility and Uniform $\ell_\infty$ Stability of $\mathbf{L}$ -/

/-- **Theorem 3.1 (core resolvent estimate)**: for $c > 0$, $d > 0$, and
$d \|\mathbf{P}\|_\infty < 1 + c d$, the implicit $L1$-DQM system matrix
$\mathbf{L} = (1 + c d)\mathbf{I} - d\,\mathbf{P}$ is invertible and satisfies
$$\|\mathbf{L}^{-1}\|_\infty \le \frac{1}{1 + c d - d\|\mathbf{P}\|_\infty}.$$ -/
theorem schemeMatrix_isUnit_and_inv_norm_le {M : ℕ} {a b c d h : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hbound : d * ‖spatialStiffOp a b h M‖ < 1 + c * d) :
    IsUnit (schemeMatrix a b c d h M) ∧
      ‖(schemeMatrix a b c d h M)⁻¹‖ ≤ (1 + c * d - d * ‖spatialStiffOp a b h M‖)⁻¹ := by
  set s : ℝ := 1 + c * d
  have hs : 0 < s := by dsimp [s]; nlinarith
  set P : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := spatialStiffOp a b h M
  set Q : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := (d / s) • P
  have hL_eq : schemeMatrix a b c d h M = s • (1 - Q) := by
    rw [schemeMatrix_def, smul_sub, smul_smul, mul_div_cancel₀ _ hs.ne']
  have hQ_norm : ‖Q‖ = (d / s) * ‖P‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hd hs)]
  have hQ_lt : ‖Q‖ < 1 := by
    rw [hQ_norm, div_mul_eq_mul_div, div_lt_one hs]
    exact hbound
  obtain ⟨huQ, hnormQ⟩ := matrix_one_sub_isUnit_and_norm_le hQ_lt
  have huL : IsUnit (schemeMatrix a b c d h M) := by
    rw [hL_eq]
    exact ⟨Units.mk0 s hs.ne' • huQ.unit, rfl⟩
  have hLinv_eq : (schemeMatrix a b c d h M)⁻¹ = s⁻¹ • (1 - Q)⁻¹ := by
    rw [hL_eq]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul,
      Matrix.mul_nonsing_inv (1 - Q) ((Matrix.isUnit_iff_isUnit_det (1 - Q)).mp huQ)]
  refine ⟨huL, ?_⟩
  rw [hLinv_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
  have hdenom_pos : 0 < 1 - ‖Q‖ := sub_pos.mpr hQ_lt
  have hprod_eq : s * (1 - ‖Q‖) = s - d * ‖P‖ := by
    rw [hQ_norm]
    field_simp [hs.ne']
  calc s⁻¹ * ‖(1 - Q)⁻¹‖
      ≤ s⁻¹ * (1 - ‖Q‖)⁻¹ := mul_le_mul_of_nonneg_left hnormQ (inv_nonneg.mpr hs.le)
    _ = (s * (1 - ‖Q‖))⁻¹ := by rw [mul_inv]
    _ = (s - d * ‖P‖)⁻¹ := by rw [hprod_eq]

/-- **Theorem 3.1 (mesh-independent uniform inverse bound)**: for $M \ge 7$, $h > 0$, $c > 0$,
$d > 0$, and $\theta \in [0, 1)$, if the mesh condition
$$d\left(\frac{|a|}{h^2} R_Y + \frac{|b|}{h} R_X\right) \le \theta(1 + c d)$$
holds, then $\mathbf{L}$ is invertible and satisfies the mesh-independent bound
$$\|\mathbf{L}^{-1}\|_\infty \le \frac{1}{1 - \theta}.$$ -/
theorem schemeMatrix_uniform_inv_bound {M : ℕ} (hM : 7 ≤ M) {a b c d h θ : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hd : 0 < d) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hcond : d * ((|a| / h ^ 2) * BSpline.modifiedCubicWeightBound2 +
      (|b| / h) * BSpline.modifiedCubicWeightBound1) ≤ θ * (1 + c * d)) :
    IsUnit (schemeMatrix a b c d h M) ∧
      ‖(schemeMatrix a b c d h M)⁻¹‖ ≤ (1 - θ)⁻¹ := by
  have hs : 0 < 1 + c * d := by nlinarith
  have hP := spatialStiffOp_norm_le hM a b hh
  have hdP_le : d * ‖spatialStiffOp a b h M‖ ≤ θ * (1 + c * d) :=
    (mul_le_mul_of_nonneg_left hP hd.le).trans hcond
  have hdP_lt : d * ‖spatialStiffOp a b h M‖ < 1 + c * d := by
    calc d * ‖spatialStiffOp a b h M‖
        ≤ θ * (1 + c * d) := hdP_le
      _ < 1 * (1 + c * d) := mul_lt_mul_of_pos_right hθ1 hs
      _ = 1 + c * d := one_mul _
  obtain ⟨hu, hinv⟩ := schemeMatrix_isUnit_and_inv_norm_le hc hd hdP_lt
  refine ⟨hu, hinv.trans ?_⟩
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hθ_nn : 0 ≤ θ * (1 + c * d) := mul_nonneg hθ0 hs.le
  have hlow : (1 - θ) * (1 + c * d) ≤ 1 + c * d - d * ‖spatialStiffOp a b h M‖ := by
    linarith
  have hcd_ge_one : 1 ≤ 1 + c * d := by nlinarith
  calc (1 + c * d - d * ‖spatialStiffOp a b h M‖)⁻¹
      ≤ ((1 - θ) * (1 + c * d))⁻¹ := inv_anti₀ (mul_pos h1θ hs) hlow
    _ = (1 - θ)⁻¹ * (1 + c * d)⁻¹ := mul_inv _ _
    _ ≤ (1 - θ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hcd_ge_one) (inv_nonneg.mpr h1θ.le)
    _ = (1 - θ)⁻¹ := mul_one _

/-- **Single-step $\ell_\infty$ stability estimate**: if $\mathbf{L}$ is invertible with
$\|\mathbf{L}^{-1}\|_\infty \le C$ and $\mathbf{L}\mathbf{U}^{k+1} =
\mathbf{R}^{k+1}_{\mathrm{exact}}$, then for $0 < \alpha < 1$ and $d \ge 0$,
$$\|\mathbf{U}^{k+1}\|_\infty \le C \left(\sum_{p=0}^{k-1} (\delta_p - \delta_{p+1})
\|\mathbf{U}^{k-p}\|_\infty + \delta_k \|\mathbf{U}^0\|_\infty +
d \|\mathbf{F}^{k+1}\|_\infty\right).$$ -/
theorem scheme_step_stability {M : ℕ} {a b c d h α C : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hd : 0 ≤ d)
    (hL : IsUnit (schemeMatrix a b c d h M))
    (hLinv : ‖(schemeMatrix a b c d h M)⁻¹‖ ≤ C)
    {U F : ℕ → Fin (M + 1) → ℝ} {k : ℕ}
    (hstep : schemeMatrix a b c d h M *ᵥ U (k + 1) = exactHistoryRHS α k U F d) :
    ‖U (k + 1)‖ ≤
      C * ((∑ p ∈ Finset.range k,
        (MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1)) *
          ‖U (k - p)‖) +
        MeasureTheory.caputoL1Weight α k * ‖U 0‖ + d * ‖F (k + 1)‖) := by
  have hsol : U (k + 1) = (schemeMatrix a b c d h M)⁻¹ *ᵥ exactHistoryRHS α k U F d := by
    rw [← hstep, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hL), Matrix.one_mulVec]
  have hrhs : ‖exactHistoryRHS α k U F d‖ ≤
      (∑ p ∈ Finset.range k,
        (MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1)) *
          ‖U (k - p)‖) +
        MeasureTheory.caputoL1Weight α k * ‖U 0‖ + d * ‖F (k + 1)‖ := by
    rw [exactHistoryRHS_def]
    calc ‖(∑ p ∈ Finset.range k,
            (MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1)) •
              U (k - p)) +
            MeasureTheory.caputoL1Weight α k • U 0 + d • F (k + 1)‖
        ≤ ‖(∑ p ∈ Finset.range k,
            (MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1)) •
              U (k - p)) +
            MeasureTheory.caputoL1Weight α k • U 0‖ + ‖d • F (k + 1)‖ :=
          norm_add_le _ _
      _ ≤ ‖∑ p ∈ Finset.range k,
            (MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1)) •
              U (k - p)‖ +
            ‖MeasureTheory.caputoL1Weight α k • U 0‖ + ‖d • F (k + 1)‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ (∑ p ∈ Finset.range k,
            ‖(MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1)) •
              U (k - p)‖) +
            ‖MeasureTheory.caputoL1Weight α k • U 0‖ + ‖d • F (k + 1)‖ := by
          gcongr
          exact norm_sum_le _ _
      _ = (∑ p ∈ Finset.range k,
            (MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1)) *
              ‖U (k - p)‖) +
            MeasureTheory.caputoL1Weight α k * ‖U 0‖ + d * ‖F (k + 1)‖ := by
          have hsum_eq : ∑ p ∈ Finset.range k,
              ‖(MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1)) •
                U (k - p)‖ =
              ∑ p ∈ Finset.range k,
                (MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1)) *
                  ‖U (k - p)‖ := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs,
              abs_of_pos (MeasureTheory.caputoL1Weight_sub_succ_pos hα0 hα1 p)]
          rw [hsum_eq, norm_smul, Real.norm_eq_abs,
            abs_of_pos (MeasureTheory.caputoL1Weight_pos hα1 k), norm_smul, Real.norm_eq_abs,
            abs_of_nonneg hd]
  calc ‖U (k + 1)‖
      = ‖(schemeMatrix a b c d h M)⁻¹ *ᵥ exactHistoryRHS α k U F d‖ := by rw [hsol]
    _ ≤ ‖(schemeMatrix a b c d h M)⁻¹‖ * ‖exactHistoryRHS α k U F d‖ :=
        Matrix.linfty_opNorm_mulVec _ _
    _ ≤ C * ((∑ p ∈ Finset.range k,
          (MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1)) *
            ‖U (k - p)‖) +
          MeasureTheory.caputoL1Weight α k * ‖U 0‖ + d * ‖F (k + 1)‖) :=
        mul_le_mul hLinv hrhs (norm_nonneg _) ((norm_nonneg _).trans hLinv)

private lemma history_convex_comb_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ}
    {uNorm : ℕ → ℝ} {B : ℝ} (hB : ∀ j ≤ k, uNorm j ≤ B) :
    (∑ p ∈ Finset.range k,
      (MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1)) *
        uNorm (k - p)) +
      MeasureTheory.caputoL1Weight α k * uNorm 0 ≤ B := by
  have hsum_le : ∑ p ∈ Finset.range k,
      (MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1)) *
        uNorm (k - p) ≤
      ∑ p ∈ Finset.range k,
        (MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1)) * B := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hB (k - p) (Nat.sub_le k p))
      (MeasureTheory.caputoL1Weight_sub_succ_pos hα0 hα1 p).le
  have h0_le : MeasureTheory.caputoL1Weight α k * uNorm 0 ≤
      MeasureTheory.caputoL1Weight α k * B :=
    mul_le_mul_of_nonneg_left (hB 0 (Nat.zero_le k)) (MeasureTheory.caputoL1Weight_pos hα1 k).le
  have hwt : (∑ p ∈ Finset.range k,
      (MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1))) +
      MeasureTheory.caputoL1Weight α k = 1 :=
    MeasureTheory.sum_caputoL1_history_weights hα1 k
  calc (∑ p ∈ Finset.range k,
          (MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1)) *
            uNorm (k - p)) +
        MeasureTheory.caputoL1Weight α k * uNorm 0
      ≤ (∑ p ∈ Finset.range k,
          (MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1)) * B) +
          MeasureTheory.caputoL1Weight α k * B := add_le_add hsum_le h0_le
    _ = ((∑ p ∈ Finset.range k,
          (MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1))) +
          MeasureTheory.caputoL1Weight α k) * B := by
        rw [← Finset.sum_mul, ← add_mul]
    _ = B := by rw [hwt, one_mul]

/-- **Multi-step $\ell_\infty$ stability (uniform resolvent regime $C \ge 1$)**: under the
hypotheses of `scheme_step_stability` with $C \ge 1$ (such as $C = (1 - \theta)^{-1}$ from
Theorem 3.1), if $\|\mathbf{F}^{k+1}\|_\infty \le M_F$ for all $k < N$, then for every
$n \le N$,
$$\|\mathbf{U}^n\|_\infty \le C^n \left(\|\mathbf{U}^0\|_\infty + n\,d\,M_F\right).$$ -/
theorem scheme_multi_step_stability {M N : ℕ} {a b c d h α C M_F : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hd : 0 ≤ d) (hC1 : 1 ≤ C) (hMF : 0 ≤ M_F)
    (hL : IsUnit (schemeMatrix a b c d h M))
    (hLinv : ‖(schemeMatrix a b c d h M)⁻¹‖ ≤ C)
    {U F : ℕ → Fin (M + 1) → ℝ}
    (hsteps : ∀ k < N, schemeMatrix a b c d h M *ᵥ U (k + 1) = exactHistoryRHS α k U F d)
    (hF : ∀ k < N, ‖F (k + 1)‖ ≤ M_F) :
    ∀ n ≤ N, ‖U n‖ ≤ C ^ n * (‖U 0‖ + (n : ℝ) * d * M_F) := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnN
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      have hkN : k < N := Nat.lt_of_succ_le hnN
      have hstep := scheme_step_stability hα0 hα1 hd hL hLinv (hsteps k hkN)
      have hBk : ∀ j ≤ k, ‖U j‖ ≤ C ^ k * (‖U 0‖ + (k : ℝ) * d * M_F) := by
        intro j hjk
        have hjN : j ≤ N := hjk.trans hkN.le
        have hpow : C ^ j ≤ C ^ k := pow_le_pow_right₀ hC1 hjk
        have hlin : ‖U 0‖ + (j : ℝ) * d * M_F ≤ ‖U 0‖ + (k : ℝ) * d * M_F := by
          have hj_le : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
          gcongr
        calc ‖U j‖
            ≤ C ^ j * (‖U 0‖ + (j : ℝ) * d * M_F) := ih j (Nat.lt_succ_of_le hjk) hjN
          _ ≤ C ^ k * (‖U 0‖ + (k : ℝ) * d * M_F) :=
              mul_le_mul hpow hlin (by positivity) (pow_nonneg hC0 k)
      have hhist := history_convex_comb_le hα0 hα1 (k := k) (uNorm := fun j ↦ ‖U j‖) hBk
      have hFk : d * ‖F (k + 1)‖ ≤ d * M_F := mul_le_mul_of_nonneg_left (hF k hkN) hd
      have hCpow : C ≤ C ^ (k + 1) := by
        simpa using pow_le_pow_right₀ hC1 (Nat.le_add_left 1 k)
      calc ‖U (k + 1)‖
          ≤ C * ((∑ p ∈ Finset.range k,
              (MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1)) *
                ‖U (k - p)‖) +
              MeasureTheory.caputoL1Weight α k * ‖U 0‖ + d * ‖F (k + 1)‖) := hstep
        _ ≤ C * (C ^ k * (‖U 0‖ + (k : ℝ) * d * M_F) + d * M_F) := by
            gcongr
        _ = C ^ (k + 1) * (‖U 0‖ + (k : ℝ) * d * M_F) + C * (d * M_F) := by
            rw [pow_succ']
            ring
        _ ≤ C ^ (k + 1) * (‖U 0‖ + (k : ℝ) * d * M_F) + C ^ (k + 1) * (d * M_F) := by
            gcongr
        _ = C ^ (k + 1) * (‖U 0‖ + ((k + 1 : ℕ) : ℝ) * d * M_F) := by
            push_cast
            ring

/-- **Multi-step $\ell_\infty$ stability (contractive regime $C \le 1$)**: when
$\|\mathbf{L}^{-1}\|_\infty \le C \le 1$ (e.g. $\|\mathbf{P}\|_\infty \le c$) and
$\|\mathbf{F}^{k+1}\|_\infty \le M_F$ for all $k < N$,
$$\|\mathbf{U}^n\|_\infty \le \|\mathbf{U}^0\|_\infty + n\,C\,d\,M_F \qquad
(\forall\, n \le N).$$ -/
theorem scheme_multi_step_stability_of_le_one {M N : ℕ} {a b c d h α C M_F : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hd : 0 ≤ d) (hC1 : C ≤ 1) (hMF : 0 ≤ M_F)
    (hL : IsUnit (schemeMatrix a b c d h M))
    (hLinv : ‖(schemeMatrix a b c d h M)⁻¹‖ ≤ C)
    {U F : ℕ → Fin (M + 1) → ℝ}
    (hsteps : ∀ k < N, schemeMatrix a b c d h M *ᵥ U (k + 1) = exactHistoryRHS α k U F d)
    (hF : ∀ k < N, ‖F (k + 1)‖ ≤ M_F) :
    ∀ n ≤ N, ‖U n‖ ≤ ‖U 0‖ + (n : ℝ) * (C * d * M_F) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hLinv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnN
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      have hkN : k < N := Nat.lt_of_succ_le hnN
      have hstep := scheme_step_stability hα0 hα1 hd hL hLinv (hsteps k hkN)
      have hBk : ∀ j ≤ k, ‖U j‖ ≤ ‖U 0‖ + (k : ℝ) * (C * d * M_F) := by
        intro j hjk
        have hjN : j ≤ N := hjk.trans hkN.le
        have hj_le : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
        calc ‖U j‖
            ≤ ‖U 0‖ + (j : ℝ) * (C * d * M_F) := ih j (Nat.lt_succ_of_le hjk) hjN
          _ ≤ ‖U 0‖ + (k : ℝ) * (C * d * M_F) := by gcongr
      have hhist := history_convex_comb_le hα0 hα1 (k := k) (uNorm := fun j ↦ ‖U j‖) hBk
      have hFk : d * ‖F (k + 1)‖ ≤ d * M_F := mul_le_mul_of_nonneg_left (hF k hkN) hd
      have hbase_nn : 0 ≤ ‖U 0‖ + (k : ℝ) * (C * d * M_F) := by positivity
      calc ‖U (k + 1)‖
          ≤ C * ((∑ p ∈ Finset.range k,
              (MeasureTheory.caputoL1Weight α p - MeasureTheory.caputoL1Weight α (p + 1)) *
                ‖U (k - p)‖) +
              MeasureTheory.caputoL1Weight α k * ‖U 0‖ + d * ‖F (k + 1)‖) := hstep
        _ ≤ C * (‖U 0‖ + (k : ℝ) * (C * d * M_F) + d * M_F) := by
            gcongr
        _ ≤ 1 * (‖U 0‖ + (k : ℝ) * (C * d * M_F)) + C * (d * M_F) := by
            rw [mul_add]
            exact add_le_add_left (mul_le_mul_of_nonneg_right hC1 hbase_nn) _
        _ = ‖U 0‖ + ((k + 1 : ℕ) : ℝ) * (C * d * M_F) := by
            push_cast
            ring

/-- **End-to-end mesh-uniform multi-step $\ell_\infty$ stability**: under the uniform mesh
coupling condition of `schemeMatrix_uniform_inv_bound` with $\theta \in [0, 1)$,
$$\|\mathbf{U}^n\|_\infty \le (1 - \theta)^{-n} \left(\|\mathbf{U}^0\|_\infty +
n\,d\,M_F\right)$$
for all $n \le N$. -/
theorem scheme_multi_step_stability_uniform {M N : ℕ} (hM : 7 ≤ M) {a b c d h θ α M_F : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hh : 0 < h) (hc : 0 < c) (hd : 0 < d)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hMF : 0 ≤ M_F)
    (hcond : d * ((|a| / h ^ 2) * BSpline.modifiedCubicWeightBound2 +
      (|b| / h) * BSpline.modifiedCubicWeightBound1) ≤ θ * (1 + c * d))
    {U F : ℕ → Fin (M + 1) → ℝ}
    (hsteps : ∀ k < N, schemeMatrix a b c d h M *ᵥ U (k + 1) = exactHistoryRHS α k U F d)
    (hF : ∀ k < N, ‖F (k + 1)‖ ≤ M_F) :
    ∀ n ≤ N, ‖U n‖ ≤ (1 - θ)⁻¹ ^ n * (‖U 0‖ + (n : ℝ) * d * M_F) := by
  obtain ⟨hu, hinv⟩ := schemeMatrix_uniform_inv_bound hM hh hc hd hθ0 hθ1 hcond
  have hC1 : 1 ≤ (1 - θ)⁻¹ := by
    rw [one_le_inv₀ (sub_pos.mpr hθ1)]
    linarith
  exact scheme_multi_step_stability hα0 hα1 hd.le hC1 hMF hu hinv hsteps hF

private lemma spatialStiffOp_linear_ramp {M : ℕ} (hM : 7 ≤ M) (a b : ℝ) {h : ℝ} (hh : 0 < h) :
    spatialStiffOp a b h M *ᵥ (fun i : Fin (M + 1) ↦ (i.1 : ℝ) / (M : ℝ)) =
      (b / ((M : ℝ) * h)) • (fun _ : Fin (M + 1) ↦ (1 : ℝ)) ∧
      spatialStiffOp a b h M *ᵥ (fun _ : Fin (M + 1) ↦ (1 : ℝ)) = 0 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_eq : (fun i : Fin (M + 1) ↦ (1 : ℝ)) =
      fun i : Fin (M + 1) ↦ (Polynomial.C (1 : ℝ)).eval (0 + (i.1 : ℝ) * h) := by
    ext i; simp
  have hd1_one : dqmFirstDeriv (M := M) h (fun _ ↦ (1 : ℝ)) = 0 := by
    rw [h1_eq, dqmFirstDeriv_poly_eq hM hh (Polynomial.C (1 : ℝ))
      ((Polynomial.natDegree_C (1 : ℝ)).le.trans (by decide))]
    ext i; simp
  have hd2_one : dqmSecondDeriv (M := M) h (fun _ ↦ (1 : ℝ)) = 0 := by
    rw [h1_eq, dqmSecondDeriv_poly_eq hM hh (Polynomial.C (1 : ℝ))
      ((Polynomial.natDegree_C (1 : ℝ)).le.trans (by decide))]
    ext i; simp
  have hP_one : spatialStiffOp a b h M *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    rw [spatialStiffOp_mulVec_eq, hd2_one, hd1_one, smul_zero, smul_zero, add_zero]
  let q : Polynomial ℝ := Polynomial.C (((M : ℝ) * h)⁻¹) * Polynomial.X
  have hq_deg : q.natDegree ≤ 3 := by
    have hX : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := Polynomial.natDegree_X_le
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
  have hq_eval : (fun i : Fin (M + 1) ↦ (i.1 : ℝ) / (M : ℝ)) =
      fun i : Fin (M + 1) ↦ q.eval (0 + (i.1 : ℝ) * h) := by
    ext i
    simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zero_add]
    field_simp [hM_pos.ne', hh.ne']
  have hd1_lin : dqmFirstDeriv (M := M) h (fun i : Fin (M + 1) ↦ (i.1 : ℝ) / (M : ℝ)) =
      ((M : ℝ) * h)⁻¹ • (fun _ ↦ (1 : ℝ)) := by
    rw [hq_eval, dqmFirstDeriv_poly_eq hM hh q hq_deg]
    ext i
    simp [q]
  have hd2_lin : dqmSecondDeriv (M := M) h (fun i : Fin (M + 1) ↦ (i.1 : ℝ) / (M : ℝ)) = 0 := by
    rw [hq_eval, dqmSecondDeriv_poly_eq hM hh q hq_deg]
    ext i
    simp [q]
  refine ⟨?_, hP_one⟩
  rw [spatialStiffOp_mulVec_eq, hd2_lin, hd1_lin, smul_zero, zero_add, smul_smul,
    div_eq_mul_inv]

private lemma norm_linear_ramp_le_one {M : ℕ} (hM : 7 ≤ M) :
    ‖fun i : Fin (M + 1) ↦ (i.1 : ℝ) / (M : ℝ)‖ ≤ 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hM_pos.le),
    div_le_one hM_pos]
  exact Nat.cast_le.mpr (Nat.le_of_lt_succ i.2)

/-- **Exact lower bound on $\|\mathbf{L}^{-1}\|_\infty$ along the linear ramp mode**: for any
$M \ge 7$, $h > 0$, $1 + c d \ne 0$, if $\mathbf{L}$ is invertible then
$$\frac{|b\,d|}{M\,h\,(1 + c d)^2} \le \|\mathbf{L}^{-1}\|_\infty.$$ -/
theorem schemeMatrix_inv_norm_lower_bound_linear {M : ℕ} (hM : 7 ≤ M) {a b c d h : ℝ}
    (hh : 0 < h) (hs : 1 + c * d ≠ 0) (hL : IsUnit (schemeMatrix a b c d h M)) :
    |b * d| / ((M : ℝ) * h * (1 + c * d) ^ 2) ≤ ‖(schemeMatrix a b c d h M)⁻¹‖ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  let e0 : Fin (M + 1) → ℝ := fun _ ↦ 1
  let v : Fin (M + 1) → ℝ := fun i ↦ (i.1 : ℝ) / (M : ℝ)
  obtain ⟨hP_v, hP_e0⟩ := spatialStiffOp_linear_ramp hM a b hh
  have hL_e0 : schemeMatrix a b c d h M *ᵥ e0 = (1 + c * d) • e0 := by
    rw [schemeMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, hP_e0, smul_zero, sub_zero]
  have hL_v : schemeMatrix a b c d h M *ᵥ v =
      (1 + c * d) • v - (b * d / ((M : ℝ) * h)) • e0 := by
    rw [schemeMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, hP_v, smul_smul]
    congr 1
    exact congr_arg (fun k : ℝ ↦ k • e0) (by ring)
  let x : Fin (M + 1) → ℝ :=
    (1 + c * d)⁻¹ • v + (b * d / ((M : ℝ) * h * (1 + c * d) ^ 2)) • e0
  have hLx : schemeMatrix a b c d h M *ᵥ x = v := by
    dsimp [x]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hL_v, hL_e0,
      smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul, smul_smul]
    have hcoeff : (1 + c * d)⁻¹ * (b * d / ((M : ℝ) * h)) =
        (b * d / ((M : ℝ) * h * (1 + c * d) ^ 2)) * (1 + c * d) := by
      field_simp [hM_pos.ne', hh.ne', hs]
    rw [hcoeff, sub_add_cancel]
  have hx_eq : x = (schemeMatrix a b c d h M)⁻¹ *ᵥ v := by
    rw [← hLx, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hL), Matrix.one_mulVec]
  have hx0 : |x ⟨0, Nat.succ_pos M⟩| = |b * d| / ((M : ℝ) * h * (1 + c * d) ^ 2) := by
    have hv0 : v ⟨0, Nat.succ_pos M⟩ = 0 := by simp [v]
    have hden_pos : 0 < (M : ℝ) * h * (1 + c * d) ^ 2 :=
      mul_pos (mul_pos hM_pos hh) (sq_pos_of_ne_zero hs)
    simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv0, mul_zero, zero_add,
      e0, mul_one]
    rw [abs_div, abs_of_pos hden_pos]
  have hx0_le : |x ⟨0, Nat.succ_pos M⟩| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm x ⟨0, Nat.succ_pos M⟩
  calc |b * d| / ((M : ℝ) * h * (1 + c * d) ^ 2)
      = |x ⟨0, Nat.succ_pos M⟩| := hx0.symm
    _ ≤ ‖x‖ := hx0_le
    _ = ‖(schemeMatrix a b c d h M)⁻¹ *ᵥ v‖ := by rw [hx_eq]
    _ ≤ ‖(schemeMatrix a b c d h M)⁻¹‖ * ‖v‖ := Matrix.linfty_opNorm_mulVec _ _
    _ ≤ ‖(schemeMatrix a b c d h M)⁻¹‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_linear_ramp_le_one hM) (norm_nonneg _)
    _ = ‖(schemeMatrix a b c d h M)⁻¹‖ := mul_one _

private lemma exists_large_inv_h_isUnit {M : ℕ} (a b c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (T0 : ℝ) :
    ∃ t : ℝ, 0 < t ∧ T0 ≤ t ∧ IsUnit (schemeMatrix a b c d t⁻¹ M) := by
  let Pmat : Matrix (Fin (M + 1)) (Fin (M + 1)) (Polynomial ℝ) :=
    Polynomial.C (1 + c * d) • (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) (Polynomial ℝ)) -
      (Polynomial.C (d * a) * Polynomial.X ^ 2) •
        (BSpline.modifiedCubicDQM2 M).map Polynomial.C -
      (Polynomial.C (d * b) * Polynomial.X) •
        (BSpline.modifiedCubicDQM1 M).map Polynomial.C
  let p : Polynomial ℝ := Pmat.det
  have hdet_eval : ∀ s : ℝ, p.eval s = (Pmat.map (Polynomial.evalRingHom s)).det := fun s ↦ by
    change Polynomial.evalRingHom s Pmat.det = (Pmat.map (Polynomial.evalRingHom s)).det
    rw [RingHom.map_det]
    rfl
  have hp0 : p.eval 0 = (1 + c * d) ^ (M + 1) := by
    have hmap : Pmat.map (Polynomial.evalRingHom 0) =
        (1 + c * d) • (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [Pmat, Polynomial.evalRingHom, hij]
    rw [hdet_eval 0, hmap, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hp0
    have hs_pos : 0 < 1 + c * d := by nlinarith
    exact (pow_pos hs_pos (M + 1)).ne' hp0.symm
  let rootBound : ℝ := ∑ r ∈ p.roots.toFinset, |r|
  let t : ℝ := max (max 1 T0) (1 + rootBound)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) (le_max_left _ _))
  have ht_T0 : T0 ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
  have hmap_t : Pmat.map (Polynomial.evalRingHom t) = schemeMatrix a b c d t⁻¹ M := by
    ext i j
    by_cases hij : i = j <;>
      simp [Pmat, schemeMatrix_apply, spatialStiffOp_apply, hij, div_eq_mul_inv] <;> ring
  have hdet_ne : (schemeMatrix a b c d t⁻¹ M).det ≠ 0 := by
    rw [← hmap_t, ← hdet_eval t]
    intro hroot
    have hmem : t ∈ p.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr hroot)
    have hle_sum : |t| ≤ rootBound :=
      Finset.single_le_sum (fun r _ ↦ abs_nonneg r) hmem
    have hlt_t : rootBound < t := by
      have h1 : 1 + rootBound ≤ t := le_max_right _ _
      linarith
    linarith [le_abs_self t]
  exact ⟨t, ht_pos, ht_T0, (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet_ne)⟩

/-- **Counterexample to unconditioned $h$-independence and the small-$h$ remark in Section 3**:
for fixed $M \ge 7$, $c > 0$, $d > 0$, $b \ne 0$, and any candidate bound $C \in \mathbb{R}$,
there exists $h > 0$ such that $\mathbf{L}$ is invertible, the proof condition
$d\|\mathbf{P}\|_\infty < 1 + c d$ fails, and $\|\mathbf{L}^{-1}\|_\infty > C$. -/
theorem exists_small_h_refuting_uniform_inv_bound {M : ℕ} (hM : 7 ≤ M) {a b c d : ℝ}
    (hb : b ≠ 0) (hc : 0 < c) (hd : 0 < d) (C : ℝ) :
    ∃ h > 0, IsUnit (schemeMatrix a b c d h M) ∧
      1 + c * d ≤ d * ‖spatialStiffOp a b h M‖ ∧
      C < ‖(schemeMatrix a b c d h M)⁻¹‖ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < 1 + c * d := by nlinarith
  have hbd_pos : 0 < |b * d| := abs_pos.mpr (mul_ne_zero hb hd.ne')
  let K : ℝ := max (1 + c * d) (|C| * (1 + c * d) ^ 2 + 1)
  have hK_pos : 0 < K := by positivity
  obtain ⟨t, ht_pos, ht_ge, huL⟩ :=
    exists_large_inv_h_isUnit (M := M) a b c d hc hd ((M : ℝ) * K / |b * d|)
  let h : ℝ := t⁻¹
  have hh : 0 < h := inv_pos.mpr ht_pos
  have hK_le : K ≤ |b * d| / ((M : ℝ) * h) := by
    have h1 : (M : ℝ) * K ≤ t * |b * d| := (div_le_iff₀ hbd_pos).mp ht_ge
    have h2 : |b * d| / ((M : ℝ) * h) = t * |b * d| / (M : ℝ) := by
      dsimp [h]
      field_simp [hM_pos.ne', ht_pos.ne']
    rw [h2, le_div_iff₀ hM_pos]
    linarith
  refine ⟨h, hh, huL, ?_, ?_⟩
  · obtain ⟨hP_v, _⟩ := spatialStiffOp_linear_ramp hM a b hh
    have he0_norm : ‖fun _ : Fin (M + 1) ↦ (1 : ℝ)‖ = 1 := by
      rw [Pi.norm_def]
      norm_num [Finset.sup_const Finset.univ_nonempty]
    have hP_norm : |b| / ((M : ℝ) * h) ≤ ‖spatialStiffOp a b h M‖ := by
      have h1 : |b| / ((M : ℝ) * h) =
          ‖spatialStiffOp a b h M *ᵥ (fun i : Fin (M + 1) ↦ (i.1 : ℝ) / (M : ℝ))‖ := by
        rw [hP_v, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_div,
          abs_of_pos (mul_pos hM_pos hh)]
      calc |b| / ((M : ℝ) * h)
          = ‖spatialStiffOp a b h M *ᵥ (fun i : Fin (M + 1) ↦ (i.1 : ℝ) / (M : ℝ))‖ := h1
        _ ≤ ‖spatialStiffOp a b h M‖ * ‖fun i : Fin (M + 1) ↦ (i.1 : ℝ) / (M : ℝ)‖ :=
            Matrix.linfty_opNorm_mulVec _ _
        _ ≤ ‖spatialStiffOp a b h M‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_linear_ramp_le_one hM) (norm_nonneg _)
        _ = ‖spatialStiffOp a b h M‖ := mul_one _
    have hK_ge : 1 + c * d ≤ K := le_max_left _ _
    have hcalc : d * (|b| / ((M : ℝ) * h)) = |b * d| / ((M : ℝ) * h) := by
      rw [abs_mul, abs_of_pos hd]
      ring
    calc 1 + c * d ≤ K := hK_ge
      _ ≤ |b * d| / ((M : ℝ) * h) := hK_le
      _ = d * (|b| / ((M : ℝ) * h)) := hcalc.symm
      _ ≤ d * ‖spatialStiffOp a b h M‖ := mul_le_mul_of_nonneg_left hP_norm hd.le
  · have hlow := schemeMatrix_inv_norm_lower_bound_linear hM hh hs_pos.ne' huL
    have hK_ge2 : |C| * (1 + c * d) ^ 2 + 1 ≤ K := le_max_right _ _
    have hC_lt : C < K / (1 + c * d) ^ 2 := by
      have h1 : |C| < K / (1 + c * d) ^ 2 := by
        rw [lt_div_iff₀ (sq_pos_of_pos hs_pos)]
        linarith
      exact (le_abs_self C).trans_lt h1
    have hdiv_le : K / (1 + c * d) ^ 2 ≤ |b * d| / ((M : ℝ) * h * (1 + c * d) ^ 2) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right hK_le (sq_nonneg _)
    exact hC_lt.trans_le (hdiv_le.trans hlow)

/-- Concrete specialization of `exists_small_h_refuting_uniform_inv_bound` at Example 4.1
parameters ($M = 7$, $\alpha = 1/2$, $r = 1/20$, $\sigma = 1/4$, $\Delta\eta = 1$). -/
theorem ex1Params_small_h_refutes_uniform_inv_bound (C : ℝ) :
    let σ : ℝ := 1 / 4
    let r : ℝ := 1 / 20
    let a : ℝ := (1 / 2) * σ ^ 2
    let b : ℝ := r - a
    let c : ℝ := r
    let d : ℝ := schemeScale (1 / 2) 1
    ∃ h > 0, IsUnit (schemeMatrix a b c d h 7) ∧
      1 + c * d ≤ d * ‖spatialStiffOp a b h 7‖ ∧
      C < ‖(schemeMatrix a b c d h 7)⁻¹‖ := by
  dsimp only
  exact exists_small_h_refuting_uniform_inv_bound (le_rfl) (by norm_num) (by norm_num)
    (schemeScale_pos (by norm_num) zero_lt_one) C

/-! ### Non-Vacuity Witness Instantiating Theorem 3.1 -/

private lemma gamma_three_halves_le_one : Real.Gamma (3 / 2) ≤ 1 := by
  have hconv := Real.convexOn_Gamma.2 (by norm_num : (1 : ℝ) ∈ Ioi 0)
    (by norm_num : (2 : ℝ) ∈ Ioi 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [Real.Gamma_one, hG2] at hconv
  norm_num at hconv
  exact hconv

private lemma schemeScale_half_le_of_le_sq {dt B : ℝ} (hdt : 0 < dt) (hB : 0 ≤ B)
    (hsq : dt ≤ B ^ 2) :
    schemeScale (1 / 2) dt ≤ B := by
  rw [schemeScale_apply, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num]
  have hrpow : dt ^ (1 / 2 : ℝ) ≤ B := by
    calc dt ^ (1 / 2 : ℝ)
        ≤ (B ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hdt.le hsq (by norm_num)
      _ = ((B ^ (2 : ℕ)) ^ (1 / 2 : ℝ)) := by norm_cast
      _ = B := by
          rw [← Real.rpow_natCast B 2, ← Real.rpow_mul hB]
          norm_num
  calc dt ^ (1 / 2 : ℝ) * Real.Gamma (3 / 2)
      ≤ B * 1 := mul_le_mul hrpow gamma_three_halves_le_one
        (Real.Gamma_pos_of_pos (by norm_num)).le hB
    _ = B := mul_one B

/-- Concrete non-vacuity witness instantiating Theorem 3.1 (`schemeMatrix_uniform_inv_bound`) at
$M = 7$, $\alpha = 1/2$, $r = 1/20$, $\sigma = 1/4$, $a = \frac{1}{2}\sigma^2 = 1/32$,
$b = r - a = 3/160$, $c = r = 1/20$, $h = 1/7$, and $\Delta\eta = 10^{-6}$ (with $\theta = 3/4$,
yielding $\|\mathbf{L}^{-1}\|_\infty \le 4$). -/
theorem stability_nonvacuity_witness :
    let σ : ℝ := 1 / 4
    let r : ℝ := 1 / 20
    let a : ℝ := (1 / 2) * σ ^ 2
    let b : ℝ := r - a
    let c : ℝ := r
    let h : ℝ := 1 / 7
    let d : ℝ := schemeScale (1 / 2) (1 / 1000000)
    IsUnit (schemeMatrix a b c d h 7) ∧ ‖(schemeMatrix a b c d h 7)⁻¹‖ ≤ 4 := by
  dsimp only
  have hd_pos : 0 < schemeScale (1 / 2) (1 / 1000000) :=
    schemeScale_pos (by norm_num) (by norm_num)
  have hd_le : schemeScale (1 / 2) (1 / 1000000) ≤ 1 / 1000 :=
    schemeScale_half_le_of_le_sq (by norm_num) (by norm_num) (by norm_num)
  have hcond : schemeScale (1 / 2) (1 / 1000000) *
      ((|((1 / 2 : ℝ) * (1 / 4) ^ 2)| / (1 / 7 : ℝ) ^ 2) * BSpline.modifiedCubicWeightBound2 +
        (|(1 / 20 : ℝ) - (1 / 2) * (1 / 4) ^ 2| / (1 / 7 : ℝ)) *
          BSpline.modifiedCubicWeightBound1) ≤
      (3 / 4 : ℝ) * (1 + (1 / 20 : ℝ) * schemeScale (1 / 2) (1 / 1000000)) := by
    rw [BSpline.modifiedCubicWeightBound1_def, BSpline.modifiedCubicWeightBound2_def]
    have hcoeff_pos : 0 <
        (|((1 / 2 : ℝ) * (1 / 4) ^ 2)| / (1 / 7 : ℝ) ^ 2) * ((5322 / 259 : ℝ) ^ 2) +
          (|(1 / 20 : ℝ) - (1 / 2) * (1 / 4) ^ 2| / (1 / 7 : ℝ)) * (5322 / 259 : ℝ) := by
      norm_num
    have h1 : schemeScale (1 / 2) (1 / 1000000) *
        ((|((1 / 2 : ℝ) * (1 / 4) ^ 2)| / (1 / 7 : ℝ) ^ 2) * ((5322 / 259 : ℝ) ^ 2) +
          (|(1 / 20 : ℝ) - (1 / 2) * (1 / 4) ^ 2| / (1 / 7 : ℝ)) * (5322 / 259 : ℝ)) ≤
        (1 / 1000 : ℝ) *
          ((|((1 / 2 : ℝ) * (1 / 4) ^ 2)| / (1 / 7 : ℝ) ^ 2) * ((5322 / 259 : ℝ) ^ 2) +
            (|(1 / 20 : ℝ) - (1 / 2) * (1 / 4) ^ 2| / (1 / 7 : ℝ)) * (5322 / 259 : ℝ)) :=
      mul_le_mul_of_nonneg_right hd_le hcoeff_pos.le
    have h2 : (1 / 1000 : ℝ) *
        ((|((1 / 2 : ℝ) * (1 / 4) ^ 2)| / (1 / 7 : ℝ) ^ 2) * ((5322 / 259 : ℝ) ^ 2) +
          (|(1 / 20 : ℝ) - (1 / 2) * (1 / 4) ^ 2| / (1 / 7 : ℝ)) * (5322 / 259 : ℝ)) ≤
        (3 / 4 : ℝ) * (1 + (1 / 20 : ℝ) * 0) := by
      norm_num
    have h3 : (3 / 4 : ℝ) * (1 + (1 / 20 : ℝ) * 0) ≤
        (3 / 4 : ℝ) * (1 + (1 / 20 : ℝ) * schemeScale (1 / 2) (1 / 1000000)) := by
      linarith
    exact h1.trans (h2.trans h3)
  have hthm := schemeMatrix_uniform_inv_bound (M := 7) (le_rfl) (a := (1 / 2) * (1 / 4) ^ 2)
    (b := 1 / 20 - (1 / 2) * (1 / 4) ^ 2) (c := 1 / 20)
    (d := schemeScale (1 / 2) (1 / 1000000)) (h := 1 / 7) (θ := 3 / 4)
    (by norm_num) (by norm_num) hd_pos (by norm_num) (by norm_num) hcond
  refine ⟨hthm.1, hthm.2.trans_eq (by norm_num)⟩

end Papers.arxiv_2508_06780
