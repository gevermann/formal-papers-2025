module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, Ba Khiet Le, "New General
   Fixed-Point Approach to Compute the Resolvent of Composite Operators", arXiv:2502.01664v1,
   https://arxiv.org/abs/2502.01664v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2502_01664.CompositeResolvent

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Applications (Examples 1 and 2) and Domain-Qualification Counterexample

Formalization of Example 1 (`Adly-Le_2025.tex:640-719`), Example 2
(`Adly-Le_2025.tex:745-765`), and the counterexample documented in
`README.md#formalization-notes`:
- Example 1: the $5 \times 5$ matrix $C$, exact Gram matrix $C C^T$, target vector
  $y = (2, 4, -5, 3, 9)$, closed-form coordinatewise soft-thresholding resolvent
  $J_{(1/\mu)\partial \|\cdot\|_1}(x)_i = \max(|x_i| - 1/\mu, 0)\,\mathrm{sign}(x_i)$, and
  rigorous proof that $\lambda = 1, \mu = 10^{-2}$ violates $\|I - \lambda\mu C C^T\| \le 1$
  whereas $\lambda = 0.01, \mu = 0.1$ satisfies $\lambda\mu \in (0, 2/\|C\|^2)$.
- Example 2: set-valued Lur'e dynamical system
  $\dot{x}(t) = -f(x(t)) + B \lambda(t)$, $y(t) = C x(t)$, $\lambda(t) \in -\mathcal{M}(y(t))$
  with coercive $P \succ 0$ satisfying $P B = C^*$, equivalence of the equilibrium condition
  $0 \in f(x^*) + B \mathcal{M}(C x^*)$ with $0 \in P f(x^*) + C^* \mathcal{M}(C x^*)$,
  characterization via the composite resolvent
  $J_{\lambda C^* \mathcal{M} C}$, and a concrete non-degenerate Lur'e system inhabitant with a
  nonzero equilibrium witness (`example2LureSystem`).
- Counterexample (`README.md#formalization-notes`): $H_1 = \mathbb{R}$, $H_2 = \mathbb{R}^2$,
  $C(x) = (x, 0)$, and
  $\mathcal{M} = N_{\mathbb{R} \times \{1\}}$, showing that without range/qualification
  $y \in \mathrm{rge}(I + \lambda C^* \mathcal{M} C)$, $(I + \lambda C^* \mathcal{M} C)^{-1}(y)$
  and $\mathrm{Fix}(\mathcal{N})$ can be empty while Algorithm 1 iterates diverge in norm.

## Main declarations

- `Papers.arxiv_2502_01664.ex1Matrix`, `Papers.arxiv_2502_01664.ex1GramMatrix`,
  `Papers.arxiv_2502_01664.ex1Matrix_mul_transpose`,
  `Papers.arxiv_2502_01664.ex1Op`, `Papers.arxiv_2502_01664.ex1Target`,
  `Papers.arxiv_2502_01664.l1Norm5`, `Papers.arxiv_2502_01664.softThreshold5`,
  `Papers.arxiv_2502_01664.resolvent_subdifferential_l1Norm5_eq_softThreshold5`,
  `Papers.arxiv_2502_01664.one_lt_norm_ex1_single_param`,
  `Papers.arxiv_2502_01664.ex1_two_param_mem_Ioo`
- `Papers.arxiv_2502_01664.LureSystem`,
  `Papers.arxiv_2502_01664.LureSystem.isEquilibrium_iff_compAdjoint`,
  `Papers.arxiv_2502_01664.LureSystem.isEquilibrium_iff_mem_setResolvent`,
  `Papers.arxiv_2502_01664.LureSystem.resolvent_eq_of_isEquilibrium`,
  `Papers.arxiv_2502_01664.example2XStar`,
  `Papers.arxiv_2502_01664.example2LureSystem`,
  `Papers.arxiv_2502_01664.example2LureSystem_isEquilibrium`,
  `Papers.arxiv_2502_01664.example2LureSystem_resolvent_eq`
- `Papers.arxiv_2502_01664.errataC`, `Papers.arxiv_2502_01664.errataSet`,
  `Papers.arxiv_2502_01664.errataM`,
  `Papers.arxiv_2502_01664.errata_setResolvent_eq_empty`,
  `Papers.arxiv_2502_01664.errata_fixedPoints_yosidaFixedPointOp_eq_empty`,
  `Papers.arxiv_2502_01664.errata_algorithm1_iterate_eq`

## Source correspondence

- `Adly-Le_2025.tex:640-719` (Example 1): `ex1Matrix`, `ex1GramMatrix`,
  `ex1Matrix_mul_transpose`, `ex1Op`, `ex1Target`, `l1Norm5`, `softThreshold5`,
  `resolvent_subdifferential_l1Norm5_eq_softThreshold5`, `one_lt_norm_ex1_single_param`,
  `ex1_two_param_mem_Ioo`.
- `Adly-Le_2025.tex:745-765` (Example 2): `LureSystem`,
  `LureSystem.isEquilibrium_iff_compAdjoint`, `LureSystem.isEquilibrium_iff_mem_setResolvent`,
  `LureSystem.resolvent_eq_of_isEquilibrium`, `example2XStar`, `example2LureSystem`,
  `example2LureSystem_isEquilibrium`, `example2LureSystem_resolvent_eq`.

## Notes

- `errataC`, `errataSet`, `errataM`, `errata_setResolvent_eq_empty`,
  `errata_fixedPoints_yosidaFixedPointOp_eq_empty`, `errata_algorithm1_iterate_eq`
  witness the necessity of the qualification/range condition
  $y \in \mathrm{rge}(I + \lambda C^* \mathcal{M} C)$ in Theorems 5 and 6;
  see `README.md#formalization-notes`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal Matrix

namespace Papers.arxiv_2502_01664

/-! ### Example 1: Five-Dimensional $\ell_1$-Regularized Composite Resolvent -/

section Example1

/-- Coefficient table of the $5 \times 5$ matrix $C$ (Example 1). -/
def ex1Coeff : Fin 5 → Fin 5 → ℝ
  | 0, 0 => 1 | 0, 1 => 3 | 0, 2 => 7 | 0, 3 => 0 | 0, 4 => 8
  | 1, 0 => 2 | 1, 1 => 4 | 1, 2 => 5 | 1, 3 => 8 | 1, 4 => 7
  | 2, 0 => 7 | 2, 1 => 9 | 2, 2 => 6 | 2, 3 => 0 | 2, 4 => 1
  | 3, 0 => 2 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 4 | 3, 4 => 7
  | 4, 0 => 2 | 4, 1 => 5 | 4, 2 => 8 | 4, 3 => 3 | 4, 4 => 8

/-- The $5 \times 5$ matrix $C$ (Example 1, `Adly-Le_2025.tex:643-650`). -/
def ex1Matrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ex1Coeff

/-- Exact Gram matrix $C C^T$ (`Adly-Le_2025.tex:653-660`). -/
def ex1GramCoeff : Fin 5 → Fin 5 → ℝ
  | 0, 0 => 123 | 0, 1 => 105 | 0, 2 => 84  | 0, 3 => 65 | 0, 4 => 137
  | 1, 0 => 105 | 1, 1 => 158 | 1, 2 => 87  | 1, 3 => 90 | 1, 4 => 144
  | 2, 0 => 84  | 2, 1 => 87  | 2, 2 => 167 | 2, 3 => 27 | 2, 4 => 115
  | 3, 0 => 65  | 3, 1 => 90  | 3, 2 => 27  | 3, 3 => 70 | 3, 4 => 80
  | 4, 0 => 137 | 4, 1 => 144 | 4, 2 => 115 | 4, 3 => 80 | 4, 4 => 166

/-- Exact Gram matrix $C C^T$ as a `Matrix (Fin 5) (Fin 5) ℝ`. -/
def ex1GramMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ex1GramCoeff

/-- Verification of $C C^T$ (`Adly-Le_2025.tex:653-660`). -/
theorem ex1Matrix_mul_transpose : ex1Matrix * ex1Matrixᵀ = ex1GramMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [ex1Matrix, ex1GramMatrix, ex1Coeff, ex1GramCoeff, Matrix.mul_apply, Fin.sum_univ_five]
      norm_num

/-- Continuous linear operator $C : \mathbb{R}^5 \to_L \mathbb{R}^5$ induced by `ex1Matrix`. -/
noncomputable def ex1Op :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 5 ↦ ∑ j : Fin 5, ex1Coeff i j * x j
      map_add' := fun x y ↦ by
        ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext i; simp [Finset.mul_sum, mul_left_comm] }

@[simp]
theorem ex1Op_apply (x : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    ex1Op x i = ∑ j : Fin 5, ex1Coeff i j * x j := by
  simp [ex1Op]

private theorem ex1Op_adjoint_apply (y : EuclideanSpace ℝ (Fin 5)) (j : Fin 5) :
    ex1Op.adjoint y j = ∑ i : Fin 5, ex1Coeff i j * y i := by
  let ej : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 fun k : Fin 5 ↦ if k = j then 1 else 0
  have hinner : ⟪ex1Op.adjoint y, ej⟫_ℝ = ⟪y, ex1Op ej⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left ex1Op ej y
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_five, Fin.sum_univ_five] at hinner
  fin_cases j <;>
    · dsimp only [ej] at hinner
      simp [RCLike.inner_apply, conj_trivial, ex1Op_apply, Fin.sum_univ_five] at hinner ⊢
      linarith

/-- Target vector $y = (2, 4, -5, 3, 9) \in \mathbb{R}^5$ (Example 1). -/
noncomputable def ex1Target : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![2, 4, -5, 3, 9]

/-- The $\ell_1$-norm functional $x \mapsto \sum_{i=1}^5 |x_i|$ on $\mathbb{R}^5$ valued in
`EReal`. -/
def l1Norm5 (x : EuclideanSpace ℝ (Fin 5)) : EReal :=
  ((∑ i : Fin 5, |x i| : ℝ) : EReal)

/-- Coordinatewise soft-thresholding operator
$S_\gamma(x)_i = \max(|x_i| - \gamma, 0)\,\mathrm{sign}(x_i)$ on $\mathbb{R}^5$
(`Adly-Le_2025.tex:664`). -/
noncomputable def softThreshold5 (gamma : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun i : Fin 5 ↦
    max (|x i| - gamma) 0 * (if x i < 0 then -1 else if 0 < x i then 1 else 0)

@[simp]
theorem softThreshold5_apply (gamma : ℝ) (x : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    softThreshold5 gamma x i =
      max (|x i| - gamma) 0 * (if x i < 0 then -1 else if 0 < x i then 1 else 0) := by
  simp [softThreshold5]

private lemma scalar_softThreshold_subdiff {gamma : ℝ} (hgamma : 0 < gamma) (t z : ℝ) :
    gamma⁻¹ * (t - max (|t| - gamma) 0 * (if t < 0 then -1 else if 0 < t then 1 else 0)) *
        (z - max (|t| - gamma) 0 * (if t < 0 then -1 else if 0 < t then 1 else 0)) ≤
      |z| - |max (|t| - gamma) 0 * (if t < 0 then -1 else if 0 < t then 1 else 0)| := by
  by_cases hle : |t| ≤ gamma
  · have hmax : max (|t| - gamma) 0 = 0 := max_eq_right (sub_nonpos.mpr hle)
    rw [hmax, zero_mul, sub_zero, sub_zero, abs_zero, sub_zero]
    have habs_g : |gamma⁻¹ * t| ≤ 1 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hgamma), inv_mul_le_iff₀ hgamma, mul_one]
      exact hle
    calc gamma⁻¹ * t * z ≤ |gamma⁻¹ * t * z| := le_abs_self _
      _ = |gamma⁻¹ * t| * |z| := abs_mul _ _
      _ ≤ 1 * |z| := mul_le_mul_of_nonneg_right habs_g (abs_nonneg z)
      _ = |z| := one_mul _
  · push Not at hle
    have hmax : max (|t| - gamma) 0 = |t| - gamma := max_eq_left (sub_nonneg.mpr hle.le)
    rw [hmax]
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have hsgn : (if t < 0 then (-1 : ℝ) else if 0 < t then 1 else 0) = -1 := by
        simp [ht_neg]
      have habs_t : |t| = -t := abs_of_neg ht_neg
      rw [hsgn, habs_t]
      have hp_neg : (-t - gamma) * (-1) < 0 := by linarith
      rw [abs_of_neg hp_neg]
      have hcoeff : gamma⁻¹ * (t - (-t - gamma) * (-1)) = -1 := by
        have heq : t - (-t - gamma) * (-1) = -gamma := by ring
        rw [heq, mul_neg, inv_mul_cancel₀ hgamma.ne']
      rw [hcoeff]
      have hz_ge : -z ≤ |z| := neg_le_abs z
      linarith
    · simp at hle
      linarith
    · have hsgn : (if t < 0 then (-1 : ℝ) else if 0 < t then 1 else 0) = 1 := by
        simp [lt_asymm ht_pos, ht_pos]
      have habs_t : |t| = t := abs_of_pos ht_pos
      rw [hsgn, habs_t, mul_one]
      have hp_pos : 0 < t - gamma := by linarith
      rw [abs_of_pos hp_pos]
      have hcoeff : gamma⁻¹ * (t - (t - gamma)) = 1 := by
        have heq : t - (t - gamma) = gamma := by ring
        rw [heq, inv_mul_cancel₀ hgamma.ne']
      rw [hcoeff, one_mul]
      have hz_le : z ≤ |z| := le_abs_self z
      linarith

/-- **Soft-Thresholding Resolvent Formula** (Example 1, `Adly-Le_2025.tex:664`): for
$\gamma > 0$, the resolvent $J_{\gamma \partial \|\cdot\|_1}$ on $\mathbb{R}^5$ equals
`softThreshold5 gamma`. -/
theorem resolvent_subdifferential_l1Norm5_eq_softThreshold5 {gamma : ℝ} (hgamma : 0 < gamma)
    (x : EuclideanSpace ℝ (Fin 5)) :
    MonotoneOperator.resolvent
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 5))) l1Norm5) gamma x =
      softThreshold5 gamma x := by
  set M := TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 5))) l1Norm5
  set p := softThreshold5 gamma x
  have hp_mem : gamma⁻¹ • (x - p) ∈ M p := by
    change gamma⁻¹ • (x - p) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 5)))
        (fun z : EuclideanSpace ℝ (Fin 5) ↦ ((∑ i : Fin 5, |z i| : ℝ) : EReal)) p
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [innerₗ_apply_apply, PiLp.inner_apply, Fin.sum_univ_five, Fin.sum_univ_five,
      Fin.sum_univ_five]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have h0 := scalar_softThreshold_subdiff hgamma (x 0) (z 0)
    have h1 := scalar_softThreshold_subdiff hgamma (x 1) (z 1)
    have h2 := scalar_softThreshold_subdiff hgamma (x 2) (z 2)
    have h3 := scalar_softThreshold_subdiff hgamma (x 3) (z 3)
    have h4 := scalar_softThreshold_subdiff hgamma (x 4) (z 4)
    simp only [p, softThreshold5_apply]
    linarith
  have hmono : MonotoneOperator.IsSetMonotone M :=
    MonotoneOperator.isSetMonotone_subdifferential l1Norm5
  have hsub : (MonotoneOperator.setResolvent M gamma x).Subsingleton := by
    intro a ha b hb
    rw [MonotoneOperator.mem_setResolvent_iff_mem hgamma.ne'] at ha hb
    have hm := hmono ha hb
    rw [← smul_sub, real_inner_smul_right] at hm
    have hnn := nonneg_of_mul_nonneg_right hm (inv_pos.mpr hgamma)
    have hdiff : (x - a) - (x - b) = -(a - b) := by abel
    rw [hdiff, inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at hnn
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hnn (sq_nonneg _))))
  have hex : ∃ w, ∃ u ∈ M w, w + gamma • u = x :=
    ⟨p, gamma⁻¹ • (x - p), hp_mem, by rw [smul_inv_smul₀ hgamma.ne', add_sub_cancel]⟩
  have hres_mem : MonotoneOperator.resolvent M gamma x ∈ MonotoneOperator.setResolvent M gamma x :=
    MonotoneOperator.mem_setResolvent_iff.mpr (MonotoneOperator.resolvent_spec_of_exists hex)
  have hp_res : p ∈ MonotoneOperator.setResolvent M gamma x :=
    (MonotoneOperator.mem_setResolvent_iff_mem hgamma.ne').mpr hp_mem
  exact hsub hres_mem hp_res

/-- **Single-Parameter Instability** (Example 1, `Adly-Le_2025.tex:668-679`): for $\lambda = 1$
and $\mu = 10^{-2}$, the operator norm $\|I - \lambda\mu C C^T\| > 1$, so the nonexpansiveness
condition $\|I - \lambda\mu C C^T\| \le 1$ fails. -/
theorem one_lt_norm_ex1_single_param :
    1 < ‖(1 : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5)) -
      ((1 : ℝ) * (10 : ℝ)⁻¹ ^ 2) • (ex1Op.comp ex1Op.adjoint)‖ := by
  let e₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1, 0, 0, 0, 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_five]
    simp [e₀]
  let T := (1 : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5)) -
    ((1 : ℝ) * (10 : ℝ)⁻¹ ^ 2) • (ex1Op.comp ex1Op.adjoint)
  have hTe₀_4 : T e₀ 4 = -(137 / 100 : ℝ) := by
    simp only [T, sub_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.comp_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ex1Op_apply, ex1Op_adjoint_apply,
      Fin.sum_univ_five]
    simp [e₀, ex1Coeff]
    norm_num
  have hTe₀_gt : 1 < ‖T e₀‖ := by
    have hcoord : |T e₀ 4| ≤ ‖T e₀‖ := PiLp.norm_apply_le (T e₀) 4
    rw [hTe₀_4, abs_of_neg (by norm_num)] at hcoord
    linarith
  have hle : ‖T e₀‖ ≤ ‖T‖ * ‖e₀‖ := T.le_opNorm e₀
  rw [he₀_norm, mul_one] at hle
  exact hTe₀_gt.trans_le hle

/-- **Two-Parameter Stability** (Example 1, `Adly-Le_2025.tex:693-717`): with $\lambda = 0.01$
and $\mu = 0.1$, the product $\lambda \mu = 10^{-3}$ satisfies $\lambda \mu \in (0, 2 / \|C\|^2)$.
-/
theorem ex1_two_param_mem_Ioo :
    ((1 / 100 : ℝ) * (1 / 10 : ℝ)) ∈ Set.Ioo 0 (2 / ‖ex1Op‖ ^ 2) := by
  have hex1_ne : ex1Op ≠ 0 := by
    intro h0
    let e₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1, 0, 0, 0, 0]
    have hval : ex1Op e₀ 0 = 1 := by
      simp [ex1Op_apply, Fin.sum_univ_five, e₀, ex1Coeff]
    have hzero : ex1Op e₀ 0 = 0 := by rw [h0]; simp
    linarith
  have hC_pos : 0 < ‖ex1Op‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hex1_ne)
  have hnorm_sq : ‖ex1Op‖ ^ 2 ≤ 684 := by
    have hbound : ‖ex1Op‖ ≤ Real.sqrt 684 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 684) fun x ↦ ?_
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 684) (norm_nonneg x)),
        mul_pow, Real.sq_sqrt (by norm_num)]
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_five, Fin.sum_univ_five]
      simp only [ex1Op_apply, Fin.sum_univ_five, ex1Coeff]
      nlinarith [sq_nonneg (3 * x 0 - x 1), sq_nonneg (7 * x 0 - x 2), sq_nonneg (8 * x 0 - x 4),
        sq_nonneg (7 * x 1 - 3 * x 2), sq_nonneg (8 * x 1 - 3 * x 4),
        sq_nonneg (8 * x 2 - 7 * x 4), sq_nonneg (4 * x 0 - 2 * x 1),
        sq_nonneg (5 * x 0 - 2 * x 2), sq_nonneg (8 * x 0 - 2 * x 3),
        sq_nonneg (7 * x 0 - 2 * x 4), sq_nonneg (5 * x 1 - 4 * x 2),
        sq_nonneg (8 * x 1 - 4 * x 3), sq_nonneg (7 * x 1 - 4 * x 4),
        sq_nonneg (8 * x 2 - 5 * x 3), sq_nonneg (7 * x 2 - 5 * x 4),
        sq_nonneg (7 * x 3 - 8 * x 4), sq_nonneg (9 * x 0 - 7 * x 1),
        sq_nonneg (6 * x 0 - 7 * x 2), sq_nonneg (x 0 - 7 * x 4),
        sq_nonneg (6 * x 1 - 9 * x 2), sq_nonneg (x 1 - 9 * x 4),
        sq_nonneg (x 2 - 6 * x 4), sq_nonneg (x 0 - 2 * x 2),
        sq_nonneg (4 * x 0 - 2 * x 3), sq_nonneg (7 * x 0 - 2 * x 4),
        sq_nonneg (4 * x 2 - x 3), sq_nonneg (7 * x 2 - x 4),
        sq_nonneg (7 * x 3 - 4 * x 4), sq_nonneg (5 * x 0 - 2 * x 1),
        sq_nonneg (8 * x 0 - 2 * x 2), sq_nonneg (3 * x 0 - 2 * x 3),
        sq_nonneg (8 * x 0 - 2 * x 4), sq_nonneg (8 * x 1 - 5 * x 2),
        sq_nonneg (3 * x 1 - 5 * x 3), sq_nonneg (8 * x 1 - 5 * x 4),
        sq_nonneg (3 * x 2 - 8 * x 3), sq_nonneg (8 * x 2 - 8 * x 4),
        sq_nonneg (8 * x 3 - 3 * x 4)]
    calc ‖ex1Op‖ ^ 2 ≤ (Real.sqrt 684) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
      _ = 684 := Real.sq_sqrt (by norm_num)
  refine ⟨by norm_num, (lt_div_iff₀ hC_pos).mpr ?_⟩
  nlinarith

end Example1

/-! ### Example 2: Set-Valued Lur'e Dynamical Systems -/

section Example2

/-- Set-valued Lur'e dynamical system (Example 2, `Adly-Le_2025.tex:746-765`):
$\dot{x}(t) = -f(x(t)) + B \lambda(t)$, $y(t) = C x(t)$, $\lambda(t) \in -\mathcal{M}(y(t))$,
where $P \succ 0$ is coercive with $P B = C^*$ and $\mathcal{M}$ is maximally monotone. -/
structure LureSystem (H₁ H₂ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] where
  /-- State drift vector field $f : H_1 \to H_1$. -/
  f : H₁ → H₁
  /-- Input operator $B : H_2 \to_L H_1$. -/
  B : H₂ →L[ℝ] H₁
  /-- Output operator $C : H_1 \to_L H_2$. -/
  C : H₁ →L[ℝ] H₂
  /-- Positive definite storage/Lyapunov operator $P : H_1 \to_L H_1$ satisfying $P B = C^*$. -/
  P : H₁ →L[ℝ] H₁
  /-- Coercivity ($P \succ 0$) of $P$. -/
  hP : IsCoerciveCLM P
  /-- Structural passivity identity $P B = C^*$. -/
  hPB : P.comp B = C.adjoint
  /-- Set-valued feedback nonlinearity $\mathcal{M} : H_2 \to \mathcal{P}(H_2)$. -/
  M : H₂ → Set H₂
  /-- Maximal monotonicity of $\mathcal{M}$. -/
  hM : MonotoneOperator.IsMaximalMonotone M

/-- Equilibrium predicate $0 \in f(x^*) + B \mathcal{M}(C x^*)$ for a Lur'e system (Example 2). -/
def LureSystem.IsEquilibrium {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (sys : LureSystem H₁ H₂) (xStar : H₁) : Prop :=
  (0 : H₁) ∈ MonotoneOperator.opAdd (MonotoneOperator.ofFun sys.f)
    (fun x ↦ sys.B '' sys.M (sys.C x)) xStar

/-- **Equilibrium Equivalence for Lur'e Systems** (Example 2, `Adly-Le_2025.tex:762`):
$0 \in f(x^*) + B \mathcal{M}(C x^*) \iff 0 \in P f(x^*) + C^* \mathcal{M}(C x^*)$. -/
theorem LureSystem.isEquilibrium_iff_compAdjoint {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (sys : LureSystem H₁ H₂) (xStar : H₁) :
    sys.IsEquilibrium xStar ↔
      (0 : H₁) ∈ MonotoneOperator.opAdd (MonotoneOperator.ofFun (fun x ↦ sys.P (sys.f x)))
        (compAdjointOp sys.C sys.M) xStar := by
  simp only [LureSystem.IsEquilibrium, MonotoneOperator.mem_opAdd_iff,
    MonotoneOperator.mem_ofFun_iff, Set.mem_image, mem_compAdjointOp_iff]
  constructor
  · rintro ⟨_, rfl, _, ⟨v, hv, rfl⟩, heq⟩
    refine ⟨sys.P (sys.f xStar), rfl, sys.C.adjoint v, ⟨v, hv, rfl⟩, ?_⟩
    have hP0 := congrArg sys.P heq
    rw [map_add, map_zero] at hP0
    have hPBv : sys.P (sys.B v) = sys.C.adjoint v := by
      simpa only [ContinuousLinearMap.comp_apply] using
        congrArg (fun L : H₂ →L[ℝ] H₁ ↦ L v) sys.hPB
    rwa [hPBv] at hP0
  · rintro ⟨_, rfl, _, ⟨v, hv, rfl⟩, heq⟩
    refine ⟨sys.f xStar, rfl, sys.B v, ⟨v, hv, rfl⟩, ?_⟩
    have hPBv : sys.P (sys.B v) = sys.C.adjoint v := by
      simpa only [ContinuousLinearMap.comp_apply] using
        congrArg (fun L : H₂ →L[ℝ] H₁ ↦ L v) sys.hPB
    rw [← hPBv, ← map_add] at heq
    exact sys.hP.bijective.1 (heq.trans (map_zero sys.P).symm)

/-- **Composite-Resolvent Fixed-Point Characterization for Lur'e Systems** (Example 2): for
any $\lambda > 0$, $x^*$ is an equilibrium of `sys` if and only if
$x^* \in J_{\lambda C^* \mathcal{M} C}(x^* - \lambda P f(x^*))$. -/
theorem LureSystem.isEquilibrium_iff_mem_setResolvent {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (sys : LureSystem H₁ H₂) {lam : ℝ} (hlam : 0 < lam) (xStar : H₁) :
    sys.IsEquilibrium xStar ↔
      xStar ∈ MonotoneOperator.setResolvent (compAdjointOp sys.C sys.M) lam
        (xStar - lam • sys.P (sys.f xStar)) := by
  rw [sys.isEquilibrium_iff_compAdjoint, MonotoneOperator.mem_opAdd_iff,
    MonotoneOperator.mem_setResolvent_iff]
  simp only [MonotoneOperator.mem_ofFun_iff]
  constructor
  · rintro ⟨_, rfl, u, hu, heq⟩
    refine ⟨u, hu, ?_⟩
    have h1 : xStar + lam • (sys.P (sys.f xStar) + u) = xStar + lam • 0 :=
      congrArg (fun z ↦ xStar + lam • z) heq
    rw [smul_zero, add_zero, smul_add] at h1
    calc xStar + lam • u
        = (xStar + lam • sys.P (sys.f xStar) + lam • u) - lam • sys.P (sys.f xStar) := by abel
      _ = xStar - lam • sys.P (sys.f xStar) := by rw [add_assoc xStar, h1]
  · rintro ⟨u, hu, heq⟩
    refine ⟨sys.P (sys.f xStar), rfl, u, hu, ?_⟩
    have h1 : lam • (sys.P (sys.f xStar) + u) = 0 := by
      rw [smul_add]
      have h2 : (xStar + lam • u) + lam • sys.P (sys.f xStar) =
          (xStar - lam • sys.P (sys.f xStar)) + lam • sys.P (sys.f xStar) :=
        congrArg (· + lam • sys.P (sys.f xStar)) heq
      rw [sub_add_cancel] at h2
      calc lam • sys.P (sys.f xStar) + lam • u
          = ((xStar + lam • u) + lam • sys.P (sys.f xStar)) - xStar := by abel
        _ = xStar - xStar := by rw [h2]
        _ = 0 := sub_self xStar
    exact (smul_eq_zero.mp h1).resolve_left hlam.ne'

/-- **Resolvent Fixed-Point Equation for Lur'e Systems** (Example 2): every equilibrium $x^*$
of `sys` satisfies $J_{\lambda C^* \mathcal{M} C}(x^* - \lambda P f(x^*)) = x^*$ for all
$\lambda > 0$. -/
theorem LureSystem.resolvent_eq_of_isEquilibrium {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (sys : LureSystem H₁ H₂) {lam : ℝ} (hlam : 0 < lam) {xStar : H₁}
    (heq : sys.IsEquilibrium xStar) :
    MonotoneOperator.resolvent (compAdjointOp sys.C sys.M) lam
        (xStar - lam • sys.P (sys.f xStar)) = xStar :=
  resolvent_compAdjointOp_eq_of_mem sys.C sys.hM.isSetMonotone hlam
    ((sys.isEquilibrium_iff_mem_setResolvent hlam xStar).mp heq)

private noncomputable def example2B :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then u 0 / 2 else -u 0 / 2
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c u ↦ by
        ext i
        fin_cases i <;> simp <;> ring }

private noncomputable def example2P :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x 0 - x 1 else x 0 + x 1
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i <;> simp <;> ring }

private theorem isCoerciveCLM_example2P : IsCoerciveCLM example2P := by
  refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
  rw [one_mul, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  have h0 : example2P x 0 = x 0 - x 1 := by simp [example2P]
  have h1 : example2P x 1 = x 0 + x 1 := by simp [example2P]
  simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, h0, h1]
  exact le_of_eq (by ring)

private noncomputable def example2C :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x 0
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }

private theorem example2P_comp_B_eq_adjoint :
    example2P.comp example2B = example2C.adjoint := by
  apply ContinuousLinearMap.ext
  intro u
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_one]
  simp [RCLike.inner_apply, conj_trivial, example2P, example2B, example2C]
  ring

/-- Nonzero equilibrium state $x^* = (0, 1) \in \mathbb{R}^2$ for `example2LureSystem`. -/
noncomputable def example2XStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(0 : ℝ), 1]

/-- Concrete non-degenerate Lur'e system on $H_1 = \mathbb{R}^2$, $H_2 = \mathbb{R}^1$ with
non-symmetric coercive $P(x_0, x_1) = (x_0 - x_1, x_0 + x_1)$, $C(x_0, x_1) = x_0$,
$B(u_0) = (u_0 / 2, -u_0 / 2)$, $\mathcal{M} = N_{\{0\}}$, and nonzero equilibrium
$x^* = (0, 1)$. -/
noncomputable def example2LureSystem :
    LureSystem (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)) where
  f := fun x ↦ x - example2XStar
  B := example2B
  C := example2C
  P := example2P
  hP := isCoerciveCLM_example2P
  hPB := example2P_comp_B_eq_adjoint
  M := VariationalAnalysis.convexNormalCone ({0} : Set (EuclideanSpace ℝ (Fin 1)))
  hM := MonotoneOperator.isMaximalMonotone_convexNormalCone
    (C := ({0} : Set (EuclideanSpace ℝ (Fin 1))))
    (Set.singleton_nonempty 0) isClosed_singleton (convex_singleton 0)

/-- The nonzero state $x^* = (0, 1)$ is an equilibrium of `example2LureSystem`. -/
theorem example2LureSystem_isEquilibrium :
    example2LureSystem.IsEquilibrium example2XStar := by
  rw [LureSystem.IsEquilibrium, MonotoneOperator.mem_opAdd_iff]
  refine ⟨0, ?_, 0, ?_, add_zero 0⟩
  · simp [MonotoneOperator.mem_ofFun_iff, example2LureSystem]
  · refine ⟨0, ?_, map_zero _⟩
    have hC0 : example2LureSystem.C example2XStar ∈ ({0} : Set (EuclideanSpace ℝ (Fin 1))) := by
      ext i
      fin_cases i
      simp [example2LureSystem, example2C, example2XStar]
    exact VariationalAnalysis.zero_mem_convexNormalCone hC0

/-- Composite-resolvent fixed-point verification on `example2LureSystem` at $\lambda = 1$ and
$x^* = (0, 1)$. -/
theorem example2LureSystem_resolvent_eq :
    MonotoneOperator.resolvent
        (compAdjointOp example2LureSystem.C example2LureSystem.M) 1
        (example2XStar - (1 : ℝ) • example2LureSystem.P (example2LureSystem.f example2XStar)) =
      example2XStar :=
  example2LureSystem.resolvent_eq_of_isEquilibrium zero_lt_one example2LureSystem_isEquilibrium

end Example2

/-! ### Domain-Qualification Counterexample (`README.md#formalization-notes`) -/

section ErrataCounterexample

/-- Linear embedding $C : \mathbb{R} \to_L \mathbb{R}^2$, $x \mapsto (x, 0)$. -/
noncomputable def errataC : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x else 0
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

@[simp]
theorem errataC_apply_zero (x : ℝ) : errataC x 0 = x := by
  simp [errataC]

@[simp]
theorem errataC_apply_one (x : ℝ) : errataC x 1 = 0 := by
  simp [errataC]

@[simp]
theorem errataC_adjoint_apply (z : EuclideanSpace ℝ (Fin 2)) :
    errataC.adjoint z = z 0 := by
  have hinner : ⟪errataC.adjoint z, (1 : ℝ)⟫_ℝ = ⟪z, errataC 1⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left errataC 1 z
  rw [PiLp.inner_apply, Fin.sum_univ_two] at hinner
  simpa [RCLike.inner_apply, conj_trivial] using hinner

/-- Closed convex horizontal line $K := \mathbb{R} \times \{1\} \subset \mathbb{R}^2$, disjoint
from $\mathrm{rge}(C) = \mathbb{R} \times \{0\}$. -/
def errataSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z : EuclideanSpace ℝ (Fin 2) | z 1 = 1}

/-- Normal cone $\mathcal{M} := N_K$ on $\mathbb{R}^2$, which is maximally monotone. -/
noncomputable def errataM : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
  VariationalAnalysis.convexNormalCone errataSet

/-- `errataM` is maximally monotone on $\mathbb{R}^2$. -/
theorem isMaximalMonotone_errataM : MonotoneOperator.IsMaximalMonotone errataM := by
  refine MonotoneOperator.isMaximalMonotone_convexNormalCone (C := errataSet) ?_ ?_ ?_
  · exact ⟨WithLp.toLp 2 ![0, 1], by simp [errataSet]⟩
  · exact isClosed_eq ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)) continuous_const
  · intro x hx y hy a b ha hb hab
    change a * x 1 + b * y 1 = 1
    have hx1 : x 1 = 1 := hx
    have hy1 : y 1 = 1 := hy
    rw [hx1, hy1]
    linarith

/-- For every $x \in \mathbb{R}$, $C(x) \notin K = \mathrm{dom}(\mathcal{M})$, so
$(C^* \mathcal{M} C)(x) = \emptyset$. -/
theorem errata_compAdjointOp_eq_empty (x : ℝ) :
    compAdjointOp errataC errataM x = ∅ := by
  ext u
  simp only [mem_compAdjointOp_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro v hv _
  have hmem : errataC x ∈ errataSet := (VariationalAnalysis.mem_convexNormalCone_iff.mp hv).1
  have h0 : errataC x 1 = 0 := errataC_apply_one x
  have h1 : errataC x 1 = 1 := hmem
  linarith

/-- Consequently, $(\mathrm{Id} + C^* \mathcal{M} C)^{-1}(y) = \emptyset$ for every
$y \in \mathbb{R}$. -/
theorem errata_setResolvent_eq_empty (y : ℝ) :
    MonotoneOperator.setResolvent (compAdjointOp errataC errataM) 1 y = ∅ := by
  ext x
  rw [MonotoneOperator.mem_setResolvent_iff, errata_compAdjointOp_eq_empty]
  simp

/-- Equally, $\mathrm{Fix}(\mathcal{N}) = \emptyset$ for every $y \in \mathbb{R}$ at
$\lambda = \mu = 1$. -/
theorem errata_fixedPoints_yosidaFixedPointOp_eq_empty (y : ℝ) :
    Function.fixedPoints (yosidaFixedPointOp errataC errataM 1 1 y) = ∅ := by
  ext v
  rw [mem_fixedPoints_yosidaFixedPointOp_iff errataC isMaximalMonotone_errataM zero_lt_one y v]
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hv
  have hmem : errataC (y - (1 : ℝ) • errataC.adjoint v) ∈ errataSet :=
    (VariationalAnalysis.mem_convexNormalCone_iff.mp hv).1
  have h0 : errataC (y - (1 : ℝ) • errataC.adjoint v) 1 = 0 := errataC_apply_one _
  have h1 : errataC (y - (1 : ℝ) • errataC.adjoint v) 1 = 1 := hmem
  linarith

private lemma resolvent_errataM_one (z : EuclideanSpace ℝ (Fin 2)) :
    MonotoneOperator.resolvent errataM 1 z = WithLp.toLp 2 ![z 0, 1] := by
  set p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![z 0, 1]
  have hp_mem : (1 : ℝ)⁻¹ • (z - p) ∈ errataM p := by
    rw [errataM, VariationalAnalysis.mem_convexNormalCone_iff]
    refine ⟨by simp [errataSet, p], fun w hw ↦ ?_⟩
    rw [inv_one, one_smul, PiLp.inner_apply, Fin.sum_univ_two]
    have hw1 : w 1 = 1 := hw
    simp [RCLike.inner_apply, conj_trivial, p, hw1]
  have hsub : (MonotoneOperator.setResolvent errataM 1 z).Subsingleton := by
    intro a ha b hb
    rw [MonotoneOperator.mem_setResolvent_iff_mem one_ne_zero] at ha hb
    have hm := isMaximalMonotone_errataM.isSetMonotone ha hb
    rw [← smul_sub, real_inner_smul_right] at hm
    have hnn := nonneg_of_mul_nonneg_right hm (inv_pos.mpr zero_lt_one)
    have hdiff : (z - a) - (z - b) = -(a - b) := by abel
    rw [hdiff, inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at hnn
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hnn (sq_nonneg _))))
  have hex : ∃ w, ∃ u ∈ errataM w, w + (1 : ℝ) • u = z :=
    ⟨p, (1 : ℝ)⁻¹ • (z - p), hp_mem, by simp [inv_one]⟩
  have hres_mem : MonotoneOperator.resolvent errataM 1 z ∈
      MonotoneOperator.setResolvent errataM 1 z :=
    MonotoneOperator.mem_setResolvent_iff.mpr (MonotoneOperator.resolvent_spec_of_exists hex)
  have hp_res : p ∈ MonotoneOperator.setResolvent errataM 1 z :=
    (MonotoneOperator.mem_setResolvent_iff_mem one_ne_zero).mpr hp_mem
  exact hsub hres_mem hp_res

/-- Explicit divergence of Algorithm 1 on the counterexample (`y = 0`, `v₀ = 0`, `α_k = 1/2`):
$v_k = (0, -k / 2)$, so $\|v_k\| = k / 2 \to +\infty$ and $(v_k)$ cannot converge weakly. -/
theorem errata_algorithm1_iterate_eq (k : ℕ) :
    krasnoselskiiMann (yosidaFixedPointOp errataC errataM 1 1 0)
        (fun _ ↦ (1 / 2 : ℝ)) 0 k =
      WithLp.toLp 2 ![(0 : ℝ), -(k : ℝ) / 2] := by
  induction k with
  | zero =>
    ext i
    fin_cases i <;> simp
  | succ k ih =>
    rw [krasnoselskiiMann_succ, ih, yosidaFixedPointOp_apply,
      MonotoneOperator.yosidaApprox_apply, inv_one, one_smul]
    set vk : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), -(k : ℝ) / 2]
    have harg : errataC 0 + ((1 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2)) - (1 : ℝ) • (errataC.comp errataC.adjoint)) vk = vk := by
      ext i
      fin_cases i <;> simp [vk]
    rw [harg, resolvent_errataM_one]
    ext i
    rcases i with ⟨_ | _ | i, hi⟩
    · simp [vk]
    · simp [vk, Nat.cast_add, Nat.cast_one]
      ring
    · omega

end ErrataCounterexample

end Papers.arxiv_2502_01664

end
