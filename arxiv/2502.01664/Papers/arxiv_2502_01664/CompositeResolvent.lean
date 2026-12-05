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

public import «Papers».arxiv_2502_01664.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Two-Parameter Fixed-Point Algorithms for the Resolvent of $C^* \mathcal{M} C$

Formalization of Subsection 3.1 of `arXiv:2502.01664v1` (`Adly-Le_2025.tex:468-743`):
- Gram contraction threshold $\alpha \in [0, 2/\|C\|^2] \implies \|I - \alpha C C^*\| \le 1$ on
  arbitrary real Hilbert spaces and exact equivalence on $\mathbb{R}^n, \mathbb{R}^m$
  (Proposition 4).
- Two-parameter fixed-point characterization $J_{\lambda C^* \mathcal{M} C}(y) = y - \lambda C^* v$
  via $\mathcal{N}(v) := \mathcal{M}_{1/\mu}(C y + (\frac{1}{\mu} I - \lambda C C^*) v)$ and
  nonexpansiveness under $\lambda \mu \le 2/\|C\|^2$ (Theorem 5).
- Weak dual convergence of Algorithm 1 ($v_{k+1} = (1 - \alpha_k) v_k + \alpha_k \mathcal{N}(v_k)$)
  and strong primal convergence of $x_k = y - \lambda C^* v_k$ to
  $J_{\lambda C^* \mathcal{M} C}(y)$ when $\inf_k \alpha_k > 0$ (Theorem 6).
- Rescaled operator $\mathcal{Q}(u) := (I - J_{(1/\mu)\mathcal{M}})(C y + (I - \lambda\mu C C^*) u)$
  and Algorithm 2 (Corollaries 7 and 8).
- Linear convergence rate under $\|I - \lambda\mu C C^*\| < 1$ and coercive parameter selection
  when $C C^* \succ 0$ (Theorem 9).

## Main declarations

- `Papers.arxiv_2502_01664.norm_one_sub_smul_comp_adjoint_le_one_of_Icc`,
  `Papers.arxiv_2502_01664.norm_one_sub_smul_comp_adjoint_le_one_iff_finDim`
- `Papers.arxiv_2502_01664.mem_fixedPoints_yosidaFixedPointOp_iff`,
  `Papers.arxiv_2502_01664.nonempty_fixedPoints_yosidaFixedPointOp_iff`,
  `Papers.arxiv_2502_01664.resolvent_compAdjointOp_eq_of_mem_fixedPoints`,
  `Papers.arxiv_2502_01664.lipschitzWith_yosidaFixedPointOp`,
  `Papers.arxiv_2502_01664.lipschitzWith_one_yosidaFixedPointOp`
- `Papers.arxiv_2502_01664.algorithm1_weak_convergence`,
  `Papers.arxiv_2502_01664.algorithm1_strong_convergence`
- `Papers.arxiv_2502_01664.mem_fixedPoints_resolventFixedPointOp_iff`,
  `Papers.arxiv_2502_01664.lipschitzWith_one_resolventFixedPointOp`,
  `Papers.arxiv_2502_01664.algorithm2_weak_and_strong_convergence`
- `Papers.arxiv_2502_01664.algorithm1_linear_convergence`,
  `Papers.arxiv_2502_01664.exists_mu_linear_convergence_of_coercive`

## Source correspondence

- `Adly-Le_2025.tex:495-516` (Proposition 4):
  `norm_one_sub_smul_comp_adjoint_le_one_of_Icc`,
  `norm_one_sub_smul_comp_adjoint_le_one_iff_finDim`.
- `Adly-Le_2025.tex:532-561` (Theorem 5):
  `mem_fixedPoints_yosidaFixedPointOp_iff`, `nonempty_fixedPoints_yosidaFixedPointOp_iff`,
  `resolvent_compAdjointOp_eq_of_mem_fixedPoints`, `lipschitzWith_yosidaFixedPointOp`,
  `lipschitzWith_one_yosidaFixedPointOp`.
- `Adly-Le_2025.tex:572-614` (Theorem 6):
  `algorithm1_weak_convergence`, `algorithm1_strong_convergence`.
- `Adly-Le_2025.tex:621-634` (Corollaries 7 and 8):
  `mem_fixedPoints_resolventFixedPointOp_iff`, `lipschitzWith_one_resolventFixedPointOp`,
  `algorithm2_weak_and_strong_convergence`.
- `Adly-Le_2025.tex:722-740` (Theorem 9):
  `algorithm1_linear_convergence`, `exists_mu_linear_convergence_of_coercive`.

## Notes

See `README.md#formalization-notes` for the domain/range existence condition
$y \in \mathrm{rge}(I + \lambda C^* \mathcal{M} C)$
(equivalently $\mathrm{Fix}(\mathcal{N}) \ne \emptyset$) in Theorems 5 and 6 and
Corollaries 7 and 8, and for the $C = 0$ convention in the step-size bound `2 / ‖C‖ ^ 2`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2502_01664

/-! ### Gram Contraction Threshold -/

section GramContractionProp

/-- Sufficient condition for Gram nonexpansiveness: for any bounded linear operator
$C : H_1 \to_L H_2$ between real Hilbert spaces, if $\alpha \in [0, 2 / \|C\|^2]$, then
$\|I - \alpha C C^*\| \le 1$. -/
theorem norm_one_sub_smul_comp_adjoint_le_one_of_Icc {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (C : H₁ →L[ℝ] H₂) {α : ℝ} (hα : α ∈ Set.Icc 0 (2 / ‖C‖ ^ 2)) :
    ‖(1 : H₂ →L[ℝ] H₂) - α • (C.comp C.adjoint)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [sub_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.comp_apply,
    norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα.1, mul_pow, real_inner_smul_right,
    ← C.adjoint_inner_left (C.adjoint x) x, real_inner_self_eq_norm_sq]
  have hCnorm : ‖C (C.adjoint x)‖ ^ 2 ≤ ‖C‖ ^ 2 * ‖C.adjoint x‖ ^ 2 := by
    calc ‖C (C.adjoint x)‖ ^ 2 ≤ (‖C‖ * ‖C.adjoint x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (C.le_opNorm _) 2
      _ = ‖C‖ ^ 2 * ‖C.adjoint x‖ ^ 2 := by ring
  have hprod : α * ‖C‖ ^ 2 ≤ 2 := by
    by_cases hC0 : C = 0
    · simp [hC0]
    · exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hC0))).mp hα.2
  have hnonneg : 0 ≤ α * (2 - α * ‖C‖ ^ 2) * ‖C.adjoint x‖ ^ 2 :=
    mul_nonneg (mul_nonneg hα.1 (sub_nonneg.mpr hprod)) (sq_nonneg _)
  calc ‖x‖ ^ 2 - 2 * (α * ‖C.adjoint x‖ ^ 2) + α ^ 2 * ‖C (C.adjoint x)‖ ^ 2
      ≤ ‖x‖ ^ 2 - 2 * (α * ‖C.adjoint x‖ ^ 2) + α ^ 2 * (‖C‖ ^ 2 * ‖C.adjoint x‖ ^ 2) := by
        linarith [mul_le_mul_of_nonneg_left hCnorm (sq_nonneg α)]
    _ = ‖x‖ ^ 2 - α * (2 - α * ‖C‖ ^ 2) * ‖C.adjoint x‖ ^ 2 := by ring
    _ ≤ ‖x‖ ^ 2 := by linarith

/-- Necessary and sufficient condition for Gram nonexpansiveness on finite-dimensional Euclidean
spaces $\mathbb{R}^n, \mathbb{R}^m$: for $C \ne 0$, $\|I - \alpha C C^*\| \le 1$ holds if and
only if $\alpha \in [0, 2 / \|C\|^2]$. -/
theorem norm_one_sub_smul_comp_adjoint_le_one_iff_finDim {m n : ℕ}
    {C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)} (hC : C ≠ 0) (α : ℝ) :
    ‖(1 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) -
        α • (C.comp C.adjoint)‖ ≤ 1 ↔
      α ∈ Set.Icc 0 (2 / ‖C‖ ^ 2) := by
  refine ⟨fun hle ↦ ?_, norm_one_sub_smul_comp_adjoint_le_one_of_Icc C⟩
  set T := (1 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) -
    α • (C.comp C.adjoint)
  have hinner_eq : ∀ v : EuclideanSpace ℝ (Fin m),
      ⟪v, T v⟫_ℝ = ‖v‖ ^ 2 - α * ‖C.adjoint v‖ ^ 2 := fun v ↦ by
    simp only [T, sub_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.comp_apply,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      ← C.adjoint_inner_left (C.adjoint v) v]
  have hinner_abs : ∀ v : EuclideanSpace ℝ (Fin m), |⟪v, T v⟫_ℝ| ≤ ‖v‖ ^ 2 := fun v ↦ by
    calc |⟪v, T v⟫_ℝ| ≤ ‖v‖ * ‖T v‖ := abs_real_inner_le_norm v (T v)
      _ ≤ ‖v‖ * (‖T‖ * ‖v‖) := mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg v)
      _ ≤ ‖v‖ * (1 * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg v)) (norm_nonneg v)
      _ = ‖v‖ ^ 2 := by ring
  have hadj_norm : ‖C.adjoint‖ = ‖C‖ := by rw [LinearIsometryEquiv.norm_map]
  have hα_nonneg : 0 ≤ α := by
    by_contra hneg
    push Not at hneg
    have hadj_ne : C.adjoint ≠ 0 := by
      intro h0
      have hnorm0 : ‖C‖ = 0 := by rw [← hadj_norm, h0, norm_zero]
      exact hC (norm_eq_zero.mp hnorm0)
    have hex : ∃ v, C.adjoint v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hadj_ne (ContinuousLinearMap.ext hall)
    obtain ⟨v, hv⟩ := hex
    have hpos : 0 < ‖C.adjoint v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hle_v : ⟪v, T v⟫_ℝ ≤ ‖v‖ ^ 2 := (le_abs_self _).trans (hinner_abs v)
    rw [hinner_eq v] at hle_v
    have hmul_neg : α * ‖C.adjoint v‖ ^ 2 < 0 := mul_neg_of_neg_of_pos hneg hpos
    linarith
  refine ⟨hα_nonneg, ?_⟩
  have hC_pos : 0 < ‖C‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hC)
  rcases hα_nonneg.eq_or_lt with rfl | hα_pos
  · exact div_nonneg zero_le_two hC_pos.le
  · have hadj_le : ‖C.adjoint‖ ≤ Real.sqrt (2 / α) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v)),
        mul_pow, Real.sq_sqrt (div_nonneg zero_le_two hα_pos.le)]
      have hge_v : -(‖v‖ ^ 2) ≤ ⟪v, T v⟫_ℝ := (abs_le.mp (hinner_abs v)).1
      rw [hinner_eq v] at hge_v
      have h1 : α * ‖C.adjoint v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hα_pos, mul_comm]
      exact h1
    rw [hadj_norm] at hadj_le
    have hsq : ‖C‖ ^ 2 ≤ 2 / α := by
      calc ‖C‖ ^ 2 ≤ (Real.sqrt (2 / α)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hadj_le 2
        _ = 2 / α := Real.sq_sqrt (div_nonneg zero_le_two hα_pos.le)
    have hprod : α * ‖C‖ ^ 2 ≤ 2 := by
      have := (le_div_iff₀ hα_pos).mp hsq
      rwa [mul_comm] at this
    exact (le_div_iff₀ hC_pos).mpr hprod

end GramContractionProp

/-! ### Two-Parameter Fixed-Point Characterization for $\mathcal{N}$ -/

section Theorem5

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private lemma arg_sub_inv_smul_eq (C : H₁ →L[ℝ] H₂) (lam : ℝ) {mu : ℝ} (_hmu : mu ≠ 0)
    (y : H₁) (v : H₂) :
    (C y + (mu⁻¹ • (1 : H₂ →L[ℝ] H₂) - lam • (C.comp C.adjoint)) v) - mu⁻¹ • v =
      C (y - lam • C.adjoint v) := by
  simp only [sub_apply, smul_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
    map_sub, map_smul]
  abel

/-- Fixed-point characterization for $\mathcal{N}$: for maximally monotone $\mathcal{M}$ and
$\lambda, \mu > 0$, $v \in \mathrm{Fix}(\mathcal{N})$ if and only if
$v \in \mathcal{M}(C(y - \lambda C^* v))$, in which case
$y - \lambda C^* v \in (\mathrm{Id} + \lambda C^* \mathcal{M} C)^{-1}(y)$. -/
theorem mem_fixedPoints_yosidaFixedPointOp_iff (C : H₁ →L[ℝ] H₂) {M : H₂ → Set H₂}
    (hM : MonotoneOperator.IsMaximalMonotone M) {lam mu : ℝ} (hmu : 0 < mu) (y : H₁) (v : H₂) :
    v ∈ Function.fixedPoints (yosidaFixedPointOp C M lam mu y) ↔
      v ∈ M (C (y - lam • C.adjoint v)) := by
  change yosidaFixedPointOp C M lam mu y v = v ↔ v ∈ M (C (y - lam • C.adjoint v))
  rw [yosidaFixedPointOp_apply, MonotoneOperator.yosidaApprox_apply, inv_inv]
  set z := C y + (mu⁻¹ • (1 : H₂ →L[ℝ] H₂) - lam • (C.comp C.adjoint)) v
  have harg : z - mu⁻¹ • v = C (y - lam • C.adjoint v) :=
    arg_sub_inv_smul_eq C lam hmu.ne' y v
  constructor
  · intro hfix
    have hres : MonotoneOperator.resolvent M mu⁻¹ z = C (y - lam • C.adjoint v) := by
      have hsmul : mu⁻¹ • (mu • (z - MonotoneOperator.resolvent M mu⁻¹ z)) = mu⁻¹ • v :=
        congrArg (mu⁻¹ • ·) hfix
      rw [smul_smul, inv_mul_cancel₀ hmu.ne', one_smul] at hsmul
      calc MonotoneOperator.resolvent M mu⁻¹ z
          = z - (z - MonotoneOperator.resolvent M mu⁻¹ z) := by abel
        _ = z - mu⁻¹ • v := by rw [hsmul]
        _ = C (y - lam • C.adjoint v) := harg
    have hspec := hM.sub_resolvent_mem (inv_pos.mpr hmu) z
    rw [hres, inv_inv] at hspec
    have hz_sub : z - C (y - lam • C.adjoint v) = mu⁻¹ • v := by
      rw [← harg]; abel
    rw [hz_sub, smul_smul, mul_inv_cancel₀ hmu.ne', one_smul] at hspec
    exact hspec
  · intro hv
    have heq : C (y - lam • C.adjoint v) = MonotoneOperator.resolvent M mu⁻¹ z := by
      rw [hM.eq_resolvent_iff (inv_pos.mpr hmu)]
      refine ⟨v, hv, ?_⟩
      rw [← harg]
      abel
    rw [← heq]
    have hz_sub : z - C (y - lam • C.adjoint v) = mu⁻¹ • v := by
      rw [← harg]; abel
    rw [hz_sub, smul_smul, mul_inv_cancel₀ hmu.ne', one_smul]

/-- Existence equivalence for fixed points of $\mathcal{N}$:
$\mathrm{Fix}(\mathcal{N}) \ne \emptyset$ if and only if
$y \in \mathrm{rge}(\mathrm{Id} + \lambda C^* \mathcal{M} C)$. -/
theorem nonempty_fixedPoints_yosidaFixedPointOp_iff (C : H₁ →L[ℝ] H₂) {M : H₂ → Set H₂}
    (hM : MonotoneOperator.IsMaximalMonotone M) {lam mu : ℝ} (_hlam : 0 < lam) (hmu : 0 < mu)
    (y : H₁) :
    (Function.fixedPoints (yosidaFixedPointOp C M lam mu y)).Nonempty ↔
      y ∈ MonotoneOperator.operatorRange
        (MonotoneOperator.opAdd (MonotoneOperator.ofFun id)
          (MonotoneOperator.opSmul lam (compAdjointOp C M))) := by
  constructor
  · rintro ⟨v, hv⟩
    rw [mem_fixedPoints_yosidaFixedPointOp_iff C hM hmu y v] at hv
    refine ⟨y - lam • C.adjoint v, ?_⟩
    rw [MonotoneOperator.mem_opAdd_iff]
    refine ⟨y - lam • C.adjoint v, rfl, lam • C.adjoint v, ?_, sub_add_cancel y _⟩
    exact MonotoneOperator.mem_opSmul_iff.mpr ⟨C.adjoint v, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨x, hx⟩
    rw [MonotoneOperator.mem_opAdd_iff] at hx
    obtain ⟨w, hw_id, _, hu_smul, hy_eq⟩ := hx
    subst hw_id
    obtain ⟨u, hu_comp, rfl⟩ := MonotoneOperator.mem_opSmul_iff.mp hu_smul
    obtain ⟨v, hv, rfl⟩ := mem_compAdjointOp_iff.mp hu_comp
    have hw_eq : w = y - lam • C.adjoint v := by rw [← hy_eq]; abel_nf
    rw [hw_eq] at hv
    exact ⟨v, (mem_fixedPoints_yosidaFixedPointOp_iff C hM hmu y v).mpr hv⟩

/-- Composite resolvent representation formula: for any fixed point
$v \in \mathrm{Fix}(\mathcal{N})$, the composite resolvent at $y$ is given by
$J_{\lambda C^* \mathcal{M} C}(y) = y - \lambda C^* v$. -/
theorem resolvent_compAdjointOp_eq_of_mem_fixedPoints (C : H₁ →L[ℝ] H₂) {M : H₂ → Set H₂}
    (hM : MonotoneOperator.IsMaximalMonotone M) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {y : H₁} {v : H₂} (hv : v ∈ Function.fixedPoints (yosidaFixedPointOp C M lam mu y)) :
    MonotoneOperator.resolvent (compAdjointOp C M) lam y = y - lam • C.adjoint v := by
  rw [mem_fixedPoints_yosidaFixedPointOp_iff C hM hmu y v] at hv
  refine resolvent_compAdjointOp_eq_of_mem C hM.isSetMonotone hlam ?_
  rw [MonotoneOperator.mem_setResolvent_iff]
  exact ⟨C.adjoint v, ⟨v, hv, rfl⟩, sub_add_cancel y _⟩

/-- Lipschitz bound for $\mathcal{N}$: $\mathcal{N}$ is $\|I - \lambda\mu C C^*\|$-Lipschitz. -/
theorem lipschitzWith_yosidaFixedPointOp (C : H₁ →L[ℝ] H₂) {M : H₂ → Set H₂}
    (hM : MonotoneOperator.IsMaximalMonotone M) {lam mu : ℝ} (hmu : 0 < mu) (y : H₁) :
    LipschitzWith (Real.toNNReal ‖(1 : H₂ →L[ℝ] H₂) - (lam * mu) • (C.comp C.adjoint)‖)
      (yosidaFixedPointOp C M lam mu y) := by
  refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (norm_nonneg _),
    yosidaFixedPointOp_apply, yosidaFixedPointOp_apply]
  have hyos := (hM.lipschitzWith_yosidaApprox (inv_pos.mpr hmu)).dist_le_mul
    (C y + (mu⁻¹ • (1 : H₂ →L[ℝ] H₂) - lam • (C.comp C.adjoint)) v₁)
    (C y + (mu⁻¹ • (1 : H₂ →L[ℝ] H₂) - lam • (C.comp C.adjoint)) v₂)
  rw [dist_eq_norm, dist_eq_norm] at hyos
  change _ ≤ mu⁻¹⁻¹ * _ at hyos
  rw [inv_inv] at hyos
  have hdiff :
      (C y + (mu⁻¹ • (1 : H₂ →L[ℝ] H₂) - lam • (C.comp C.adjoint)) v₁) -
        (C y + (mu⁻¹ • (1 : H₂ →L[ℝ] H₂) - lam • (C.comp C.adjoint)) v₂) =
        mu⁻¹ • (((1 : H₂ →L[ℝ] H₂) - (lam * mu) • (C.comp C.adjoint)) (v₁ - v₂)) := by
    simp only [add_sub_add_left_eq_sub, sub_apply, smul_apply, one_apply_eq_self,
      map_sub, smul_sub, smul_smul]
    have hcoeff : mu⁻¹ * (lam * mu) = lam := by
      rw [mul_comm mu⁻¹ _, mul_assoc, mul_inv_cancel₀ hmu.ne', mul_one]
    rw [hcoeff]
  calc ‖MonotoneOperator.yosidaApprox M mu⁻¹
          (C y + (mu⁻¹ • (1 : H₂ →L[ℝ] H₂) - lam • (C.comp C.adjoint)) v₁) -
        MonotoneOperator.yosidaApprox M mu⁻¹
          (C y + (mu⁻¹ • (1 : H₂ →L[ℝ] H₂) - lam • (C.comp C.adjoint)) v₂)‖
      ≤ mu * ‖mu⁻¹ • (((1 : H₂ →L[ℝ] H₂) - (lam * mu) • (C.comp C.adjoint)) (v₁ - v₂))‖ := by
        rwa [hdiff] at hyos
    _ = ‖((1 : H₂ →L[ℝ] H₂) - (lam * mu) • (C.comp C.adjoint)) (v₁ - v₂)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hmu.le), ← mul_assoc,
          mul_inv_cancel₀ hmu.ne', one_mul]
    _ ≤ ‖(1 : H₂ →L[ℝ] H₂) - (lam * mu) • (C.comp C.adjoint)‖ * ‖v₁ - v₂‖ :=
        ContinuousLinearMap.le_opNorm _ _

/-- Quantitative squared-norm contraction estimate for $\mathcal{N}$:
$\|\mathcal{N}(v_1) - \mathcal{N}(v_2)\|^2 \le
\|v_1 - v_2\|^2 - \lambda\mu(2 - \lambda\mu \|C\|^2)\|C^*(v_1 - v_2)\|^2$ whenever
$0 \le \lambda\mu$. -/
theorem norm_yosidaFixedPointOp_sub_sq_le (C : H₁ →L[ℝ] H₂) {M : H₂ → Set H₂}
    (hM : MonotoneOperator.IsMaximalMonotone M) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (y : H₁) (v₁ v₂ : H₂) :
    ‖yosidaFixedPointOp C M lam mu y v₁ - yosidaFixedPointOp C M lam mu y v₂‖ ^ 2 ≤
      ‖v₁ - v₂‖ ^ 2 - (lam * mu) * (2 - (lam * mu) * ‖C‖ ^ 2) * ‖C.adjoint (v₁ - v₂)‖ ^ 2 := by
  have hyos := (hM.lipschitzWith_yosidaApprox (inv_pos.mpr hmu)).dist_le_mul
    (C y + (mu⁻¹ • (1 : H₂ →L[ℝ] H₂) - lam • (C.comp C.adjoint)) v₁)
    (C y + (mu⁻¹ • (1 : H₂ →L[ℝ] H₂) - lam • (C.comp C.adjoint)) v₂)
  rw [dist_eq_norm, dist_eq_norm] at hyos
  change _ ≤ mu⁻¹⁻¹ * _ at hyos
  rw [inv_inv] at hyos
  have hdiff :
      (C y + (mu⁻¹ • (1 : H₂ →L[ℝ] H₂) - lam • (C.comp C.adjoint)) v₁) -
        (C y + (mu⁻¹ • (1 : H₂ →L[ℝ] H₂) - lam • (C.comp C.adjoint)) v₂) =
        mu⁻¹ • (((1 : H₂ →L[ℝ] H₂) - (lam * mu) • (C.comp C.adjoint)) (v₁ - v₂)) := by
    simp only [add_sub_add_left_eq_sub, sub_apply, smul_apply, one_apply_eq_self,
      map_sub, smul_sub, smul_smul]
    have hcoeff : mu⁻¹ * (lam * mu) = lam := by
      rw [mul_comm mu⁻¹ _, mul_assoc, mul_inv_cancel₀ hmu.ne', mul_one]
    rw [hcoeff]
  have hstep1 : ‖yosidaFixedPointOp C M lam mu y v₁ - yosidaFixedPointOp C M lam mu y v₂‖ ≤
      ‖((1 : H₂ →L[ℝ] H₂) - (lam * mu) • (C.comp C.adjoint)) (v₁ - v₂)‖ := by
    rw [yosidaFixedPointOp_apply, yosidaFixedPointOp_apply]
    calc ‖MonotoneOperator.yosidaApprox M mu⁻¹
            (C y + (mu⁻¹ • (1 : H₂ →L[ℝ] H₂) - lam • (C.comp C.adjoint)) v₁) -
          MonotoneOperator.yosidaApprox M mu⁻¹
            (C y + (mu⁻¹ • (1 : H₂ →L[ℝ] H₂) - lam • (C.comp C.adjoint)) v₂)‖
        ≤ mu * ‖mu⁻¹ • (((1 : H₂ →L[ℝ] H₂) - (lam * mu) • (C.comp C.adjoint)) (v₁ - v₂))‖ := by
          rwa [hdiff] at hyos
      _ = ‖((1 : H₂ →L[ℝ] H₂) - (lam * mu) • (C.comp C.adjoint)) (v₁ - v₂)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hmu.le), ← mul_assoc,
            mul_inv_cancel₀ hmu.ne', one_mul]
  set w := v₁ - v₂
  have hlm : 0 ≤ lam * mu := mul_nonneg hlam.le hmu.le
  have hsq : ‖((1 : H₂ →L[ℝ] H₂) - (lam * mu) • (C.comp C.adjoint)) w‖ ^ 2 =
      ‖w‖ ^ 2 - 2 * (lam * mu) * ‖C.adjoint w‖ ^ 2 +
        (lam * mu) ^ 2 * ‖C (C.adjoint w)‖ ^ 2 := by
    rw [sub_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.comp_apply,
      norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hlm, mul_pow, real_inner_smul_right,
      ← C.adjoint_inner_left (C.adjoint w) w, real_inner_self_eq_norm_sq]
    ring
  have hCnorm : ‖C (C.adjoint w)‖ ^ 2 ≤ ‖C‖ ^ 2 * ‖C.adjoint w‖ ^ 2 := by
    calc ‖C (C.adjoint w)‖ ^ 2 ≤ (‖C‖ * ‖C.adjoint w‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (C.le_opNorm _) 2
      _ = ‖C‖ ^ 2 * ‖C.adjoint w‖ ^ 2 := by ring
  calc ‖yosidaFixedPointOp C M lam mu y v₁ - yosidaFixedPointOp C M lam mu y v₂‖ ^ 2
      ≤ ‖((1 : H₂ →L[ℝ] H₂) - (lam * mu) • (C.comp C.adjoint)) w‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hstep1 2
    _ ≤ ‖w‖ ^ 2 - 2 * (lam * mu) * ‖C.adjoint w‖ ^ 2 +
          (lam * mu) ^ 2 * (‖C‖ ^ 2 * ‖C.adjoint w‖ ^ 2) := by
        rw [hsq]
        linarith [mul_le_mul_of_nonneg_left hCnorm (sq_nonneg (lam * mu))]
    _ = ‖w‖ ^ 2 - (lam * mu) * (2 - (lam * mu) * ‖C‖ ^ 2) * ‖C.adjoint w‖ ^ 2 := by ring

/-- Nonexpansiveness of $\mathcal{N}$: if $\lambda \mu \le 2 / \|C\|^2$, then
$\|I - \lambda\mu C C^*\| \le 1$ and $\mathcal{N}$ is nonexpansive (`LipschitzWith 1`). -/
theorem lipschitzWith_one_yosidaFixedPointOp (C : H₁ →L[ℝ] H₂) {M : H₂ → Set H₂}
    (hM : MonotoneOperator.IsMaximalMonotone M) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hle : lam * mu ≤ 2 / ‖C‖ ^ 2) (y : H₁) :
    LipschitzWith 1 (yosidaFixedPointOp C M lam mu y) := by
  have hnorm : ‖(1 : H₂ →L[ℝ] H₂) - (lam * mu) • (C.comp C.adjoint)‖ ≤ 1 :=
    norm_one_sub_smul_comp_adjoint_le_one_of_Icc C
      ⟨mul_nonneg hlam.le hmu.le, hle⟩
  exact (lipschitzWith_yosidaFixedPointOp C hM hmu y).weaken
    ((Real.toNNReal_le_iff_le_coe).mpr hnorm)

end Theorem5

/-! ### Weak and Strong Convergence of Algorithm 1 -/

section Theorem6

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Weak dual convergence of Algorithm 1: for $\lambda, \mu > 0$ with
$\lambda \mu \in (0, 2/\|C\|^2)$, relaxation weights $(\alpha_k) \subset (0, 1)$ with
$\sum_{k=0}^\infty \alpha_k(1 - \alpha_k) = \infty$, and
$y \in \mathrm{rge}(\mathrm{Id} + \lambda C^* \mathcal{M} C)$, the Krasnosel'skiĭ–Mann iterates
$v_{k+1} = (1 - \alpha_k) v_k + \alpha_k \mathcal{N}(v_k)$ converge weakly to a unique fixed
point $v \in \mathrm{Fix}(\mathcal{N})$, and
$J_{\lambda C^* \mathcal{M} C}(y) = y - \lambda C^* v$. -/
theorem algorithm1_weak_convergence (C : H₁ →L[ℝ] H₂) {M : H₂ → Set H₂}
    (hM : MonotoneOperator.IsMaximalMonotone M) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hstep : lam * mu ∈ Set.Ioo 0 (2 / ‖C‖ ^ 2))
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioo 0 1)
    (hdiv : ¬ Summable (fun k ↦ α k * (1 - α k)))
    {y : H₁} (hy : y ∈ MonotoneOperator.operatorRange
      (MonotoneOperator.opAdd (MonotoneOperator.ofFun id)
        (MonotoneOperator.opSmul lam (compAdjointOp C M))))
    (v₀ : H₂) :
    ∃! v : H₂, v ∈ Function.fixedPoints (yosidaFixedPointOp C M lam mu y) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H₂
        (krasnoselskiiMann (yosidaFixedPointOp C M lam mu y) α v₀ k))
        atTop (𝓝 (toWeakSpace ℝ H₂ v)) ∧
      MonotoneOperator.resolvent (compAdjointOp C M) lam y = y - lam • C.adjoint v := by
  have hlip : LipschitzWith 1 (yosidaFixedPointOp C M lam mu y) :=
    lipschitzWith_one_yosidaFixedPointOp C hM hlam hmu hstep.2.le y
  have hfix : (Function.fixedPoints (yosidaFixedPointOp C M lam mu y)).Nonempty :=
    (nonempty_fixedPoints_yosidaFixedPointOp_iff C hM hlam hmu y).mpr hy
  obtain ⟨v, ⟨hv_fix, hv_tend⟩, hv_uniq⟩ :=
    existsUnique_tendsto_toWeakSpace_krasnoselskiiMann hlip hfix
      (fun k ↦ (hα k).1.le) (fun k ↦ (hα k).2.le) hdiv v₀
  exact ⟨v, ⟨hv_fix, hv_tend, resolvent_compAdjointOp_eq_of_mem_fixedPoints C hM hlam hmu hv_fix⟩,
    fun v' ⟨hv'_fix, hv'_tend, _⟩ ↦ hv_uniq v' ⟨hv'_fix, hv'_tend⟩⟩

/-- Strong primal convergence of Algorithm 1: under the hypotheses of
`algorithm1_weak_convergence`, if moreover $\inf_{k \ge 0} \alpha_k > 0$, then the primal
sequence $x_k := y - \lambda C^* v_k$ converges strongly in $H_1$ to
$J_{\lambda C^* \mathcal{M} C}(y)$. -/
theorem algorithm1_strong_convergence (C : H₁ →L[ℝ] H₂) {M : H₂ → Set H₂}
    (hM : MonotoneOperator.IsMaximalMonotone M) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hstep : lam * mu ∈ Set.Ioo 0 (2 / ‖C‖ ^ 2))
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioo 0 1)
    (hα_inf : ∃ α_min > 0, ∀ k, α_min ≤ α k)
    {y : H₁} (hy : y ∈ MonotoneOperator.operatorRange
      (MonotoneOperator.opAdd (MonotoneOperator.ofFun id)
        (MonotoneOperator.opSmul lam (compAdjointOp C M))))
    (v₀ : H₂) :
    Tendsto (fun k ↦ y - lam • C.adjoint
      (krasnoselskiiMann (yosidaFixedPointOp C M lam mu y) α v₀ k))
      atTop (𝓝 (MonotoneOperator.resolvent (compAdjointOp C M) lam y)) := by
  have hC_pos : 0 < ‖C‖ ^ 2 := by
    by_contra h0
    have h0' : ‖C‖ ^ 2 = 0 := le_antisymm (not_lt.mp h0) (sq_nonneg _)
    have hempty := hstep.1.trans hstep.2
    rw [h0', div_zero] at hempty
    exact lt_irrefl 0 hempty
  have hlt2 : (lam * mu) * ‖C‖ ^ 2 < 2 := (lt_div_iff₀ hC_pos).mp hstep.2
  have hgap : 0 < (lam * mu) * (2 - (lam * mu) * ‖C‖ ^ 2) :=
    mul_pos hstep.1 (sub_pos.mpr hlt2)
  obtain ⟨v, hv⟩ := (nonempty_fixedPoints_yosidaFixedPointOp_iff C hM hlam hmu y).mpr hy
  have hres := resolvent_compAdjointOp_eq_of_mem_fixedPoints C hM hlam hmu hv
  rw [hres]
  obtain ⟨α_min, hα_min_pos, hα_min_le⟩ := hα_inf
  set N := yosidaFixedPointOp C M lam mu y
  set vk := krasnoselskiiMann N α v₀
  have hstep_dec : ∀ k : ℕ,
      (α_min * ((lam * mu) * (2 - (lam * mu) * ‖C‖ ^ 2))) * ‖C.adjoint (vk k - v)‖ ^ 2 ≤
        ‖vk k - v‖ ^ 2 - ‖vk (k + 1) - v‖ ^ 2 := by
    intro k
    have hsub : vk (k + 1) - v = (1 - α k) • (vk k - v) + α k • (N (vk k) - v) := by
      simp only [vk, krasnoselskiiMann_succ, smul_sub, sub_smul, one_smul]
      abel
    have hdiff : (vk k - v) - (N (vk k) - v) = vk k - N (vk k) := by abel
    have hN_sq : ‖N (vk k) - v‖ ^ 2 ≤
        ‖vk k - v‖ ^ 2 - (lam * mu) * (2 - (lam * mu) * ‖C‖ ^ 2) * ‖C.adjoint (vk k - v)‖ ^ 2 := by
      simpa only [N, hv.eq] using norm_yosidaFixedPointOp_sub_sq_le C hM hlam hmu y (vk k) v
    have hmul1 : α k * ‖N (vk k) - v‖ ^ 2 ≤
        α k * (‖vk k - v‖ ^ 2 -
          (lam * mu) * (2 - (lam * mu) * ‖C‖ ^ 2) * ‖C.adjoint (vk k - v)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hN_sq (hα k).1.le
    have hnonneg : 0 ≤ α k * (1 - α k) * ‖vk k - N (vk k)‖ ^ 2 :=
      mul_nonneg (mul_nonneg (hα k).1.le (sub_nonneg.mpr (hα k).2.le)) (sq_nonneg _)
    have hnorm_sq : ‖vk (k + 1) - v‖ ^ 2 ≤
        ‖vk k - v‖ ^ 2 - α k * ((lam * mu) * (2 - (lam * mu) * ‖C‖ ^ 2)) *
          ‖C.adjoint (vk k - v)‖ ^ 2 := by
      rw [hsub, norm_one_sub_smul_add_smul_sq, hdiff]
      linarith
    have hmin_le : (α_min * ((lam * mu) * (2 - (lam * mu) * ‖C‖ ^ 2))) *
        ‖C.adjoint (vk k - v)‖ ^ 2 ≤
        α k * ((lam * mu) * (2 - (lam * mu) * ‖C‖ ^ 2)) * ‖C.adjoint (vk k - v)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hα_min_le k) hgap.le) (sq_nonneg _)
    linarith
  have hsum : Summable (fun k ↦ ‖C.adjoint (vk k - v)‖ ^ 2) := by
    have hconst : 0 < α_min * ((lam * mu) * (2 - (lam * mu) * ‖C‖ ^ 2)) :=
      mul_pos hα_min_pos hgap
    have hsum_scaled : Summable (fun k ↦
        (α_min * ((lam * mu) * (2 - (lam * mu) * ‖C‖ ^ 2))) * ‖C.adjoint (vk k - v)‖ ^ 2) := by
      refine summable_of_sum_range_le
        (fun k ↦ mul_nonneg hconst.le (sq_nonneg _)) (c := ‖v₀ - v‖ ^ 2) fun K ↦ ?_
      calc ∑ k ∈ Finset.range K,
            (α_min * ((lam * mu) * (2 - (lam * mu) * ‖C‖ ^ 2))) * ‖C.adjoint (vk k - v)‖ ^ 2
          ≤ ∑ k ∈ Finset.range K, (‖vk k - v‖ ^ 2 - ‖vk (k + 1) - v‖ ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ hstep_dec k
        _ = ‖vk 0 - v‖ ^ 2 - ‖vk K - v‖ ^ 2 :=
            Finset.sum_range_sub' (fun k ↦ ‖vk k - v‖ ^ 2) K
        _ ≤ ‖v₀ - v‖ ^ 2 := by
            simp only [vk, krasnoselskiiMann_zero]
            linarith [sq_nonneg ‖krasnoselskiiMann N α v₀ K - v‖]
    have hmul := hsum_scaled.mul_left (α_min * ((lam * mu) * (2 - (lam * mu) * ‖C‖ ^ 2)))⁻¹
    refine hmul.congr fun k ↦ ?_
    exact inv_mul_cancel_left₀ hconst.ne' _
  have hsq_lim : Tendsto (fun k ↦ ‖C.adjoint (vk k - v)‖ ^ 2) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  have hadj_lim : Tendsto (fun k ↦ ‖C.adjoint (vk k - v)‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa only [mul_zero] using hadj_lim.const_mul lam)
  have hsub_x : (y - lam • C.adjoint (vk k)) - (y - lam • C.adjoint v) =
      -(lam • C.adjoint (vk k - v)) := by
    rw [map_sub, smul_sub]
    abel
  rw [hsub_x, norm_neg, norm_smul, Real.norm_of_nonneg hlam.le]

end Theorem6

/-! ### Rescaled Operator $\mathcal{Q}$ and Algorithm 2 -/

section Corollaries7And8

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Fixed-point characterization for $\mathcal{Q}$: for $\lambda, \mu > 0$,
$u \in \mathrm{Fix}(\mathcal{Q})$ if and only if $\mu u \in \mathrm{Fix}(\mathcal{N})$, and
in this case $J_{\lambda C^* \mathcal{M} C}(y) = y - \lambda \mu C^* u$. -/
theorem mem_fixedPoints_resolventFixedPointOp_iff (C : H₁ →L[ℝ] H₂) (M : H₂ → Set H₂)
    (lam : ℝ) {mu : ℝ} (hmu : 0 < mu) (y : H₁) (u : H₂) :
    u ∈ Function.fixedPoints (resolventFixedPointOp C M lam mu y) ↔
      mu • u ∈ Function.fixedPoints (yosidaFixedPointOp C M lam mu y) := by
  change resolventFixedPointOp C M lam mu y u = u ↔
    yosidaFixedPointOp C M lam mu y (mu • u) = mu • u
  rw [← smul_resolventFixedPointOp_eq C M lam hmu.ne' y u]
  exact ⟨fun h ↦ by rw [h], fun h ↦ smul_right_injective H₂ hmu.ne' h⟩

/-- Resolvent evaluation for $\mathcal{Q}$: for any fixed point
$u \in \mathrm{Fix}(\mathcal{Q})$,
$J_{\lambda C^* \mathcal{M} C}(y) = y - (\lambda \mu) C^* u$. -/
theorem resolvent_compAdjointOp_eq_of_mem_fixedPoints_Q (C : H₁ →L[ℝ] H₂) {M : H₂ → Set H₂}
    (hM : MonotoneOperator.IsMaximalMonotone M) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {y : H₁} {u : H₂} (hu : u ∈ Function.fixedPoints (resolventFixedPointOp C M lam mu y)) :
    MonotoneOperator.resolvent (compAdjointOp C M) lam y = y - (lam * mu) • C.adjoint u := by
  have hv := (mem_fixedPoints_resolventFixedPointOp_iff C M lam hmu y u).mp hu
  rw [resolvent_compAdjointOp_eq_of_mem_fixedPoints C hM hlam hmu hv, map_smul, smul_smul]

/-- Nonexpansiveness of $\mathcal{Q}$: if $\lambda \mu \le 2 / \|C\|^2$, then
$\mathcal{Q}$ is nonexpansive (`LipschitzWith 1`). -/
theorem lipschitzWith_one_resolventFixedPointOp (C : H₁ →L[ℝ] H₂) {M : H₂ → Set H₂}
    (hM : MonotoneOperator.IsMaximalMonotone M) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hle : lam * mu ≤ 2 / ‖C‖ ^ 2) (y : H₁) :
    LipschitzWith 1 (resolventFixedPointOp C M lam mu y) := by
  have hN := lipschitzWith_one_yosidaFixedPointOp C hM hlam hmu hle y
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hd := hN.dist_le_mul (mu • u₁) (mu • u₂)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← smul_resolventFixedPointOp_eq C M lam hmu.ne' y u₁,
    ← smul_resolventFixedPointOp_eq C M lam hmu.ne' y u₂,
    ← smul_sub, ← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg hmu.le] at hd
  exact le_of_mul_le_mul_left hd hmu

private lemma smul_krasnoselskiiMann_Q_eq (C : H₁ →L[ℝ] H₂) (M : H₂ → Set H₂)
    (lam : ℝ) {mu : ℝ} (hmu : mu ≠ 0) (y : H₁) (α : ℕ → ℝ) (u₀ : H₂) (k : ℕ) :
    mu • krasnoselskiiMann (resolventFixedPointOp C M lam mu y) α u₀ k =
      krasnoselskiiMann (yosidaFixedPointOp C M lam mu y) α (mu • u₀) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [krasnoselskiiMann_succ, krasnoselskiiMann_succ, smul_add, smul_comm mu (1 - α k),
      smul_comm mu (α k), smul_resolventFixedPointOp_eq C M lam hmu y, ih]

/-- Weak and strong convergence of Algorithm 2 ($u_{k+1} = (1 - \alpha_k) u_k + \alpha_k
\mathcal{Q}(u_k)$): iterates converge weakly to a unique fixed point
$u \in \mathrm{Fix}(\mathcal{Q})$ with $J_{\lambda C^* \mathcal{M} C}(y) = y - \lambda \mu C^* u$,
and if $\inf_k \alpha_k > 0$ then $x_k := y - \lambda \mu C^* u_k$ converges strongly to
$J_{\lambda C^* \mathcal{M} C}(y)$. -/
theorem algorithm2_weak_and_strong_convergence (C : H₁ →L[ℝ] H₂) {M : H₂ → Set H₂}
    (hM : MonotoneOperator.IsMaximalMonotone M) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hstep : lam * mu ∈ Set.Ioo 0 (2 / ‖C‖ ^ 2))
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioo 0 1)
    (hdiv : ¬ Summable (fun k ↦ α k * (1 - α k)))
    {y : H₁} (hy : y ∈ MonotoneOperator.operatorRange
      (MonotoneOperator.opAdd (MonotoneOperator.ofFun id)
        (MonotoneOperator.opSmul lam (compAdjointOp C M))))
    (u₀ : H₂) :
    (∃! u : H₂, u ∈ Function.fixedPoints (resolventFixedPointOp C M lam mu y) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H₂
        (krasnoselskiiMann (resolventFixedPointOp C M lam mu y) α u₀ k))
        atTop (𝓝 (toWeakSpace ℝ H₂ u)) ∧
      MonotoneOperator.resolvent (compAdjointOp C M) lam y = y - (lam * mu) • C.adjoint u) ∧
    ((∃ α_min > 0, ∀ k, α_min ≤ α k) →
      Tendsto (fun k ↦ y - (lam * mu) • C.adjoint
        (krasnoselskiiMann (resolventFixedPointOp C M lam mu y) α u₀ k))
        atTop (𝓝 (MonotoneOperator.resolvent (compAdjointOp C M) lam y))) := by
  refine ⟨?_, fun hα_inf ↦ ?_⟩
  · have hlip := lipschitzWith_one_resolventFixedPointOp C hM hlam hmu hstep.2.le y
    have hfixN := (nonempty_fixedPoints_yosidaFixedPointOp_iff C hM hlam hmu y).mpr hy
    obtain ⟨v, hv⟩ := hfixN
    have hfixQ : (Function.fixedPoints (resolventFixedPointOp C M lam mu y)).Nonempty := by
      refine ⟨mu⁻¹ • v, (mem_fixedPoints_resolventFixedPointOp_iff C M lam hmu y _).mpr ?_⟩
      rwa [smul_smul, mul_inv_cancel₀ hmu.ne', one_smul]
    obtain ⟨u, ⟨hu_fix, hu_tend⟩, hu_uniq⟩ :=
      existsUnique_tendsto_toWeakSpace_krasnoselskiiMann hlip hfixQ
        (fun k ↦ (hα k).1.le) (fun k ↦ (hα k).2.le) hdiv u₀
    exact ⟨u, ⟨hu_fix, hu_tend,
        resolvent_compAdjointOp_eq_of_mem_fixedPoints_Q C hM hlam hmu hu_fix⟩,
      fun u' ⟨hu'_fix, hu'_tend, _⟩ ↦ hu_uniq u' ⟨hu'_fix, hu'_tend⟩⟩
  · have hstrong := algorithm1_strong_convergence C hM hlam hmu hstep hα hα_inf hy (mu • u₀)
    refine hstrong.congr fun k ↦ ?_
    rw [← smul_krasnoselskiiMann_Q_eq C M lam hmu.ne' y α u₀ k, map_smul, smul_smul]

end Corollaries7And8

/-! ### Linear Convergence Under Strict Contraction -/

section Theorem9

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Linear convergence of Algorithm 1 under strict contraction: if
$q := \|I - \lambda\mu C C^*\| < 1$, then $\mathcal{N}$ is a $q$-contraction with a unique
fixed point $v^*$ satisfying $J_{\lambda C^* \mathcal{M} C}(y) = y - \lambda C^* v^*$, and for
relaxation weights $(\alpha_k) \subset [0, 1]$ with $\inf_k \alpha_k \ge \underline{\alpha} > 0$,
$\rho := 1 - \underline{\alpha}(1 - q) \in [0, 1)$ satisfies
$\|v_k - v^*\| \le \rho^k \|v_0 - v^*\|$ and
$\|x_k - J_{\lambda C^* \mathcal{M} C}(y)\| \le \lambda \|C\| \rho^k \|v_0 - v^*\|$. -/
theorem algorithm1_linear_convergence (C : H₁ →L[ℝ] H₂) {M : H₂ → Set H₂}
    (hM : MonotoneOperator.IsMaximalMonotone M) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hq : ‖(1 : H₂ →L[ℝ] H₂) - (lam * mu) • (C.comp C.adjoint)‖ < 1)
    {α : ℕ → ℝ} (hα0 : ∀ k, 0 ≤ α k) (hα1 : ∀ k, α k ≤ 1)
    {α_min : ℝ} (hα_min_pos : 0 < α_min) (hα_min_le : ∀ k, α_min ≤ α k)
    (y : H₁) (v₀ : H₂) :
    ∃! vStar : H₂, vStar ∈ Function.fixedPoints (yosidaFixedPointOp C M lam mu y) ∧
      MonotoneOperator.resolvent (compAdjointOp C M) lam y = y - lam • C.adjoint vStar ∧
      let q := ‖(1 : H₂ →L[ℝ] H₂) - (lam * mu) • (C.comp C.adjoint)‖
      let ρ := 1 - α_min * (1 - q)
      ρ ∈ Set.Ico 0 1 ∧
      ∀ k : ℕ,
        ‖krasnoselskiiMann (yosidaFixedPointOp C M lam mu y) α v₀ k - vStar‖ ≤
          ρ ^ k * ‖v₀ - vStar‖ ∧
        ‖(y - lam • C.adjoint
            (krasnoselskiiMann (yosidaFixedPointOp C M lam mu y) α v₀ k)) -
          MonotoneOperator.resolvent (compAdjointOp C M) lam y‖ ≤
          lam * ‖C‖ * ρ ^ k * ‖v₀ - vStar‖ := by
  let q : ℝ := ‖(1 : H₂ →L[ℝ] H₂) - (lam * mu) • (C.comp C.adjoint)‖
  let K : ℝ≥0 := Real.toNNReal q
  have hK_lt : K < 1 := (Real.toNNReal_lt_iff_lt_coe (norm_nonneg _)).mpr hq
  have hcontract : ContractingWith K (yosidaFixedPointOp C M lam mu y) :=
    ⟨hK_lt, lipschitzWith_yosidaFixedPointOp C hM hmu y⟩
  obtain ⟨vStar, hvStar_fix, _, hvStar_uniq⟩ := hcontract.exists_fixedPoint v₀ (edist_ne_top _ _)
  have hres := resolvent_compAdjointOp_eq_of_mem_fixedPoints C hM hlam hmu hvStar_fix
  have hα_min_le1 : α_min ≤ 1 := (hα_min_le 0).trans (hα1 0)
  let ρ : ℝ := 1 - α_min * (1 - q)
  have hρ_nonneg : 0 ≤ ρ := by
    dsimp only [ρ]
    nlinarith [norm_nonneg ((1 : H₂ →L[ℝ] H₂) - (lam * mu) • (C.comp C.adjoint))]
  have hρ_lt1 : ρ < 1 := by
    dsimp only [ρ]
    have hpos : 0 < α_min * (1 - q) := mul_pos hα_min_pos (sub_pos.mpr hq)
    linarith
  have hiter : ∀ k : ℕ,
      ‖krasnoselskiiMann (yosidaFixedPointOp C M lam mu y) α v₀ k - vStar‖ ≤
        ρ ^ k * ‖v₀ - vStar‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      set N := yosidaFixedPointOp C M lam mu y
      set vk := krasnoselskiiMann N α v₀ k
      have hsub : krasnoselskiiMann N α v₀ (k + 1) - vStar =
          (1 - α k) • (vk - vStar) + α k • (N vk - vStar) := by
        simp only [vk, krasnoselskiiMann_succ, smul_sub, sub_smul, one_smul]
        abel
      have hN_le : ‖N vk - vStar‖ ≤ q * ‖vk - vStar‖ := by
        have hd := (lipschitzWith_yosidaFixedPointOp (lam := lam) C hM hmu y).dist_le_mul vk vStar
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (norm_nonneg _)] at hd
        change ‖N vk - N vStar‖ ≤ q * ‖vk - vStar‖ at hd
        rwa [hvStar_fix.eq] at hd
      have hstep : ‖krasnoselskiiMann N α v₀ (k + 1) - vStar‖ ≤
          ρ * ‖vk - vStar‖ := by
        calc ‖krasnoselskiiMann N α v₀ (k + 1) - vStar‖
            ≤ ‖(1 - α k) • (vk - vStar)‖ + ‖α k • (N vk - vStar)‖ := by
              rw [hsub]; exact norm_add_le _ _
          _ = (1 - α k) * ‖vk - vStar‖ + α k * ‖N vk - vStar‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hα1 k)),
                Real.norm_of_nonneg (hα0 k)]
          _ ≤ (1 - α k) * ‖vk - vStar‖ + α k * (q * ‖vk - vStar‖) := by
              linarith [mul_le_mul_of_nonneg_left hN_le (hα0 k)]
          _ = (1 - α k * (1 - q)) * ‖vk - vStar‖ := by ring
          _ ≤ ρ * ‖vk - vStar‖ := by
              apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
              dsimp only [ρ]
              nlinarith [hα_min_le k, sub_pos.mpr hq]
      calc ‖krasnoselskiiMann N α v₀ (k + 1) - vStar‖
          ≤ ρ * ‖vk - vStar‖ := hstep
        _ ≤ ρ * (ρ ^ k * ‖v₀ - vStar‖) := mul_le_mul_of_nonneg_left ih hρ_nonneg
        _ = ρ ^ (k + 1) * ‖v₀ - vStar‖ := by rw [pow_succ']; ring
  refine ⟨vStar, ⟨hvStar_fix, hres, ⟨hρ_nonneg, hρ_lt1⟩, fun k ↦ ⟨hiter k, ?_⟩⟩,
    fun v' ⟨hv'_fix, _⟩ ↦
      (hcontract.fixedPoint_unique hv'_fix).trans (hcontract.fixedPoint_unique hvStar_fix).symm⟩
  rw [hres]
  set vk := krasnoselskiiMann (yosidaFixedPointOp C M lam mu y) α v₀ k
  have hsub_x : (y - lam • C.adjoint vk) - (y - lam • C.adjoint vStar) =
      -(lam • C.adjoint (vk - vStar)) := by
    rw [map_sub, smul_sub]
    abel
  have hadj_norm : ‖C.adjoint‖ = ‖C‖ := by
    rw [LinearIsometryEquiv.norm_map]
  calc ‖(y - lam • C.adjoint vk) - (y - lam • C.adjoint vStar)‖
      = lam * ‖C.adjoint (vk - vStar)‖ := by
        rw [hsub_x, norm_neg, norm_smul, Real.norm_of_nonneg hlam.le]
    _ ≤ lam * (‖C‖ * ‖vk - vStar‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hlam.le
        calc ‖C.adjoint (vk - vStar)‖ ≤ ‖C.adjoint‖ * ‖vk - vStar‖ := C.adjoint.le_opNorm _
          _ = ‖C‖ * ‖vk - vStar‖ := by rw [hadj_norm]
    _ ≤ lam * (‖C‖ * (ρ ^ k * ‖v₀ - vStar‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hiter k) (norm_nonneg _)) hlam.le
    _ = lam * ‖C‖ * ρ ^ k * ‖v₀ - vStar‖ := by ring

/-- Coercive parameter selection for linear convergence: if $E := C C^* \succ 0$ is coercive on
$H_2$, then for any $\lambda > 0$ there exists $\mu > 0$ such that $\|I - \lambda\mu C C^*\| < 1$,
yielding linear convergence of Algorithm 1. -/
theorem exists_mu_linear_convergence_of_coercive {C : H₁ →L[ℝ] H₂}
    (hE : IsCoerciveCLM (C.comp C.adjoint)) {lam : ℝ} (hlam : 0 < lam) :
    ∃ mu > 0, ‖(1 : H₂ →L[ℝ] H₂) - (lam * mu) • (C.comp C.adjoint)‖ < 1 :=
  hE.exists_pos_norm_one_sub_smul_lt_one hlam

end Theorem9

end Papers.arxiv_2502_01664

end
