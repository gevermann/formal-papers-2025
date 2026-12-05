module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Feng, Bingzhe Hou, Kui Ji,
   "Cowen-Douglas operators on quaternionic Hilbert spaces", arXiv:2510.19523,
   https://arxiv.org/abs/2510.19523. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19523.Preliminaries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Quaternion
public import TauCeti.Analysis.Quaternion.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Quaternionic Inner Product, `QuatL2`, Closed Right Span & Adjoint

This module formalizes Section 2.2--2.5 (quaternionic Hilbert-space geometry and operator
equivalences) of `arXiv:2510.19523` under standard Lean axioms:

1. **Quaternionic inner product (`quatInner`)**: reconstructed from the underlying real inner
   product on a real Hilbert space with norm-multiplicative right $\mathbb{H}$-action via
   $\mathrm{Re}(\langle x, y \rangle_{\mathbb{H}} r) = \langle x r, y \rangle_{\mathbb{R}}$,
   satisfying conjugate symmetry, right $\mathbb{H}$-linearity, Cauchy--Schwarz, and continuous
   $\mathbb{R}$-bilinearity (`quatInnerCLM`).
2. **Closed right span (`quatClosedSpan`)**: topological closure of the $\mathbb{H}^{\mathrm{op}}$-
   linear span and its orthogonal-complement density criterion in complete quaternionic Hilbert
   spaces.
3. **Quaternionic Hilbert-space adjoint (`quatAdjoint`) and operator equivalences**: adjoint of
   bounded right-linear operators $E \to_L[\mathbb{H}^{\mathrm{op}}] E$, unitary predicate
   `IsQuatUnitary`, similarity `IsQuatSimilarOp`, and unitary equivalence `IsQuatUnitarilyEquiv`.
4. **Canonical separable quaternionic Hilbert space (`QuatL2`)**: $\ell^2(\mathbb{N}, \mathbb{H})$
   with countable orthonormal basis `quatL2Basis` and coordinate inner product series.

## Main declarations

- `Papers.arxiv_2510_19523.quatInner`, `Papers.arxiv_2510_19523.quatInnerCLM`.
- `Papers.arxiv_2510_19523.quatClosedSpan`,
  `Papers.arxiv_2510_19523.quatClosedSpan_eq_top_iff`.
- `Papers.arxiv_2510_19523.quatAdjoint`, `Papers.arxiv_2510_19523.IsQuatUnitary`,
  `Papers.arxiv_2510_19523.IsQuatSimilarOp`, `Papers.arxiv_2510_19523.IsQuatUnitarilyEquiv`.
- `Papers.arxiv_2510_19523.QuatL2`, `Papers.arxiv_2510_19523.quatL2Basis`,
  `Papers.arxiv_2510_19523.quatInner_quatL2`.

## Source correspondence

Corresponds to `sn-article.tex` (Sections 1--2, lines 211--427):
- Right span and closed span (lines 211--219): `quatClosedSpan`
- Definitions 2.2--2.4 (lines 288--335): `quatInner`, `QuatL2`, `quatL2Basis`
- Definition 2.5 (lines 424--427): `IsQuatUnitary`, `IsQuatSimilarOp`, `IsQuatUnitarilyEquiv`

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology MulOpposite
open scoped Quaternion RealInnerProductSpace InnerProductSpace
open scoped RightActions ENNReal NNReal TauCeti.RingOpNorm

namespace Papers.arxiv_2510_19523

section QuatInner

private theorem quat_ext_re_mul {q₁ q₂ : ℍ} (h : ∀ r : ℍ, (q₁ * r).re = (q₂ * r).re) :
    q₁ = q₂ := by
  have h1 := h 1
  have hi := h ⟨0, 1, 0, 0⟩
  have hj := h ⟨0, 0, 1, 0⟩
  have hk := h ⟨0, 0, 0, 1⟩
  ext
  · simpa using h1
  · simp at hi; linarith
  · simp at hj; linarith
  · simp at hk; linarith

private theorem re_mul_comm_quat (a b : ℍ) : (a * b).re = (b * a).re := by
  simp only [QuaternionAlgebra.re_mul]; ring

section Core

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E]

/-- Quaternionic inner product $\langle x, y \rangle_{\mathbb{H}} \in \mathbb{H}$ on a real inner
product space with a right $\mathbb{H}$-action, right $\mathbb{H}$-linear in the first argument and
conjugate-linear in the second when real and quaternionic scaling are compatible. -/
noncomputable def quatInner (x y : E) : ℍ :=
  ⟨⟪x, y⟫_ℝ, -⟪x <• (⟨0, 1, 0, 0⟩ : ℍ), y⟫_ℝ,
    -⟪x <• (⟨0, 0, 1, 0⟩ : ℍ), y⟫_ℝ, -⟪x <• (⟨0, 0, 0, 1⟩ : ℍ), y⟫_ℝ⟩

/-- Definitional coordinate formula for `quatInner`. -/
theorem quatInner_def (x y : E) :
    quatInner x y =
      ⟨⟪x, y⟫_ℝ, -⟪x <• (⟨0, 1, 0, 0⟩ : ℍ), y⟫_ℝ,
        -⟪x <• (⟨0, 0, 1, 0⟩ : ℍ), y⟫_ℝ, -⟪x <• (⟨0, 0, 0, 1⟩ : ℍ), y⟫_ℝ⟩ :=
  rfl

variable [IsScalarTower ℝ ℍᵐᵒᵖ E]

/-- Real-part characterizing identity $\mathrm{Re}(\langle x, y \rangle_{\mathbb{H}} r) =
\langle x r, y \rangle_{\mathbb{R}}$ for all $x, y \in E$ and $r \in \mathbb{H}$. -/
theorem re_quatInner_mul (x y : E) (r : ℍ) :
    (quatInner x y * r).re = ⟪x <• r, y⟫_ℝ := by
  have hr : r = r.re • (1 : ℍ) + r.imI • (⟨0, 1, 0, 0⟩ : ℍ) +
      r.imJ • (⟨0, 0, 1, 0⟩ : ℍ) + r.imK • (⟨0, 0, 0, 1⟩ : ℍ) := by
    ext <;> simp
  have hsmul : ∀ (c : ℝ) (q : ℍ), x <• (c • q) = c • (x <• q) := fun c q ↦ by
    exact smul_assoc c (op q) x
  have hxr : x <• r = r.re • x + r.imI • (x <• (⟨0, 1, 0, 0⟩ : ℍ)) +
      r.imJ • (x <• (⟨0, 0, 1, 0⟩ : ℍ)) + r.imK • (x <• (⟨0, 0, 0, 1⟩ : ℍ)) := by
    conv_lhs => rw [hr]
    simp only [op_add, add_smul, hsmul, op_one, one_smul]
  rw [hxr, quatInner_def]
  simp only [QuaternionAlgebra.re_mul, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  ring

/-- Additivity of `quatInner` in its first argument. -/
@[simp, grind =]
theorem quatInner_add_left (x y z : E) :
    quatInner (x + y) z = quatInner x z + quatInner y z := by
  refine quat_ext_re_mul fun r ↦ ?_
  rw [add_mul, Quaternion.re_add, re_quatInner_mul, re_quatInner_mul, re_quatInner_mul,
    smul_add, inner_add_left]

/-- Evaluating `quatInner` at `0` on the left gives `0`. -/
@[simp, grind =]
theorem quatInner_zero_left (y : E) : quatInner 0 y = 0 := by
  refine quat_ext_re_mul fun r ↦ ?_
  rw [re_quatInner_mul, smul_zero, inner_zero_left, zero_mul, Quaternion.re_zero]

/-- Negation in the first argument of `quatInner`. -/
@[simp, grind =]
theorem quatInner_neg_left (x y : E) : quatInner (-x) y = -quatInner x y := by
  refine quat_ext_re_mul fun r ↦ ?_
  rw [neg_mul, Quaternion.re_neg, re_quatInner_mul, re_quatInner_mul, smul_neg, inner_neg_left]

/-- Subtraction in the first argument of `quatInner`. -/
@[simp, grind =]
theorem quatInner_sub_left (x y z : E) :
    quatInner (x - y) z = quatInner x z - quatInner y z := by
  rw [sub_eq_add_neg, quatInner_add_left, quatInner_neg_left, sub_eq_add_neg]

/-- Right $\mathbb{H}$-linearity in the first argument:
$\langle x p, y \rangle_{\mathbb{H}} = \langle x, y \rangle_{\mathbb{H}} p$. -/
@[simp, grind =]
theorem quatInner_op_smul_left (x y : E) (p : ℍ) :
    quatInner (x <• p) y = quatInner x y * p := by
  refine quat_ext_re_mul fun r ↦ ?_
  calc (quatInner (x <• p) y * r).re
      = ⟪(x <• p) <• r, y⟫_ℝ := re_quatInner_mul (x <• p) y r
    _ = ⟪x <• (p * r), y⟫_ℝ := by
        rw [show (x <• p) <• r = x <• (p * r) from by rw [op_mul, mul_smul]]
    _ = (quatInner x y * (p * r)).re := (re_quatInner_mul x y (p * r)).symm
    _ = (quatInner x y * p * r).re := by rw [mul_assoc]

/-- Combined right $\mathbb{H}$-linearity in the first argument:
$\langle x p + y q, z \rangle_{\mathbb{H}} = \langle x, z \rangle_{\mathbb{H}} p +
\langle y, z \rangle_{\mathbb{H}} q$. -/
theorem quatInner_add_smul_left (x y z : E) (p q : ℍ) :
    quatInner (x <• p + y <• q) z = quatInner x z * p + quatInner y z * q := by
  rw [quatInner_add_left, quatInner_op_smul_left, quatInner_op_smul_left]

/-- Real scalar homogeneity in the first argument of `quatInner`. -/
@[simp, grind =]
theorem quatInner_smul_real_left (c : ℝ) (x y : E) :
    quatInner (c • x) y = c • quatInner x y := by
  have hc : c • x = x <• (c : ℍ) := by
    rw [show (c : ℍ) = c • (1 : ℍ) from (Algebra.algebraMap_eq_smul_one c),
      show x <• (c • (1 : ℍ)) = (op (c • (1 : ℍ))) • x from rfl, op_smul, smul_assoc, op_one,
      one_smul]
  rw [hc, quatInner_op_smul_left, Quaternion.mul_coe_eq_smul]

variable [NormSMulClass ℍᵐᵒᵖ E]

/-- Right multiplication by $r \in \mathbb{H}$ is adjoint to right multiplication by $\bar{r}$ with
respect to the underlying real inner product. -/
theorem inner_op_smul_eq_inner_op_smul_star (x y : E) (r : ℍ) :
    ⟪x <• r, y⟫_ℝ = ⟪x, y <• star r⟫_ℝ := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · have hscale : ∀ (u v : E) (q : ℍ), ⟪u <• q, v <• q⟫_ℝ = ‖q‖ ^ 2 * ⟪u, v⟫_ℝ := by
      intro u v q
      have hnorm : ∀ w : E, ‖w <• q‖ = ‖q‖ * ‖w‖ := fun w ↦ by rw [norm_smul, norm_op]
      rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
        real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two u v,
        ← smul_add, hnorm, hnorm, hnorm]
      ring
    have hmul : (x <• r) <• star r = (‖r‖ ^ 2) • x := by
      have hrr : r * star r = (‖r‖ ^ 2) • (1 : ℍ) := by
        rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq,
          ← Quaternion.coe_mul_eq_smul, mul_one]
      change op (star r) • (op r • x) = _
      rw [← mul_smul, ← op_mul, hrr, op_smul, smul_assoc, op_one, one_smul]
    have h1 : ‖r‖ ^ 2 * ⟪x <• r, y⟫_ℝ = ‖r‖ ^ 2 * ⟪x, y <• star r⟫_ℝ := by
      calc ‖r‖ ^ 2 * ⟪x <• r, y⟫_ℝ
          = ‖star r‖ ^ 2 * ⟪x <• r, y⟫_ℝ := by rw [norm_star]
        _ = ⟪(x <• r) <• star r, y <• star r⟫_ℝ := (hscale (x <• r) y (star r)).symm
        _ = ⟪(‖r‖ ^ 2) • x, y <• star r⟫_ℝ := by rw [hmul]
        _ = ‖r‖ ^ 2 * ⟪x, y <• star r⟫_ℝ := by rw [inner_smul_left, RCLike.conj_to_real]
    exact mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hr0)) h1

/-- Conjugate symmetry $\langle x, y \rangle_{\mathbb{H}} =
\overline{\langle y, x \rangle_{\mathbb{H}}}$. -/
theorem quatInner_conj_symm (x y : E) :
    quatInner x y = star (quatInner y x) := by
  refine quat_ext_re_mul fun r ↦ ?_
  calc (quatInner x y * r).re
      = ⟪x <• r, y⟫_ℝ := re_quatInner_mul x y r
    _ = ⟪y <• star r, x⟫_ℝ := by rw [inner_op_smul_eq_inner_op_smul_star, real_inner_comm]
    _ = (quatInner y x * star r).re := (re_quatInner_mul y x (star r)).symm
    _ = (star r * quatInner y x).re := re_mul_comm_quat _ _
    _ = (star (quatInner y x) * r).re := by
        rw [← Quaternion.re_star (star r * quatInner y x), star_mul, star_star]

/-- Additivity of `quatInner` in its second argument. -/
@[simp, grind =]
theorem quatInner_add_right (x y z : E) :
    quatInner x (y + z) = quatInner x y + quatInner x z := by
  rw [quatInner_conj_symm x (y + z), quatInner_add_left, star_add,
    ← quatInner_conj_symm x y, ← quatInner_conj_symm x z]

/-- Evaluating `quatInner` at `0` on the right gives `0`. -/
@[simp, grind =]
theorem quatInner_zero_right (x : E) : quatInner x 0 = 0 := by
  rw [quatInner_conj_symm, quatInner_zero_left, star_zero]

/-- Negation in the second argument of `quatInner`. -/
@[simp, grind =]
theorem quatInner_neg_right (x y : E) : quatInner x (-y) = -quatInner x y := by
  rw [quatInner_conj_symm, quatInner_neg_left, star_neg, ← quatInner_conj_symm]

/-- Subtraction in the second argument of `quatInner`. -/
@[simp, grind =]
theorem quatInner_sub_right (x y z : E) :
    quatInner x (y - z) = quatInner x y - quatInner x z := by
  rw [sub_eq_add_neg, quatInner_add_right, quatInner_neg_right, sub_eq_add_neg]

/-- Conjugate right $\mathbb{H}$-linearity in the second argument:
$\langle x, y p \rangle_{\mathbb{H}} = \bar{p} \langle x, y \rangle_{\mathbb{H}}$. -/
@[simp, grind =]
theorem quatInner_op_smul_right (x y : E) (p : ℍ) :
    quatInner x (y <• p) = star p * quatInner x y := by
  rw [quatInner_conj_symm, quatInner_op_smul_left, star_mul, ← quatInner_conj_symm]

/-- Combined conjugate right $\mathbb{H}$-linearity in the second argument:
$\langle x, y p + z q \rangle_{\mathbb{H}} = \bar{p} \langle x, y \rangle_{\mathbb{H}} +
\bar{q} \langle x, z \rangle_{\mathbb{H}}$. -/
theorem quatInner_add_smul_right (x y z : E) (p q : ℍ) :
    quatInner x (y <• p + z <• q) = star p * quatInner x y + star q * quatInner x z := by
  rw [quatInner_add_right, quatInner_op_smul_right, quatInner_op_smul_right]

/-- Self inner product identity $\langle x, x \rangle_{\mathbb{H}} = \|x\|^2$. -/
@[simp, grind =]
theorem quatInner_self (x : E) :
    quatInner x x = ((‖x‖ ^ 2 : ℝ) : ℍ) := by
  refine quat_ext_re_mul fun r ↦ ?_
  rw [re_quatInner_mul, TauCeti.inner_op_smul_self_left, Quaternion.coe_mul_eq_smul,
    Quaternion.re_smul, smul_eq_mul]

/-- The real part of $\langle x, x \rangle_{\mathbb{H}}$ equals $\|x\|^2$. -/
@[grind =]
theorem re_quatInner_self (x : E) : (quatInner x x).re = ‖x‖ ^ 2 := by
  rw [quatInner_self, Quaternion.re_coe]

/-- Positivity and definiteness: $\langle x, x \rangle_{\mathbb{H}} = 0 \iff x = 0$. -/
@[grind =]
theorem quatInner_self_eq_zero {x : E} : quatInner x x = 0 ↔ x = 0 := by
  rw [quatInner_self, ← Quaternion.coe_zero, Quaternion.coe_inj, sq_eq_zero_iff, norm_eq_zero]

/-- Recovery of the norm from `quatInner`: $\|x\| = \sqrt{\mathrm{Re}(\langle x, x
\rangle_{\mathbb{H}})}$. -/
theorem norm_eq_sqrt_re_quatInner (x : E) :
    ‖x‖ = Real.sqrt (quatInner x x).re := by
  rw [re_quatInner_self, Real.sqrt_sq (norm_nonneg x)]

/-- Quaternionic Cauchy--Schwarz inequality $\|\langle x, y \rangle_{\mathbb{H}}\| \le
\|x\| \|y\|$. -/
theorem norm_quatInner_le (x y : E) :
    ‖quatInner x y‖ ≤ ‖x‖ * ‖y‖ := by
  set q : ℍ := quatInner x y
  rcases eq_or_ne q 0 with hq0 | hq0
  · simp [hq0, mul_nonneg (norm_nonneg x) (norm_nonneg y)]
  · have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    set r : ℍ := ‖q‖⁻¹ • star q
    have hr_norm : ‖r‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqpos.le), norm_star,
        inv_mul_cancel₀ hqpos.ne']
    have hre : (q * r).re = ‖q‖ := by
      calc (q * r).re
          = (‖q‖⁻¹ • (q * star q)).re := by rw [mul_smul_comm]
        _ = ‖q‖⁻¹ * ‖q‖ ^ 2 := by
            rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq,
              Quaternion.re_smul, Quaternion.re_coe, smul_eq_mul]
        _ = ‖q‖ := by rw [sq, inv_mul_cancel_left₀ hqpos.ne']
    calc ‖q‖ = ⟪x <• r, y⟫_ℝ := by rw [← hre, re_quatInner_mul]
      _ ≤ ‖x <• r‖ * ‖y‖ := real_inner_le_norm (x <• r) y
      _ = ‖x‖ * ‖y‖ := by rw [norm_smul, norm_op, hr_norm, one_mul]

/-- Real scalar homogeneity in the second argument of `quatInner`. -/
@[simp, grind =]
theorem quatInner_smul_real_right (c : ℝ) (x y : E) :
    quatInner x (c • y) = c • quatInner x y := by
  have hc : c • y = y <• (c : ℍ) := by
    rw [show (c : ℍ) = c • (1 : ℍ) from (Algebra.algebraMap_eq_smul_one c),
      show y <• (c • (1 : ℍ)) = (op (c • (1 : ℍ))) • y from rfl, op_smul, smul_assoc, op_one,
      one_smul]
  rw [hc, quatInner_op_smul_right, Quaternion.star_coe, Quaternion.coe_mul_eq_smul]

/-- `quatInner` bundled as a continuous $\mathbb{R}$-bilinear map $E \to_L[\mathbb{R}]
E \to_L[\mathbb{R}] \mathbb{H}$. -/
noncomputable def quatInnerCLM : E →L[ℝ] E →L[ℝ] ℍ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (quatInner (E := E)) quatInner_add_left quatInner_smul_real_left
      quatInner_add_right quatInner_smul_real_right)
    1 fun x y ↦ by simpa using norm_quatInner_le x y

/-- Evaluation of `quatInnerCLM` at `x, y : E`. -/
@[simp, grind =]
theorem quatInnerCLM_apply (x y : E) : quatInnerCLM x y = quatInner x y :=
  rfl

/-- On $E = \mathbb{H}$ with right multiplication, $\langle a, b \rangle_{\mathbb{H}} =
\bar{b} a$. -/
@[simp, grind =]
theorem quatInner_quat (a b : ℍ) : quatInner a b = star b * a := by
  refine quat_ext_re_mul fun r ↦ ?_
  rw [re_quatInner_mul, mul_assoc, re_mul_comm_quat (star b) (a * r), ← Quaternion.inner_def]
  rfl

end Core

section Span

/-- Closed right quaternionic linear span $\bigvee_{\mathbb{H}} F =
\overline{\mathrm{span}_{\mathbb{H}^{\mathrm{op}}} F}$ of a subset $F \subseteq E$. -/
def quatClosedSpan {E : Type*} [NormedAddCommGroup E] [Module ℍᵐᵒᵖ E] [ContinuousConstSMul ℍᵐᵒᵖ E]
    (F : Set E) : Submodule ℍᵐᵒᵖ E :=
  (Submodule.span ℍᵐᵒᵖ F).topologicalClosure

/-- Definitional unfolding of `quatClosedSpan`. -/
theorem quatClosedSpan_def {E : Type*} [NormedAddCommGroup E] [Module ℍᵐᵒᵖ E]
    [ContinuousConstSMul ℍᵐᵒᵖ E] (F : Set E) :
    quatClosedSpan F = (Submodule.span ℍᵐᵒᵖ F).topologicalClosure :=
  rfl

/-- Every generating subset $F \subseteq E$ is contained in `quatClosedSpan F`. -/
theorem subset_quatClosedSpan {E : Type*} [NormedAddCommGroup E] [Module ℍᵐᵒᵖ E]
    [ContinuousConstSMul ℍᵐᵒᵖ E] (F : Set E) :
    F ⊆ (quatClosedSpan F : Set E) :=
  (Submodule.subset_span).trans (Submodule.le_topologicalClosure (Submodule.span ℍᵐᵒᵖ F))

/-- The carrier of `quatClosedSpan F` is closed in $E$. -/
theorem isClosed_quatClosedSpan {E : Type*} [NormedAddCommGroup E] [Module ℍᵐᵒᵖ E]
    [ContinuousConstSMul ℍᵐᵒᵖ E] (F : Set E) :
    IsClosed (quatClosedSpan F : Set E) :=
  (Submodule.span ℍᵐᵒᵖ F).isClosed_topologicalClosure

/-- Orthogonal-complement characterization of total closed right quaternionic span in a complete
quaternionic Hilbert space: $\bigvee_{\mathbb{H}} F = E$ if and only if the only vector
$\mathbb{H}$-orthogonal to $F$ is $0$. -/
theorem quatClosedSpan_eq_top_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [CompleteSpace E]
    (F : Set E) :
    quatClosedSpan F = ⊤ ↔ ∀ x : E, (∀ y ∈ F, quatInner y x = 0) → x = 0 := by
  have : IsBoundedSMul ℍᵐᵒᵖ E :=
    IsBoundedSMul.of_norm_smul_le fun q x ↦ (norm_smul q x).le
  have : ContinuousConstSMul ℍᵐᵒᵖ E := inferInstance
  constructor
  · intro htop x hx
    have hker : (quatClosedSpan F : Set E) ⊆ {u : E | quatInner u x = 0} := by
      rw [quatClosedSpan_def, Submodule.topologicalClosure_coe]
      refine closure_minimal ?_ (isClosed_eq ((quatInnerCLM.flip x).continuous) continuous_const)
      intro u hu
      refine Submodule.span_induction (fun y hy ↦ hx y hy) (quatInner_zero_left x)
        (fun a b _ _ ha hb ↦ by
          rw [Set.mem_ofPred_eq] at ha hb ⊢
          rw [quatInner_add_left, ha, hb, add_zero])
        (fun q a _ ha ↦ by
          rw [Set.mem_ofPred_eq] at ha ⊢
          change quatInner (a <• unop q) x = 0
          rw [quatInner_op_smul_left, ha, zero_mul]) hu
    have hx_mem : x ∈ (quatClosedSpan F : Set E) := by simp [htop]
    exact quatInner_self_eq_zero.mp (hker hx_mem)
  · intro horth
    set K : Submodule ℝ E := (quatClosedSpan F).restrictScalars ℝ
    have hK_closed : IsClosed (K : Set E) := isClosed_quatClosedSpan F
    have : CompleteSpace K := hK_closed.completeSpace_coe
    have hbot : Kᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      refine horth x fun y hy ↦ quat_ext_re_mul fun r ↦ ?_
      have hyr : y <• r ∈ K :=
        (quatClosedSpan F).smul_mem (op r) (subset_quatClosedSpan F hy)
      rw [re_quatInner_mul, zero_mul, Quaternion.re_zero]
      exact (Submodule.mem_orthogonal K x).mp hx (y <• r) hyr
    have hK_top : K = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hbot
    rw [eq_top_iff]
    intro x _
    exact (hK_top.symm ▸ trivial : x ∈ K)

end Span

section AdjointAndUnitary

section AdjointDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [CompleteSpace E]

/-- Quaternionic Hilbert-space adjoint $T^* : E \to_L[\mathbb{H}^{\mathrm{op}}] E$ of a bounded
right-linear operator $T$, constructed from the $\mathbb{R}$-Hilbert-space adjoint of
`T.restrictScalars ℝ`. -/
noncomputable def quatAdjoint (T : E →L[ℍᵐᵒᵖ] E) : E →L[ℍᵐᵒᵖ] E where
  toFun := ContinuousLinearMap.adjoint (T.restrictScalars ℝ)
  map_add' := by exact (ContinuousLinearMap.adjoint (T.restrictScalars ℝ)).map_add
  map_smul' q y := by
    refine ext_inner_left ℝ fun x ↦ ?_
    calc ⟪x, ContinuousLinearMap.adjoint (T.restrictScalars ℝ) (y <• unop q)⟫_ℝ
        = ⟪T.restrictScalars ℝ x, y <• unop q⟫_ℝ :=
          ContinuousLinearMap.adjoint_inner_right (T.restrictScalars ℝ) x (y <• unop q)
      _ = ⟪T.restrictScalars ℝ x <• star (unop q), y⟫_ℝ := by
          rw [inner_op_smul_eq_inner_op_smul_star, star_star]
      _ = ⟪T.restrictScalars ℝ (x <• star (unop q)), y⟫_ℝ := by
          rw [ContinuousLinearMap.coe_restrictScalars']
          exact congrArg (fun u ↦ ⟪u, y⟫_ℝ) (T.map_smul (op (star (unop q))) x).symm
      _ = ⟪x <• star (unop q), ContinuousLinearMap.adjoint (T.restrictScalars ℝ) y⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_right (T.restrictScalars ℝ) (x <• star (unop q))
            y).symm
      _ = ⟪x, (ContinuousLinearMap.adjoint (T.restrictScalars ℝ) y) <• unop q⟫_ℝ := by
          rw [inner_op_smul_eq_inner_op_smul_star, star_star]
  cont := by exact (ContinuousLinearMap.adjoint (T.restrictScalars ℝ)).continuous

/-- Underlying $\mathbb{R}$-operator characterization of `quatAdjoint`. -/
theorem restrictScalars_quatAdjoint (T : E →L[ℍᵐᵒᵖ] E) :
    (quatAdjoint T).restrictScalars ℝ = ContinuousLinearMap.adjoint (T.restrictScalars ℝ) := by
  ext x
  rfl

/-- Evaluation of `quatAdjoint T` agrees with
`ContinuousLinearMap.adjoint (T.restrictScalars ℝ)`. -/
theorem quatAdjoint_apply (T : E →L[ℍᵐᵒᵖ] E) (y : E) :
    quatAdjoint T y = ContinuousLinearMap.adjoint (T.restrictScalars ℝ) y :=
  rfl

/-- Fundamental adjoint identity $\langle T x, y \rangle_{\mathbb{H}} = \langle x, T^* y
\rangle_{\mathbb{H}}$. -/
@[simp, grind =]
theorem quatInner_apply_left (T : E →L[ℍᵐᵒᵖ] E) (x y : E) :
    quatInner (T x) y = quatInner x (quatAdjoint T y) := by
  refine quat_ext_re_mul fun r ↦ ?_
  rw [re_quatInner_mul, re_quatInner_mul]
  change ⟪(T x) <• r, y⟫_ℝ = ⟪x <• r, ContinuousLinearMap.adjoint (T.restrictScalars ℝ) y⟫_ℝ
  rw [← T.map_smul (op r) x]
  exact (ContinuousLinearMap.adjoint_inner_right (T.restrictScalars ℝ) (x <• r) y).symm

/-- Symmetric adjoint identity $\langle x, T y \rangle_{\mathbb{H}} = \langle T^* x, y
\rangle_{\mathbb{H}}$. -/
theorem quatInner_apply_right (T : E →L[ℍᵐᵒᵖ] E) (x y : E) :
    quatInner x (T y) = quatInner (quatAdjoint T x) y := by
  rw [quatInner_conj_symm, quatInner_apply_left, ← quatInner_conj_symm]

/-- `quatAdjoint` is involutive: $T^{**} = T$. -/
@[simp, grind =]
theorem quatAdjoint_quatAdjoint (T : E →L[ℍᵐᵒᵖ] E) :
    quatAdjoint (quatAdjoint T) = T := by
  ext x
  change ContinuousLinearMap.adjoint ((quatAdjoint T).restrictScalars ℝ) x = T x
  rw [restrictScalars_quatAdjoint]
  exact DFunLike.congr_fun (ContinuousLinearMap.adjoint_adjoint (T.restrictScalars ℝ)) x

/-- `quatAdjoint` reverses operator composition. -/
@[simp, grind =]
theorem quatAdjoint_comp (S T : E →L[ℍᵐᵒᵖ] E) :
    quatAdjoint (S.comp T) = (quatAdjoint T).comp (quatAdjoint S) := by
  ext x
  change ContinuousLinearMap.adjoint ((S.comp T).restrictScalars ℝ) x =
    ContinuousLinearMap.adjoint (T.restrictScalars ℝ)
      (ContinuousLinearMap.adjoint (S.restrictScalars ℝ) x)
  exact DFunLike.congr_fun
    (ContinuousLinearMap.adjoint_comp (S.restrictScalars ℝ) (T.restrictScalars ℝ)) x

/-- `quatAdjoint` reverses operator multiplication. -/
@[simp, grind =]
theorem quatAdjoint_mul (S T : E →L[ℍᵐᵒᵖ] E) :
    quatAdjoint (S * T) = quatAdjoint T * quatAdjoint S :=
  quatAdjoint_comp S T

/-- The adjoint of the identity operator is the identity operator. -/
@[simp, grind =]
theorem quatAdjoint_id : quatAdjoint (ContinuousLinearMap.id ℍᵐᵒᵖ E) = .id ℍᵐᵒᵖ E := by
  ext x
  change ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ E) x = x
  exact DFunLike.congr_fun ContinuousLinearMap.adjoint_id x

/-- The adjoint of `1` in `E →L[ℍᵐᵒᵖ] E` is `1`. -/
@[simp, grind =]
theorem quatAdjoint_one : quatAdjoint (1 : E →L[ℍᵐᵒᵖ] E) = 1 :=
  quatAdjoint_id

/-- `quatAdjoint` preserves addition. -/
@[simp, grind =]
theorem quatAdjoint_add (S T : E →L[ℍᵐᵒᵖ] E) :
    quatAdjoint (S + T) = quatAdjoint S + quatAdjoint T := by
  ext x
  change ContinuousLinearMap.adjoint ((S + T).restrictScalars ℝ) x =
    ContinuousLinearMap.adjoint (S.restrictScalars ℝ) x +
      ContinuousLinearMap.adjoint (T.restrictScalars ℝ) x
  exact DFunLike.congr_fun
    (map_add ContinuousLinearMap.adjoint (S.restrictScalars ℝ) (T.restrictScalars ℝ)) x

/-- `quatAdjoint` preserves `0`. -/
@[simp, grind =]
theorem quatAdjoint_zero : quatAdjoint (0 : E →L[ℍᵐᵒᵖ] E) = 0 := by
  ext x
  refine ext_inner_left ℝ fun u ↦ ?_
  change ⟪u, ContinuousLinearMap.adjoint (0 : E →L[ℝ] E) x⟫_ℝ = ⟪u, (0 : E)⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_right, zero_apply, inner_zero_left, inner_zero_right]

/-- `quatAdjoint` preserves the operator norm: $\|T^*\| = \|T\|$. -/
@[simp, grind =]
theorem norm_quatAdjoint (T : E →L[ℍᵐᵒᵖ] E) :
    ‖quatAdjoint T‖ = ‖T‖ := by
  have hle : ∀ S : E →L[ℍᵐᵒᵖ] E, ‖quatAdjoint S‖ ≤ ‖S‖ := fun S ↦ by
    refine ContinuousLinearMap.ringOpNorm_le_bound (quatAdjoint S)
      (ContinuousLinearMap.ringOpNorm_nonneg S) fun x ↦ ?_
    rcases eq_or_ne (quatAdjoint S x) 0 with hx0 | hx0
    · rw [hx0, norm_zero]
      exact mul_nonneg (ContinuousLinearMap.ringOpNorm_nonneg S) (norm_nonneg x)
    · have hpos : 0 < ‖quatAdjoint S x‖ := norm_pos_iff.mpr hx0
      have hsq : ‖quatAdjoint S x‖ ^ 2 ≤ (‖S‖ * ‖x‖) * ‖quatAdjoint S x‖ := by
        calc ‖quatAdjoint S x‖ ^ 2
            = ⟪quatAdjoint S x, quatAdjoint S x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
          _ = ⟪S.restrictScalars ℝ (quatAdjoint S x), x⟫_ℝ := by
              change ⟪quatAdjoint S x, ContinuousLinearMap.adjoint (S.restrictScalars ℝ) x⟫_ℝ = _
              exact ContinuousLinearMap.adjoint_inner_right (S.restrictScalars ℝ)
                (quatAdjoint S x) x
          _ ≤ ‖S (quatAdjoint S x)‖ * ‖x‖ := real_inner_le_norm _ _
          _ ≤ (‖S‖ * ‖quatAdjoint S x‖) * ‖x‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_ringOpNorm S _) (norm_nonneg x)
          _ = (‖S‖ * ‖x‖) * ‖quatAdjoint S x‖ := by ring
      rw [sq] at hsq
      exact le_of_mul_le_mul_right hsq hpos
  refine le_antisymm (hle T) ?_
  calc ‖T‖ = ‖quatAdjoint (quatAdjoint T)‖ := by rw [quatAdjoint_quatAdjoint]
    _ ≤ ‖quatAdjoint T‖ := hle (quatAdjoint T)

/-- Predicate for a quaternionic unitary operator $U \in L_r(E)$: $U^* U = 1$ and $U U^* = 1$. -/
def IsQuatUnitary (U : E →L[ℍᵐᵒᵖ] E) : Prop :=
  quatAdjoint U * U = 1 ∧ U * quatAdjoint U = 1

/-- Definitional unfolding of `IsQuatUnitary`. -/
theorem isQuatUnitary_def (U : E →L[ℍᵐᵒᵖ] E) :
    IsQuatUnitary U = (quatAdjoint U * U = 1 ∧ U * quatAdjoint U = 1) :=
  rfl

/-- A bounded right-linear operator $U$ is quaternionic unitary if and only if $U$ is surjective and
preserves `quatInner`. -/
theorem isQuatUnitary_iff (U : E →L[ℍᵐᵒᵖ] E) :
    IsQuatUnitary U ↔
      Function.Surjective U ∧ ∀ x y : E, quatInner (U x) (U y) = quatInner x y := by
  constructor
  · rintro ⟨hL, hR⟩
    refine ⟨fun y ↦ ⟨quatAdjoint U y, DFunLike.congr_fun hR y⟩, fun x y ↦ ?_⟩
    rw [quatInner_apply_left]
    change quatInner x ((quatAdjoint U * U) y) = quatInner x y
    rw [hL]
    rfl
  · rintro ⟨hsurj, hiso⟩
    have hL : quatAdjoint U * U = 1 := by
      ext x
      have h0 : quatInner (quatAdjoint U (U x) - x) (quatAdjoint U (U x) - x) = 0 := by
        set d := quatAdjoint U (U x) - x
        calc quatInner d d
            = quatInner (quatAdjoint U (U x)) d - quatInner x d := quatInner_sub_left _ _ _
          _ = quatInner (U x) (U d) - quatInner (U x) (U d) := by
              rw [← quatInner_apply_right, hiso x d]
          _ = 0 := sub_self _
      exact sub_eq_zero.mp (quatInner_self_eq_zero.mp h0)
    refine ⟨hL, ?_⟩
    ext y
    obtain ⟨x, rfl⟩ := hsurj y
    calc (U * quatAdjoint U) (U x)
        = U ((quatAdjoint U * U) x) := rfl
      _ = U x := by rw [hL]; rfl

end AdjointDefs

section SimilarityDefs

variable {E : Type*} [NormedAddCommGroup E] [Module ℍᵐᵒᵖ E]

/-- Quaternionic operator similarity: $Q T_1 = T_2 Q$ for an invertible bounded right-linear
operator $Q$. -/
def IsQuatSimilarOp (T₁ T₂ : E →L[ℍᵐᵒᵖ] E) : Prop :=
  ∃ Q : (E →L[ℍᵐᵒᵖ] E)ˣ, (Q : E →L[ℍᵐᵒᵖ] E) * T₁ = T₂ * (Q : E →L[ℍᵐᵒᵖ] E)

/-- Definitional unfolding of `IsQuatSimilarOp`. -/
theorem isQuatSimilarOp_def (T₁ T₂ : E →L[ℍᵐᵒᵖ] E) :
    IsQuatSimilarOp T₁ T₂ =
      ∃ Q : (E →L[ℍᵐᵒᵖ] E)ˣ, (Q : E →L[ℍᵐᵒᵖ] E) * T₁ = T₂ * (Q : E →L[ℍᵐᵒᵖ] E) :=
  rfl

/-- `IsQuatSimilarOp` is reflexive. -/
@[refl]
theorem IsQuatSimilarOp.refl (T : E →L[ℍᵐᵒᵖ] E) : IsQuatSimilarOp T T :=
  ⟨1, by simp⟩

/-- `IsQuatSimilarOp` is symmetric. -/
@[symm]
theorem IsQuatSimilarOp.symm {T₁ T₂ : E →L[ℍᵐᵒᵖ] E} (h : IsQuatSimilarOp T₁ T₂) :
    IsQuatSimilarOp T₂ T₁ := by
  obtain ⟨Q, hQ⟩ := h
  refine ⟨Q⁻¹, ?_⟩
  calc (↑Q⁻¹ : E →L[ℍᵐᵒᵖ] E) * T₂
      = (↑Q⁻¹ : E →L[ℍᵐᵒᵖ] E) * (T₂ * ↑Q) * ↑Q⁻¹ := by simp [mul_assoc]
    _ = (↑Q⁻¹ : E →L[ℍᵐᵒᵖ] E) * (↑Q * T₁) * ↑Q⁻¹ := by rw [← hQ]
    _ = T₁ * (↑Q⁻¹ : E →L[ℍᵐᵒᵖ] E) := by simp [← mul_assoc]

/-- `IsQuatSimilarOp` is transitive. -/
@[trans]
theorem IsQuatSimilarOp.trans {T₁ T₂ T₃ : E →L[ℍᵐᵒᵖ] E}
    (h₁₂ : IsQuatSimilarOp T₁ T₂) (h₂₃ : IsQuatSimilarOp T₂ T₃) :
    IsQuatSimilarOp T₁ T₃ := by
  obtain ⟨Q₁, hQ₁⟩ := h₁₂
  obtain ⟨Q₂, hQ₂⟩ := h₂₃
  refine ⟨Q₂ * Q₁, ?_⟩
  calc (↑(Q₂ * Q₁) : E →L[ℍᵐᵒᵖ] E) * T₁
      = (Q₂ : E →L[ℍᵐᵒᵖ] E) * ((Q₁ : E →L[ℍᵐᵒᵖ] E) * T₁) := by simp [mul_assoc]
    _ = ((Q₂ : E →L[ℍᵐᵒᵖ] E) * T₂) * (Q₁ : E →L[ℍᵐᵒᵖ] E) := by rw [hQ₁, mul_assoc]
    _ = T₃ * (↑(Q₂ * Q₁) : E →L[ℍᵐᵒᵖ] E) := by rw [hQ₂]; simp [mul_assoc]

/-- `IsQuatSimilarOp` is an equivalence relation on `E →L[ℍᵐᵒᵖ] E`. -/
theorem isQuatSimilarOp_equivalence : Equivalence (IsQuatSimilarOp (E := E)) :=
  ⟨IsQuatSimilarOp.refl, IsQuatSimilarOp.symm, IsQuatSimilarOp.trans⟩

end SimilarityDefs

section UnitaryEquivDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [CompleteSpace E]

/-- Quaternionic unitary equivalence: $U T_1 = T_2 U$ for a quaternionic unitary operator $U$. -/
def IsQuatUnitarilyEquiv (T₁ T₂ : E →L[ℍᵐᵒᵖ] E) : Prop :=
  ∃ U : E →L[ℍᵐᵒᵖ] E, IsQuatUnitary U ∧ U * T₁ = T₂ * U

/-- Definitional unfolding of `IsQuatUnitarilyEquiv`. -/
theorem isQuatUnitarilyEquiv_def (T₁ T₂ : E →L[ℍᵐᵒᵖ] E) :
    IsQuatUnitarilyEquiv T₁ T₂ = ∃ U : E →L[ℍᵐᵒᵖ] E, IsQuatUnitary U ∧ U * T₁ = T₂ * U :=
  rfl

/-- `IsQuatUnitarilyEquiv` is reflexive. -/
@[refl]
theorem IsQuatUnitarilyEquiv.refl (T : E →L[ℍᵐᵒᵖ] E) : IsQuatUnitarilyEquiv T T :=
  ⟨1, ⟨by simp, by simp⟩, by simp⟩

/-- `IsQuatUnitarilyEquiv` is symmetric. -/
@[symm]
theorem IsQuatUnitarilyEquiv.symm {T₁ T₂ : E →L[ℍᵐᵒᵖ] E} (h : IsQuatUnitarilyEquiv T₁ T₂) :
    IsQuatUnitarilyEquiv T₂ T₁ := by
  obtain ⟨U, ⟨hL, hR⟩, hUT⟩ := h
  refine ⟨quatAdjoint U, ⟨by simpa using hR, by simpa using hL⟩, ?_⟩
  calc quatAdjoint U * T₂
      = quatAdjoint U * (T₂ * U) * quatAdjoint U := by rw [mul_assoc, mul_assoc, hR, mul_one]
    _ = (quatAdjoint U * U) * T₁ * quatAdjoint U := by rw [← hUT]; simp [mul_assoc]
    _ = T₁ * quatAdjoint U := by rw [hL, one_mul]

/-- `IsQuatUnitarilyEquiv` is transitive. -/
@[trans]
theorem IsQuatUnitarilyEquiv.trans {T₁ T₂ T₃ : E →L[ℍᵐᵒᵖ] E}
    (h₁₂ : IsQuatUnitarilyEquiv T₁ T₂) (h₂₃ : IsQuatUnitarilyEquiv T₂ T₃) :
    IsQuatUnitarilyEquiv T₁ T₃ := by
  obtain ⟨U₁, ⟨hL₁, hR₁⟩, hU₁⟩ := h₁₂
  obtain ⟨U₂, ⟨hL₂, hR₂⟩, hU₂⟩ := h₂₃
  refine ⟨U₂ * U₁, ⟨?_, ?_⟩, ?_⟩
  · calc quatAdjoint (U₂ * U₁) * (U₂ * U₁)
        = quatAdjoint U₁ * (quatAdjoint U₂ * U₂) * U₁ := by rw [quatAdjoint_mul]; simp [mul_assoc]
      _ = 1 := by rw [hL₂, mul_one, hL₁]
  · calc (U₂ * U₁) * quatAdjoint (U₂ * U₁)
        = U₂ * (U₁ * quatAdjoint U₁) * quatAdjoint U₂ := by rw [quatAdjoint_mul]; simp [mul_assoc]
      _ = 1 := by rw [hR₁, mul_one, hR₂]
  · calc (U₂ * U₁) * T₁
        = U₂ * (U₁ * T₁) := by rw [mul_assoc]
      _ = (U₂ * T₂) * U₁ := by rw [hU₁, mul_assoc]
      _ = T₃ * (U₂ * U₁) := by rw [hU₂, mul_assoc]

/-- `IsQuatUnitarilyEquiv` is an equivalence relation on `E →L[ℍᵐᵒᵖ] E`. -/
theorem isQuatUnitarilyEquiv_equivalence : Equivalence (IsQuatUnitarilyEquiv (E := E)) :=
  ⟨IsQuatUnitarilyEquiv.refl, IsQuatUnitarilyEquiv.symm, IsQuatUnitarilyEquiv.trans⟩

/-- Quaternionic unitary equivalence implies quaternionic similarity. -/
theorem IsQuatUnitarilyEquiv.isQuatSimilarOp {T₁ T₂ : E →L[ℍᵐᵒᵖ] E}
    (h : IsQuatUnitarilyEquiv T₁ T₂) : IsQuatSimilarOp T₁ T₂ := by
  obtain ⟨U, ⟨hL, hR⟩, hU⟩ := h
  exact ⟨⟨U, quatAdjoint U, hR, hL⟩, hU⟩

end UnitaryEquivDefs

end AdjointAndUnitary

end QuatInner

section QuatL2Space

/-- Canonical separable quaternionic Hilbert space $\ell^2(\mathbb{N}, \mathbb{H})$ of
square-summable sequences of real quaternions. -/
abbrev QuatL2 : Type := lp (fun _ : ℕ ↦ ℍ) 2

/-- Right multiplication by quaternions on `QuatL2` is norm-multiplicative. -/
scoped instance instNormSMulClassQuatOpQuatL2 : NormSMulClass ℍᵐᵒᵖ QuatL2 where
  norm_smul c f := by
    have hpow : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have h1 := lp.norm_rpow_eq_tsum (E := fun _ : ℕ ↦ ℍ) hpow (c • f)
    have h2 := lp.norm_rpow_eq_tsum (E := fun _ : ℕ ↦ ℍ) hpow f
    have hsum : (fun n : ℕ ↦ ‖(c • f) n‖ ^ (2 : ℝ≥0∞).toReal) =
        fun n : ℕ ↦ (‖c‖ ^ (2 : ℝ≥0∞).toReal) * (‖f n‖ ^ (2 : ℝ≥0∞).toReal) := by
      ext n
      change ‖f n * unop c‖ ^ (2 : ℝ≥0∞).toReal = _
      rw [norm_mul, norm_unop, mul_comm ‖f n‖ ‖c‖, Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]
    rw [hsum, tsum_mul_left, ← h2, ← Real.mul_rpow (norm_nonneg c) (norm_nonneg f)] at h1
    exact (Real.rpow_left_injOn hpow.ne' (norm_nonneg (c • f))
      (mul_nonneg (norm_nonneg c) (norm_nonneg f))) h1

/-- `QuatL2` is nontrivial. -/
scoped instance instNontrivialQuatL2 : Nontrivial QuatL2 where
  exists_pair_ne := ⟨lp.single 2 0 (1 : ℍ), 0, fun h ↦ by
    have h0 := congrArg (fun f : QuatL2 ↦ f 0) h
    simp at h0⟩

/-- `QuatL2` is a separable topological space. -/
scoped instance instSeparableSpaceQuatL2 : TopologicalSpace.SeparableSpace QuatL2 := by
  let P : ∀ N : ℕ, (Fin N → ℍ) → QuatL2 :=
    fun N g ↦ ∑ i : Fin N, lp.single 2 (i : ℕ) (g i)
  have hP_cont : ∀ N : ℕ, Continuous (P N) := fun N ↦ by
    have hsum : ∀ s : Finset (Fin N), Continuous
        (fun g : Fin N → ℍ ↦ ∑ i ∈ s, (lp.single 2 (i : ℕ) (g i) : QuatL2)) := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((lp.isometry_single (E := fun _ : ℕ ↦ ℍ) (p := 2) (a : ℕ)).continuous.comp
          (continuous_apply a)).add ih
    exact hsum Finset.univ
  have hsep : TopologicalSpace.IsSeparable (⋃ N : ℕ, Set.range (P N)) :=
    TopologicalSpace.IsSeparable.iUnion fun N ↦ TopologicalSpace.isSeparable_range (hP_cont N)
  have hdense : Dense (⋃ N : ℕ, Set.range (P N)) := by
    intro f
    have hlim : Tendsto (fun N : ℕ ↦ P N (fun i : Fin N ↦ f i)) atTop (𝓝 f) := by
      have h1 := (lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top f).tendsto_sum_nat
      exact h1.congr fun N ↦ (Fin.sum_univ_eq_sum_range (fun n ↦ lp.single 2 n (f n)) N).symm
    exact mem_closure_of_tendsto hlim (Eventually.of_forall fun N ↦ Set.mem_iUnion.mpr ⟨N, _, rfl⟩)
  obtain ⟨D, hDc, hDsub⟩ := hsep
  refine ⟨⟨D, hDc, fun f ↦ ?_⟩⟩
  exact closure_minimal hDsub isClosed_closure (hdense f)

/-- Coordinate series formula $\langle x, y \rangle_{\mathbb{H}} = \sum_{n=0}^\infty
\overline{y_n}\, x_n$ on `QuatL2`. -/
theorem quatInner_quatL2 (x y : QuatL2) :
    quatInner x y = ∑' n : ℕ, star (y n) * x n := by
  have hholder : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    rw [Real.holderConjugate_iff]; norm_num
  have hsum_norm : Summable (fun n : ℕ ↦ ‖star (y n) * x n‖) := by
    simpa [norm_mul, norm_star, mul_comm] using lp.summable_mul hholder x y
  have hsum : Summable (fun n : ℕ ↦ star (y n) * x n) := hsum_norm.of_norm
  refine quat_ext_re_mul fun r ↦ ?_
  let φ : ℍ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun q ↦ (q * r).re
          map_add' := fun a b ↦ by rw [add_mul, Quaternion.re_add]
          map_smul' := fun c a ↦ by
            rw [smul_mul_assoc, Quaternion.re_smul, RingHom.id_apply, smul_eq_mul] }
      cont := Quaternion.continuous_re.comp (continuous_id.mul continuous_const) }
  have hφ_tsum : φ (∑' n : ℕ, star (y n) * x n) = ∑' n : ℕ, φ (star (y n) * x n) :=
    φ.map_tsum hsum
  change φ (quatInner x y) = φ (∑' n : ℕ, star (y n) * x n)
  rw [hφ_tsum]
  change (quatInner x y * r).re = ∑' n : ℕ, (star (y n) * x n * r).re
  rw [re_quatInner_mul, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  change (x n * r * star (y n)).re = (star (y n) * x n * r).re
  calc (x n * r * star (y n)).re
      = (x n * (r * star (y n))).re := by rw [mul_assoc]
    _ = (r * star (y n) * x n).re := re_mul_comm_quat _ _
    _ = (r * (star (y n) * x n)).re := by rw [mul_assoc]
    _ = (star (y n) * x n * r).re := re_mul_comm_quat _ _

/-- Canonical countable orthonormal basis vectors $e_n = \mathrm{single}_2(n, 1)$ of `QuatL2`. -/
noncomputable def quatL2Basis (n : ℕ) : QuatL2 :=
  lp.single 2 n (1 : ℍ)

/-- Definitional unfolding of `quatL2Basis`. -/
theorem quatL2Basis_def (n : ℕ) : quatL2Basis n = lp.single 2 n (1 : ℍ) :=
  rfl

/-- Evaluation of `quatL2Basis n` at coordinate `m`. -/
@[simp, grind =]
theorem quatL2Basis_apply (n m : ℕ) :
    quatL2Basis n m = if m = n then (1 : ℍ) else 0 := by
  rw [quatL2Basis_def, lp.single_apply]
  by_cases h : m = n <;> simp [h]

/-- Coordinate inner product $\langle x, e_n \rangle_{\mathbb{H}} = x_n$ in `QuatL2`. -/
@[simp, grind =]
theorem quatInner_left_quatL2Basis (x : QuatL2) (n : ℕ) :
    quatInner x (quatL2Basis n) = x n := by
  rw [quatInner_quatL2]
  have hsingle : (∑' m : ℕ, star (quatL2Basis n m) * x m) = star (quatL2Basis n n) * x n := by
    refine tsum_eq_single n (fun m hm ↦ ?_)
    simp [hm]
  rw [hsingle, quatL2Basis_apply]
  simp

/-- Coordinate inner product $\langle e_n, x \rangle_{\mathbb{H}} = \overline{x_n}$ in `QuatL2`. -/
@[simp, grind =]
theorem quatInner_quatL2Basis_left (n : ℕ) (x : QuatL2) :
    quatInner (quatL2Basis n) x = star (x n) := by
  rw [quatInner_conj_symm, quatInner_left_quatL2Basis]

/-- Orthonormality of `quatL2Basis`: $\langle e_m, e_n \rangle_{\mathbb{H}} = \delta_{m,n}$. -/
@[grind =]
theorem quatInner_quatL2Basis (m n : ℕ) :
    quatInner (quatL2Basis m) (quatL2Basis n) = if m = n then (1 : ℍ) else 0 := by
  rw [quatInner_left_quatL2Basis, quatL2Basis_apply]
  by_cases h : m = n <;> simp [h, eq_comm]

/-- Norm of each canonical basis vector `quatL2Basis n` is `1`. -/
@[simp, grind =]
theorem norm_quatL2Basis (n : ℕ) : ‖quatL2Basis n‖ = 1 := by
  rw [quatL2Basis_def, lp.norm_single (by norm_num), norm_one]

/-- The closed right quaternionic span of `Set.range quatL2Basis` is the entire space `QuatL2`. -/
theorem quatClosedSpan_range_quatL2Basis :
    quatClosedSpan (Set.range quatL2Basis) = ⊤ := by
  rw [quatClosedSpan_eq_top_iff]
  intro x hx
  refine lp.ext (funext fun n ↦ ?_)
  have h0 := hx (quatL2Basis n) ⟨n, rfl⟩
  rw [quatInner_quatL2Basis_left, star_eq_zero] at h0
  exact h0

end QuatL2Space

end Papers.arxiv_2510_19523
