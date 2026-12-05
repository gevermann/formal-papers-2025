module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolf-Dieter Richter, "More about solutions
   of quadratic equations", arXiv:2506.20429 (v1), https://arxiv.org/abs/2506.20429v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Star
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2506_20429.CircularVariables

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Circles and Positively Homogeneous Star-Shaped Functionals

Formalization of generalized circular vector multiplication and quadratic equations on
$\mathbb{R}^2$ with respect to positively homogeneous star-shaped functionals (phs-functionals)
from Wolf-Dieter Richter, *More about solutions of quadratic equations* (`arXiv:2506.20429v1`).

## Main declarations

- `PhsFunctional`, `unitDisc`, `genUnitCircle`, `starConvex_unitDisc`: positively homogeneous
  star-shaped functionals $\Phi : \mathbb{R}^2 \to [0, \infty)$ whose unit disc
  $\{z : \Phi(z) \le 1\}$ contains $\mathfrak{o}$ in its interior and is star-shaped with
  respect to $\mathfrak{o}$, together with `FunLike`, `@[ext]`, and `@[simp]` API.
- `euclideanPhsFunctional`, `weightedSupPhsFunctional`, `rescaledEuclidPhsFunctional`,
  `asymmetricEuclidPhsFunctional`, `asymmetricEuclidPhsFunctional_continuous`,
  `asymmetricEuclidPhsFunctional_add_le`: canonical Euclidean, symmetric unit-normalized
  non-Euclidean, rescaled, and continuous subadditive asymmetric Randers phs-functional instances.
- `genMul`, `genSq`, `quadRatio`, `genQuadratic`, `exists_not_genMul_add`,
  `genMul_add_of_nonneg_smul`, `genMul_add_weak_distrib`: generalized vector multiplication
  $z_1 \circ_{\Phi} z_2$, generalized squaring $z^{\circ 2}$, quadratic ratio $Q(z)$,
  generalized quadratic polynomial $f(z) = z^{\circ 2} \oplus p \cdot z \oplus q \cdot \mathbf{1}$,
  failure of general distributivity, collinear ray distributivity, and Hankel--Richter weak
  distributivity.
- `genQuadratic_sol_off_realAxis`, `quadRatio_gt_discrim_ratio_of_sol_off_realAxis`,
  `quadRatio_ge_discrim_ratio_of_sol_off_realAxis`, `quadRatio_smul_unitVec_pos`,
  `quadRatio_smul_unitVec_neg`, `quadRatio_smul_unitVec_eq_one`, `genQuadratic_sol_on_realAxis`:
  Cartesian solution locus off and on the horizontal coordinate axis, with explicit
  counterexamples `counterexample_quadRatio_realAxis_ne_one`,
  `counterexample_genQuadratic_realAxis_unnormalized`, and
  `counterexample_genQuadratic_realAxis_asymmetric`.
- `polarNorm`, `polarQuadRatio`, `quadRatio_polar`, `genQuadratic_polar`,
  `genQuadratic_polar_of_mem_Ico`, `polarQuadRatio_euclideanPhsFunctional`,
  `genQuadratic_polar_euclideanPhsFunctional`, `genQuadratic_polar_euclideanPhsFunctional_full`,
  `exists_nonEuclidean_genQuadratic_off_realAxis_witness`: polar coordinate representation of
  solutions in generalized circles, reduction to the Euclidean circular case, and non-Euclidean
  off-axis non-vacuity witness.

## Source correspondence

- Positively homogeneous star-shaped functionals and generalized circles (`Mult2`, `Null3`):
  `PhsFunctional`, `unitDisc`, `genUnitCircle`, `starConvex_unitDisc`, `genMul`, `genSq`,
  `quadRatio`, `genQuadratic`, `exists_not_genMul_add`, `genMul_add_of_nonneg_smul`,
  `genMul_add_weak_distrib`.
- Cartesian solution locus off and on the real axis: `genQuadratic_sol_off_realAxis`,
  `quadRatio_gt_discrim_ratio_of_sol_off_realAxis`,
  `quadRatio_ge_discrim_ratio_of_sol_off_realAxis`, `quadRatio_smul_unitVec_pos`,
  `quadRatio_smul_unitVec_neg`, `quadRatio_smul_unitVec_eq_one`, `genQuadratic_sol_on_realAxis`.
- Polar coordinate representation (`4.5`, `4.6`, Remark 3): `polarNorm`, `polarQuadRatio`,
  `quadRatio_polar`, `genQuadratic_polar`, `genQuadratic_polar_of_mem_Ico`,
  `polarQuadRatio_euclideanPhsFunctional`, `genQuadratic_polar_euclideanPhsFunctional`,
  `genQuadratic_polar_euclideanPhsFunctional_full`,
  `exists_nonEuclidean_genQuadratic_off_realAxis_witness`.

## Formalization Notes

- In the source preprint (`arXiv:2506.20429v1`), the homogeneity law
  $(\lambda z_1) \circ (\mu z_2) = (\lambda \mu) z_1 \circ z_2$ is stated for arbitrary real
  scalars $\lambda, \mu \in \mathbb{R}$, which holds for $\lambda, \mu \ge 0$ in general
  (`genMul_smul_nonneg`) and for all $\lambda, \mu \in \mathbb{R}$ when $\Phi$ is symmetric
  (`genMul_smul_of_symmetric`), but fails for negative scalars when $\Phi$ is asymmetric.
- In the source preprint (`arXiv:2506.20429v1`), the real-axis reduction claims $Q((x, 0)^T) = 1$
  for every phs-functional and concludes that real-axis solutions satisfy $x^2 + p x + q = 0$.
  For general phs-functionals, $Q((x, 0)^T) = \Phi(\mathbf{1})$ for $x > 0$
  (`quadRatio_smul_unitVec_pos`) and $Q((x, 0)^T) = \Phi(-\mathbf{1})^2 / \Phi(\mathbf{1})$ for
  $x < 0$ (`quadRatio_smul_unitVec_neg`), so the reduction requires $\Phi(\mathbf{1}) = 1$ and
  $\Phi(-\mathbf{1}) = 1$ (`genQuadratic_sol_on_realAxis`), as witnessed by
  `counterexample_quadRatio_realAxis_ne_one`, `counterexample_genQuadratic_realAxis_unnormalized`,
  and `counterexample_genQuadratic_realAxis_asymmetric`.
-/

@[expose] public section

namespace Papers.arxiv_2506_20429

section PhsFunctionals

/-- Positively homogeneous star-shaped functional (phs-functional)
$\Phi : \mathbb{R}^2 \to [0, \infty)$ whose unit disc $\{z \in \mathbb{R}^2 : \Phi(z) \le 1\}$
contains $\mathfrak{o}$ in its interior. -/
structure PhsFunctional where
  /-- Underlying real-valued functional on $\mathbb{R}^2$. -/
  toFun : Vec2 → ℝ
  /-- Nonnegativity of $\Phi(z)$ for all $z \in \mathbb{R}^2$. -/
  nonneg' : ∀ z, 0 ≤ toFun z
  /-- Strict positivity of $\Phi(z)$ for all nonzero $z \in \mathbb{R}^2$. -/
  pos_of_ne_zero' : ∀ z, z ≠ 0 → 0 < toFun z
  /-- Positive homogeneity $\Phi(c \cdot z) = c \Phi(z)$ for $c \ge 0$ and $z \in \mathbb{R}^2$. -/
  map_smul_nonneg' : ∀ (c : ℝ) (z : Vec2), 0 ≤ c → toFun (c • z) = c * toFun z
  /-- The origin $\mathfrak{o}$ lies in the interior of $\{z : \Phi(z) \le 1\}$. -/
  zero_mem_interior_unitDisc' : (0 : Vec2) ∈ interior {z | toFun z ≤ 1}

instance : FunLike PhsFunctional Vec2 ℝ where
  coe := PhsFunctional.toFun
  coe_injective Φ Ψ h := by cases Φ; cases Ψ; congr

/-- Unit disc $B_{\Phi} = \{z \in \mathbb{R}^2 : \Phi(z) \le 1\}$ of a phs-functional $\Phi$. -/
def unitDisc (Φ : PhsFunctional) : Set Vec2 := {z | Φ z ≤ 1}

/-- Definitional unfolding of `unitDisc`. -/
theorem unitDisc_def (Φ : PhsFunctional) : unitDisc Φ = {z | Φ z ≤ 1} := rfl

/-- Membership characterization for `unitDisc Φ`. -/
@[simp, grind =]
theorem mem_unitDisc_iff (Φ : PhsFunctional) (z : Vec2) : z ∈ unitDisc Φ ↔ Φ z ≤ 1 := Iff.rfl

/-- Generalized unit circle $S_{\Phi} = \{z \in \mathbb{R}^2 : \Phi(z) = 1\}$ of a
phs-functional $\Phi$. -/
def genUnitCircle (Φ : PhsFunctional) : Set Vec2 := {z | Φ z = 1}

/-- Definitional unfolding of `genUnitCircle`. -/
theorem genUnitCircle_def (Φ : PhsFunctional) : genUnitCircle Φ = {z | Φ z = 1} := rfl

/-- Membership characterization for `genUnitCircle Φ`. -/
@[simp, grind =]
theorem mem_genUnitCircle_iff (Φ : PhsFunctional) (z : Vec2) : z ∈ genUnitCircle Φ ↔ Φ z = 1 :=
  Iff.rfl

namespace PhsFunctional

/-- Coercion of a `PhsFunctional` constructed via `PhsFunctional.mk` reduces to its underlying
function. -/
@[simp]
theorem coe_mk (f : Vec2 → ℝ) (hnonneg : ∀ z, 0 ≤ f z) (hpos : ∀ z, z ≠ 0 → 0 < f z)
    (hsmul : ∀ (c : ℝ) (z : Vec2), 0 ≤ c → f (c • z) = c * f z)
    (hint : (0 : Vec2) ∈ interior {z | f z ≤ 1}) :
    ((⟨f, hnonneg, hpos, hsmul, hint⟩ : PhsFunctional) : Vec2 → ℝ) = f := rfl

/-- Extensionality for `PhsFunctional`s: two phs-functionals are equal if they agree pointwise. -/
@[ext]
theorem ext {Φ Ψ : PhsFunctional} (h : ∀ z, Φ z = Ψ z) : Φ = Ψ := DFunLike.ext Φ Ψ h

/-- Positive homogeneity of a `PhsFunctional` for nonnegative real scalars. -/
@[simp]
theorem map_smul_nonneg (Φ : PhsFunctional) {c : ℝ} (hc : 0 ≤ c) (z : Vec2) :
    Φ (c • z) = c * Φ z :=
  Φ.map_smul_nonneg' c z hc

/-- Every `PhsFunctional` vanishes at the origin $\mathfrak{o} = (0, 0)^T$. -/
@[simp]
theorem map_zero (Φ : PhsFunctional) : Φ 0 = 0 := by
  have h := Φ.map_smul_nonneg le_rfl (0 : Vec2)
  simpa using h

/-- Nonnegativity $\Phi(z) \ge 0$ of a `PhsFunctional` on $\mathbb{R}^2$. -/
@[simp]
theorem nonneg (Φ : PhsFunctional) (z : Vec2) : 0 ≤ Φ z := Φ.nonneg' z

/-- Strict positivity $\Phi(z) > 0$ for every nonzero vector $z \neq \mathfrak{o}$. -/
theorem pos_of_ne_zero (Φ : PhsFunctional) {z : Vec2} (hz : z ≠ 0) : 0 < Φ z :=
  Φ.pos_of_ne_zero' z hz

/-- Equivalence between strict positivity $\Phi(z) > 0$ and $z \neq \mathfrak{o}$. -/
@[simp]
theorem pos_iff_ne_zero (Φ : PhsFunctional) (z : Vec2) : 0 < Φ z ↔ z ≠ 0 :=
  ⟨fun hpos hz ↦ by subst hz; simp at hpos, Φ.pos_of_ne_zero⟩

/-- Equivalence between vanishing $\Phi(z) = 0$ and $z = \mathfrak{o}$. -/
@[simp]
theorem eq_zero_iff (Φ : PhsFunctional) (z : Vec2) : Φ z = 0 ↔ z = 0 :=
  ⟨fun hzero ↦ by_contra fun hz ↦ (Φ.pos_of_ne_zero hz).ne' hzero, fun hz ↦ hz ▸ Φ.map_zero⟩

/-- The origin $\mathfrak{o}$ lies in the interior of the unit disc `unitDisc Φ`. -/
@[simp]
theorem zero_mem_interior_unitDisc (Φ : PhsFunctional) : (0 : Vec2) ∈ interior (unitDisc Φ) :=
  Φ.zero_mem_interior_unitDisc'

/-- Full homogeneity $\Phi(c \cdot z) = |c| \Phi(z)$ for all $c \in \mathbb{R}$ when $\Phi$ is
symmetric ($\Phi(-w) = \Phi(w)$). -/
theorem map_smul_of_symmetric (Φ : PhsFunctional) (hsym : ∀ w, Φ (-w) = Φ w) (c : ℝ) (z : Vec2) :
    Φ (c • z) = |c| * Φ z := by
  rcases le_total 0 c with hc | hc
  · rw [Φ.map_smul_nonneg hc z, abs_of_nonneg hc]
  · have hsmul : c • z = -((-c) • z) := by rw [neg_smul, neg_neg]
    rw [hsmul, hsym, Φ.map_smul_nonneg (neg_nonneg.mpr hc) z, abs_of_nonpos hc]

end PhsFunctional

/-- The unit disc `unitDisc Φ` of any phs-functional $\Phi$ is star-shaped with respect to the
interior point $\mathfrak{o} = (0, 0)^T$. -/
theorem starConvex_unitDisc (Φ : PhsFunctional) : StarConvex ℝ (0 : Vec2) (unitDisc Φ) := by
  intro y hy a b ha hb hab
  rw [mem_unitDisc_iff] at hy ⊢
  rw [smul_zero, zero_add, Φ.map_smul_nonneg hb y]
  exact (mul_le_mul_of_nonneg_left hy hb).trans (by linarith)

/-- Canonical Euclidean phs-functional $\Phi_2(z) = \|z\|_2$ on $\mathbb{R}^2$. -/
noncomputable def euclideanPhsFunctional : PhsFunctional where
  toFun := fun z ↦ ‖z‖
  nonneg' := fun z ↦ norm_nonneg z
  pos_of_ne_zero' := fun z hz ↦ norm_pos_iff.mpr hz
  map_smul_nonneg' := fun c z hc ↦ by rw [norm_smul, Real.norm_of_nonneg hc]
  zero_mem_interior_unitDisc' := by
    refine mem_interior_iff_mem_nhds.mpr (Metric.nhds_basis_ball.mem_iff.mpr ⟨1, zero_lt_one, ?_⟩)
    intro z hz; rw [Metric.mem_ball, dist_zero_right] at hz; exact hz.le

/-- Pointwise evaluation of `euclideanPhsFunctional`. -/
@[simp]
theorem euclideanPhsFunctional_apply (z : Vec2) : euclideanPhsFunctional z = ‖z‖ := rfl

/-- Normalization of `euclideanPhsFunctional` on `unitVec`. -/
theorem euclideanPhsFunctional_unitVec : euclideanPhsFunctional unitVec = 1 := norm_unitVec

/-- Identification of the generalized unit circle of `euclideanPhsFunctional` with the Euclidean
unit circle `euclidCircle 1`. -/
theorem genUnitCircle_euclideanPhsFunctional :
    genUnitCircle euclideanPhsFunctional = euclidCircle 1 := by
  ext z
  rw [mem_genUnitCircle_iff, euclideanPhsFunctional_apply, mem_euclidCircle_iff, one_pow,
    ← sq_eq_sq₀ (norm_nonneg z) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]

/-- Symmetric unit-normalized non-Euclidean phs-functional
$\Phi_{\infty, w}(x, y) = \max(|x|, 2|y|)$ whose unit disc is an axis-aligned rectangle. -/
noncomputable def weightedSupPhsFunctional : PhsFunctional where
  toFun := fun z ↦ max |z 0| (2 * |z 1|)
  nonneg' := fun z ↦ le_max_of_le_left (abs_nonneg (z 0))
  pos_of_ne_zero' := by
    intro z hz
    by_cases h0 : z 0 = 0
    · exact lt_max_of_lt_right (mul_pos zero_lt_two (abs_pos.mpr fun h1 ↦ hz (vec2_ext h0 h1)))
    · exact lt_max_of_lt_left (abs_pos.mpr h0)
  map_smul_nonneg' := by
    intro c z hc
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    rw [← mul_assoc, mul_comm 2 c, mul_assoc, ← mul_max_of_nonneg _ _ hc]
  zero_mem_interior_unitDisc' := by
    refine mem_interior_iff_mem_nhds.mpr
      (Metric.nhds_basis_ball.mem_iff.mpr ⟨1 / 2, by norm_num, ?_⟩)
    intro z hz; rw [Metric.mem_ball, dist_zero_right] at hz
    have h0 : |z 0| < 1 / 2 := lt_of_le_of_lt (PiLp.norm_apply_le z 0) hz
    have h1 : |z 1| < 1 / 2 := lt_of_le_of_lt (PiLp.norm_apply_le z 1) hz
    exact max_le (h0.le.trans (by norm_num))
      ((mul_le_mul_of_nonneg_left h1.le zero_le_two).trans (by norm_num))

/-- Pointwise evaluation of `weightedSupPhsFunctional`. -/
@[simp]
theorem weightedSupPhsFunctional_apply (z : Vec2) :
    weightedSupPhsFunctional z = max |z 0| (2 * |z 1|) := rfl

/-- Symmetry of `weightedSupPhsFunctional` under negation. -/
theorem weightedSupPhsFunctional_symmetric (z : Vec2) :
    weightedSupPhsFunctional (-z) = weightedSupPhsFunctional z := by simp

/-- Normalization of `weightedSupPhsFunctional` on `unitVec`. -/
theorem weightedSupPhsFunctional_unitVec : weightedSupPhsFunctional unitVec = 1 := by simp

/-- `weightedSupPhsFunctional` differs from `euclideanPhsFunctional` on `imagVec`. -/
theorem weightedSupPhsFunctional_ne_euclidean :
    weightedSupPhsFunctional imagVec ≠ euclideanPhsFunctional imagVec := by simp

/-- Positively rescaled Euclidean phs-functional $\Phi_c(z) = c \|z\|_2$ for $c > 0$. -/
noncomputable def rescaledEuclidPhsFunctional (c : ℝ) (hc : 0 < c) : PhsFunctional where
  toFun := fun z ↦ c * ‖z‖
  nonneg' := fun z ↦ mul_nonneg hc.le (norm_nonneg z)
  pos_of_ne_zero' := fun z hz ↦ mul_pos hc (norm_pos_iff.mpr hz)
  map_smul_nonneg' := fun a z ha ↦ by rw [norm_smul, Real.norm_of_nonneg ha]; ring
  zero_mem_interior_unitDisc' := by
    refine mem_interior_iff_mem_nhds.mpr
      (Metric.nhds_basis_ball.mem_iff.mpr ⟨c⁻¹, inv_pos.mpr hc, ?_⟩)
    intro z hz; rw [Metric.mem_ball, dist_zero_right] at hz
    have hlt : c * ‖z‖ < c * c⁻¹ := mul_lt_mul_of_pos_left hz hc
    rw [mul_inv_cancel₀ hc.ne'] at hlt; exact hlt.le

/-- Pointwise evaluation of `rescaledEuclidPhsFunctional c hc`. -/
@[simp]
theorem rescaledEuclidPhsFunctional_apply (c : ℝ) (hc : 0 < c) (z : Vec2) :
    rescaledEuclidPhsFunctional c hc z = c * ‖z‖ := rfl

/-- Continuous, subadditive, strictly convex asymmetric Randers phs-functional
$\Phi_{\mathrm{as}}(z) = \frac{3}{2}\|z\|_2 - \frac{1}{2} z_0$, satisfying
$\Phi_{\mathrm{as}}(\mathbf{1}) = 1$ and $\Phi_{\mathrm{as}}(-\mathbf{1}) = 2$. -/
noncomputable def asymmetricEuclidPhsFunctional : PhsFunctional where
  toFun := fun z ↦ (3 / 2 : ℝ) * ‖z‖ - (1 / 2 : ℝ) * z 0
  nonneg' := fun z ↦ by
    have h0 : z 0 ≤ ‖z‖ := (le_abs_self (z 0)).trans (PiLp.norm_apply_le z 0)
    have hnorm : 0 ≤ ‖z‖ := norm_nonneg z
    linarith
  pos_of_ne_zero' := fun z hz ↦ by
    have h0 : z 0 ≤ ‖z‖ := (le_abs_self (z 0)).trans (PiLp.norm_apply_le z 0)
    have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    linarith
  map_smul_nonneg' := by
    intro c z hc
    have hsmul : (c • z) 0 = c * z 0 := rfl
    rw [hsmul, norm_smul, Real.norm_of_nonneg hc]
    ring
  zero_mem_interior_unitDisc' := by
    refine mem_interior_iff_mem_nhds.mpr
      (Metric.nhds_basis_ball.mem_iff.mpr ⟨1 / 2, by norm_num, ?_⟩)
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have h0 : -‖z‖ ≤ z 0 := (abs_le.mp (PiLp.norm_apply_le z 0)).1
    change (3 / 2 : ℝ) * ‖z‖ - (1 / 2 : ℝ) * z 0 ≤ 1
    linarith

/-- Pointwise evaluation of `asymmetricEuclidPhsFunctional`. -/
theorem asymmetricEuclidPhsFunctional_apply (z : Vec2) :
    asymmetricEuclidPhsFunctional z = (3 / 2 : ℝ) * ‖z‖ - (1 / 2 : ℝ) * z 0 := rfl

/-- Continuity of `asymmetricEuclidPhsFunctional` on $\mathbb{R}^2$. -/
theorem asymmetricEuclidPhsFunctional_continuous :
    Continuous asymmetricEuclidPhsFunctional := by
  have hcoord : Continuous (fun z : Vec2 ↦ z 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hfun : (asymmetricEuclidPhsFunctional : Vec2 → ℝ) =
      fun z ↦ (3 / 2 : ℝ) * ‖z‖ - (1 / 2 : ℝ) * z 0 := rfl
  rw [hfun]
  exact (continuous_const.mul continuous_norm).sub (continuous_const.mul hcoord)

/-- Subadditivity of `asymmetricEuclidPhsFunctional` on $\mathbb{R}^2$. -/
theorem asymmetricEuclidPhsFunctional_add_le (z₁ z₂ : Vec2) :
    asymmetricEuclidPhsFunctional (z₁ + z₂) ≤
      asymmetricEuclidPhsFunctional z₁ + asymmetricEuclidPhsFunctional z₂ := by
  simp only [asymmetricEuclidPhsFunctional_apply, PiLp.add_apply]
  have htri : ‖z₁ + z₂‖ ≤ ‖z₁‖ + ‖z₂‖ := norm_add_le z₁ z₂
  linarith

/-- `asymmetricEuclidPhsFunctional` is normalized to $1$ on `unitVec`. -/
@[simp]
theorem asymmetricEuclidPhsFunctional_unitVec : asymmetricEuclidPhsFunctional unitVec = 1 := by
  rw [asymmetricEuclidPhsFunctional_apply, norm_unitVec, unitVec_zero]
  norm_num

/-- `asymmetricEuclidPhsFunctional` evaluates to $2$ on `-unitVec`. -/
@[simp]
theorem asymmetricEuclidPhsFunctional_neg_unitVec :
    asymmetricEuclidPhsFunctional (-unitVec) = 2 := by
  rw [asymmetricEuclidPhsFunctional_apply, norm_neg, norm_unitVec, PiLp.neg_apply, unitVec_zero]
  norm_num

end PhsFunctionals

section GeneralizedMultiplication

/-- Generalized vector-valued product
$z_1 \circ_{\Phi} z_2 = \frac{\Phi(z_1) \Phi(z_2)}{\Phi(z_1 \circledast z_2)} (z_1 \circledast z_2)$
with respect to a phs-functional $\Phi$. -/
noncomputable def genMul (Φ : PhsFunctional) (z₁ z₂ : Vec2) : Vec2 :=
  ((Φ z₁ * Φ z₂) / Φ (circularMul z₁ z₂)) • circularMul z₁ z₂

/-- Definitional unfolding of `genMul`. -/
theorem genMul_def (Φ : PhsFunctional) (z₁ z₂ : Vec2) :
    genMul Φ z₁ z₂ = ((Φ z₁ * Φ z₂) / Φ (circularMul z₁ z₂)) • circularMul z₁ z₂ := rfl

/-- Generalized vector squaring $z^{\circ 2} = z \circ_{\Phi} z$ with respect to $\Phi$. -/
noncomputable def genSq (Φ : PhsFunctional) (z : Vec2) : Vec2 := genMul Φ z z

/-- Definitional unfolding of `genSq`. -/
theorem genSq_def (Φ : PhsFunctional) (z : Vec2) : genSq Φ z = genMul Φ z z := rfl

/-- Quadratic ratio $Q_{\Phi}(z) = \Phi(z)^2 / \Phi(z^{\circledast 2})$ associated with a
phs-functional $\Phi$. -/
noncomputable def quadRatio (Φ : PhsFunctional) (z : Vec2) : ℝ := (Φ z) ^ 2 / Φ (circularSq z)

/-- Definitional unfolding of `quadRatio`. -/
theorem quadRatio_def (Φ : PhsFunctional) (z : Vec2) :
    quadRatio Φ z = (Φ z) ^ 2 / Φ (circularSq z) := rfl

/-- Generalized quadratic vector polynomial
$f_{\Phi}(z) = z^{\circ 2} \oplus p \cdot z \oplus q \cdot \mathbf{1}$ on $\mathbb{R}^2$. -/
noncomputable def genQuadratic (Φ : PhsFunctional) (p q : ℝ) (z : Vec2) : Vec2 :=
  genSq Φ z + p • z + q • unitVec

/-- Definitional unfolding of `genQuadratic`. -/
theorem genQuadratic_def (Φ : PhsFunctional) (p q : ℝ) (z : Vec2) :
    genQuadratic Φ p q z = genSq Φ z + p • z + q • unitVec := rfl

/-- Left zero absorption $\mathfrak{o} \circ_{\Phi} z = \mathfrak{o}$. -/
@[simp]
theorem zero_genMul (Φ : PhsFunctional) (z : Vec2) : genMul Φ 0 z = 0 := by simp [genMul_def]

/-- Right zero absorption $z \circ_{\Phi} \mathfrak{o} = \mathfrak{o}$. -/
@[simp]
theorem genMul_zero (Φ : PhsFunctional) (z : Vec2) : genMul Φ z 0 = 0 := by simp [genMul_def]

/-- Vanishing of generalized squaring at the origin $\mathfrak{o}^{\circ 2} = \mathfrak{o}$. -/
@[simp]
theorem genSq_zero (Φ : PhsFunctional) : genSq Φ 0 = 0 := by simp [genSq_def]

/-- Value of `quadRatio` at the origin $\mathfrak{o}$ under totalized division. -/
@[simp]
theorem quadRatio_zero (Φ : PhsFunctional) : quadRatio Φ 0 = 0 := by simp [quadRatio_def]

/-- For the Euclidean phs-functional, `genMul` coincides with `circularMul`. -/
theorem genMul_euclideanPhsFunctional (z₁ z₂ : Vec2) :
    genMul euclideanPhsFunctional z₁ z₂ = circularMul z₁ z₂ := by
  rcases eq_or_ne z₁ 0 with rfl | hz₁; · simp
  rcases eq_or_ne z₂ 0 with rfl | hz₂; · simp
  have hnorm : ‖circularMul z₁ z₂‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ by
    rcases (circularMul_eq_zero_iff z₁ z₂).mp h with rfl | rfl <;> contradiction
  simp only [genMul_def, euclideanPhsFunctional_apply, ← norm_circularMul, div_self hnorm, one_smul]

/-- For the Euclidean phs-functional, `genQuadratic` coincides with `circularQuadratic`. -/
theorem genQuadratic_euclideanPhsFunctional (p q : ℝ) (z : Vec2) :
    genQuadratic euclideanPhsFunctional p q z = circularQuadratic p q z := by
  rw [genQuadratic_def, genSq_def, genMul_euclideanPhsFunctional, ← circularSq_def,
    circularQuadratic_def]

/-- Commutativity $z_1 \circ_{\Phi} z_2 = z_2 \circ_{\Phi} z_1$ for every phs-functional $\Phi$. -/
theorem genMul_comm (Φ : PhsFunctional) (z₁ z₂ : Vec2) : genMul Φ z₁ z₂ = genMul Φ z₂ z₁ := by
  rw [genMul_def, genMul_def, mul_comm (Φ z₁) (Φ z₂), circularMul_comm z₁ z₂]

/-- Absence of nonzero zero divisors for `genMul`: $z_1 \circ_{\Phi} z_2 = \mathfrak{o}$ if and
only if $z_1 = \mathfrak{o}$ or $z_2 = \mathfrak{o}$. -/
theorem genMul_eq_zero_iff (Φ : PhsFunctional) (z₁ z₂ : Vec2) :
    genMul Φ z₁ z₂ = 0 ↔ z₁ = 0 ∨ z₂ = 0 := by
  constructor
  · intro h
    by_contra hne
    rcases not_or.mp hne with ⟨hz₁, hz₂⟩
    have hcmul : circularMul z₁ z₂ ≠ 0 := by
      rw [Ne, circularMul_eq_zero_iff]; exact not_or.mpr ⟨hz₁, hz₂⟩
    have hsc : (Φ z₁ * Φ z₂) / Φ (circularMul z₁ z₂) ≠ 0 :=
      div_ne_zero (mul_ne_zero (Φ.pos_of_ne_zero hz₁).ne' (Φ.pos_of_ne_zero hz₂).ne')
        (Φ.pos_of_ne_zero hcmul).ne'
    rw [genMul_def, smul_eq_zero] at h
    exact h.elim hsc hcmul
  · rintro (rfl | rfl) <;> simp

/-- Closure of the generalized unit circle `genUnitCircle Φ` under `genMul`. -/
theorem genMul_mem_genUnitCircle {Φ : PhsFunctional} {z₁ z₂ : Vec2}
    (hz₁ : z₁ ∈ genUnitCircle Φ) (hz₂ : z₂ ∈ genUnitCircle Φ) :
    genMul Φ z₁ z₂ ∈ genUnitCircle Φ := by
  rw [mem_genUnitCircle_iff] at hz₁ hz₂ ⊢
  have hne₁ : z₁ ≠ 0 := fun h ↦ by simp [h] at hz₁
  have hne₂ : z₂ ≠ 0 := fun h ↦ by simp [h] at hz₂
  have hcmul : circularMul z₁ z₂ ≠ 0 := by
    rw [Ne, circularMul_eq_zero_iff]; exact not_or.mpr ⟨hne₁, hne₂⟩
  have hpos : 0 < Φ (circularMul z₁ z₂) := Φ.pos_of_ne_zero hcmul
  rw [genMul_def, hz₁, hz₂, one_mul, one_div,
    Φ.map_smul_nonneg (inv_nonneg.mpr hpos.le) (circularMul z₁ z₂)]
  exact inv_mul_cancel₀ hpos.ne'

/-- Normalization property: for any nonzero $z_1, z_2 \in \mathbb{R}^2$,
$\frac{z_1}{\Phi(z_1)} \circ_{\Phi} \frac{z_2}{\Phi(z_2)} \in S_{\Phi}$. -/
theorem normalized_genMul_mem_genUnitCircle (Φ : PhsFunctional) {z₁ z₂ : Vec2}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    genMul Φ ((Φ z₁)⁻¹ • z₁) ((Φ z₂)⁻¹ • z₂) ∈ genUnitCircle Φ := by
  have hpos₁ : 0 < Φ z₁ := Φ.pos_of_ne_zero hz₁
  have hpos₂ : 0 < Φ z₂ := Φ.pos_of_ne_zero hz₂
  refine genMul_mem_genUnitCircle ?_ ?_ <;> rw [mem_genUnitCircle_iff, Φ.map_smul_nonneg]
  · exact inv_mul_cancel₀ hpos₁.ne'
  · exact inv_nonneg.mpr hpos₁.le
  · exact inv_mul_cancel₀ hpos₂.ne'
  · exact inv_nonneg.mpr hpos₂.le

/-- Positive bilinearity
$(a \cdot z_1) \circ_{\Phi} (b \cdot z_2) = (a b) \cdot (z_1 \circ_{\Phi} z_2)$ for $a, b \ge 0$. -/
theorem genMul_smul_nonneg (Φ : PhsFunctional) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (z₁ z₂ : Vec2) :
    genMul Φ (a • z₁) (b • z₂) = (a * b) • genMul Φ z₁ z₂ := by
  rcases eq_or_lt_of_le ha with rfl | hapos; · simp
  rcases eq_or_lt_of_le hb with rfl | hbpos; · simp
  have hab : 0 < a * b := mul_pos hapos hbpos
  rw [genMul_def, genMul_def, Φ.map_smul_nonneg ha z₁, Φ.map_smul_nonneg hb z₂]
  have hcmul : circularMul (a • z₁) (b • z₂) = (a * b) • circularMul z₁ z₂ := by
    rw [smul_circularMul, circularMul_smul, smul_smul, mul_comm a b]
  rw [hcmul, Φ.map_smul_nonneg hab.le (circularMul z₁ z₂)]
  have hnum : a * Φ z₁ * (b * Φ z₂) = (a * b) * (Φ z₁ * Φ z₂) := by ring
  rw [hnum, mul_div_mul_left _ _ hab.ne', smul_comm]

/-- Full bilinearity
$(a \cdot z_1) \circ_{\Phi} (b \cdot z_2) = (a b) \cdot (z_1 \circ_{\Phi} z_2)$ for all
$a, b \in \mathbb{R}$ when $\Phi$ is symmetric ($\Phi(-w) = \Phi(w)$). -/
theorem genMul_smul_of_symmetric (Φ : PhsFunctional) (hsym : ∀ w, Φ (-w) = Φ w) (a b : ℝ)
    (z₁ z₂ : Vec2) :
    genMul Φ (a • z₁) (b • z₂) = (a * b) • genMul Φ z₁ z₂ := by
  by_cases ha : a = 0; · subst ha; simp
  by_cases hb : b = 0; · subst hb; simp
  have hab_abs : |a * b| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero ha hb)
  rw [genMul_def, genMul_def, Φ.map_smul_of_symmetric hsym a z₁,
    Φ.map_smul_of_symmetric hsym b z₂]
  have hcmul : circularMul (a • z₁) (b • z₂) = (a * b) • circularMul z₁ z₂ := by
    rw [smul_circularMul, circularMul_smul, smul_smul, mul_comm a b]
  rw [hcmul, Φ.map_smul_of_symmetric hsym (a * b) (circularMul z₁ z₂)]
  have hnum : |a| * Φ z₁ * (|b| * Φ z₂) = |a * b| * (Φ z₁ * Φ z₂) := by rw [abs_mul]; ring
  rw [hnum, mul_div_mul_left _ _ hab_abs, smul_comm]

private theorem genMul_smul_left (Φ : PhsFunctional) {a : ℝ} (ha : 0 ≤ a) (z₁ z₂ : Vec2) :
    genMul Φ (a • z₁) z₂ = a • genMul Φ z₁ z₂ := by
  simpa using genMul_smul_nonneg Φ ha zero_le_one z₁ z₂

private theorem genMul_smul_right (Φ : PhsFunctional) {b : ℝ} (hb : 0 ≤ b) (z₁ z₂ : Vec2) :
    genMul Φ z₁ (b • z₂) = b • genMul Φ z₁ z₂ := by
  simpa using genMul_smul_nonneg Φ zero_le_one hb z₁ z₂

/-- Associativity
$(z_1 \circ_{\Phi} z_2) \circ_{\Phi} z_3 = z_1 \circ_{\Phi} (z_2 \circ_{\Phi} z_3)$
for every phs-functional $\Phi$. -/
theorem genMul_assoc (Φ : PhsFunctional) (z₁ z₂ z₃ : Vec2) :
    genMul Φ (genMul Φ z₁ z₂) z₃ = genMul Φ z₁ (genMul Φ z₂ z₃) := by
  rcases eq_or_ne z₁ 0 with rfl | hz₁; · simp
  rcases eq_or_ne z₂ 0 with rfl | hz₂; · simp
  rcases eq_or_ne z₃ 0 with rfl | hz₃; · simp
  have h12 : circularMul z₁ z₂ ≠ 0 := by
    rw [Ne, circularMul_eq_zero_iff]; exact not_or.mpr ⟨hz₁, hz₂⟩
  have h23 : circularMul z₂ z₃ ≠ 0 := by
    rw [Ne, circularMul_eq_zero_iff]; exact not_or.mpr ⟨hz₂, hz₃⟩
  have hs12 : 0 < (Φ z₁ * Φ z₂) / Φ (circularMul z₁ z₂) :=
    div_pos (mul_pos (Φ.pos_of_ne_zero hz₁) (Φ.pos_of_ne_zero hz₂)) (Φ.pos_of_ne_zero h12)
  have hs23 : 0 < (Φ z₂ * Φ z₃) / Φ (circularMul z₂ z₃) :=
    div_pos (mul_pos (Φ.pos_of_ne_zero hz₂) (Φ.pos_of_ne_zero hz₃)) (Φ.pos_of_ne_zero h23)
  rw [genMul_def Φ z₁ z₂, genMul_smul_left Φ hs12.le,
    genMul_def Φ z₂ z₃, genMul_smul_right Φ hs23.le,
    genMul_def, genMul_def, circularMul_assoc, smul_smul, smul_smul]
  congr 1
  field_simp [(Φ.pos_of_ne_zero h12).ne', (Φ.pos_of_ne_zero h23).ne']

/-- Failure of general distributivity of `genMul` over vector addition: there exist a
phs-functional $\Phi$ and vectors $z_1, z_2, z_3 \in \mathbb{R}^2$ such that
$z_1 \circ_{\Phi} (z_2 + z_3) \neq z_1 \circ_{\Phi} z_2 + z_1 \circ_{\Phi} z_3$. -/
theorem exists_not_genMul_add :
    ∃ (Φ : PhsFunctional) (z₁ z₂ z₃ : Vec2),
      genMul Φ z₁ (z₂ + z₃) ≠ genMul Φ z₁ z₂ + genMul Φ z₁ z₃ := by
  refine ⟨weightedSupPhsFunctional, imagVec, unitVec, imagVec, ?_⟩
  have hsum : unitVec + imagVec = vec2 1 1 := by ext <;> simp
  have hcm1 : circularMul imagVec (vec2 1 1) = vec2 (-1) 1 := by
    rw [imagVec_circularMul]
  have hcm2 : circularMul imagVec imagVec = vec2 (-1) 0 := by
    rw [← circularSq_def, imagVec_circularSq, unitVec_def, vec2_neg, neg_zero]
  have hL : genMul weightedSupPhsFunctional imagVec (unitVec + imagVec) = vec2 (-2) 2 := by
    rw [hsum, genMul_def, hcm1]
    ext <;> simp
  have hR : genMul weightedSupPhsFunctional imagVec unitVec +
      genMul weightedSupPhsFunctional imagVec imagVec = vec2 (-4) 1 := by
    rw [genMul_def, genMul_def, circularMul_unitVec, hcm2]
    ext
    · simp; norm_num
    · simp
  rw [hL, hR]
  intro h
  have h0 := (vec2_injective h).1
  norm_num at h0

/-- Distributivity of `genMul` along positively collinear rays: for $c \ge 0$,
$(z_1 + c \cdot z_1) \circ_{\Phi} z_3 =
z_1 \circ_{\Phi} z_3 + (c \cdot z_1) \circ_{\Phi} z_3$. -/
theorem genMul_add_of_nonneg_smul (Φ : PhsFunctional) {c : ℝ} (hc : 0 ≤ c) (z₁ z₃ : Vec2) :
    genMul Φ (z₁ + c • z₁) z₃ = genMul Φ z₁ z₃ + genMul Φ (c • z₁) z₃ := by
  have hsum : z₁ + c • z₁ = (1 + c) • z₁ := by rw [add_smul, one_smul]
  rw [hsum, genMul_smul_left Φ (by linarith), genMul_smul_left Φ hc, add_smul, one_smul]

/-- Hankel--Richter weak distributivity of `genMul`: for nonzero vectors $z_1, z_2, z_3$ with
$z_1 + z_2 \neq \mathfrak{o}$, there exist strictly positive scalars $\alpha, \beta > 0$ such
that $(z_1 + z_2) \circ_{\Phi} z_3 =
\alpha \cdot (z_1 \circ_{\Phi} z_3) + \beta \cdot (z_2 \circ_{\Phi} z_3)$. -/
theorem genMul_add_weak_distrib (Φ : PhsFunctional) {z₁ z₂ z₃ : Vec2}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0) (hsum : z₁ + z₂ ≠ 0) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      genMul Φ (z₁ + z₂) z₃ = α • genMul Φ z₁ z₃ + β • genMul Φ z₂ z₃ := by
  have h13 : circularMul z₁ z₃ ≠ 0 := by
    rw [Ne, circularMul_eq_zero_iff]; exact not_or.mpr ⟨hz₁, hz₃⟩
  have h23 : circularMul z₂ z₃ ≠ 0 := by
    rw [Ne, circularMul_eq_zero_iff]; exact not_or.mpr ⟨hz₂, hz₃⟩
  have hs3 : circularMul (z₁ + z₂) z₃ ≠ 0 := by
    rw [Ne, circularMul_eq_zero_iff]; exact not_or.mpr ⟨hsum, hz₃⟩
  have hp1 : 0 < Φ z₁ := Φ.pos_of_ne_zero hz₁
  have hp2 : 0 < Φ z₂ := Φ.pos_of_ne_zero hz₂
  have hps : 0 < Φ (z₁ + z₂) := Φ.pos_of_ne_zero hsum
  have hp13 : 0 < Φ (circularMul z₁ z₃) := Φ.pos_of_ne_zero h13
  have hp23 : 0 < Φ (circularMul z₂ z₃) := Φ.pos_of_ne_zero h23
  have hps3 : 0 < Φ (circularMul (z₁ + z₂) z₃) := Φ.pos_of_ne_zero hs3
  refine ⟨(Φ (z₁ + z₂) * Φ (circularMul z₁ z₃)) / (Φ (circularMul (z₁ + z₂) z₃) * Φ z₁),
    (Φ (z₁ + z₂) * Φ (circularMul z₂ z₃)) / (Φ (circularMul (z₁ + z₂) z₃) * Φ z₂),
    div_pos (mul_pos hps hp13) (mul_pos hps3 hp1),
    div_pos (mul_pos hps hp23) (mul_pos hps3 hp2), ?_⟩
  rw [genMul_def, genMul_def, genMul_def, smul_smul, smul_smul]
  have hc1 :
      (Φ (z₁ + z₂) * Φ (circularMul z₁ z₃)) / (Φ (circularMul (z₁ + z₂) z₃) * Φ z₁) *
        ((Φ z₁ * Φ z₃) / Φ (circularMul z₁ z₃)) =
        (Φ (z₁ + z₂) * Φ z₃) / Φ (circularMul (z₁ + z₂) z₃) := by
    field_simp [hp1.ne', hp13.ne', hps3.ne']
  have hc2 :
      (Φ (z₁ + z₂) * Φ (circularMul z₂ z₃)) / (Φ (circularMul (z₁ + z₂) z₃) * Φ z₂) *
        ((Φ z₂ * Φ z₃) / Φ (circularMul z₂ z₃)) =
        (Φ (z₁ + z₂) * Φ z₃) / Φ (circularMul (z₁ + z₂) z₃) := by
    field_simp [hp2.ne', hp23.ne', hps3.ne']
  rw [hc1, hc2, ← smul_add, ← add_circularMul]

/-- Expression of generalized squaring in terms of `quadRatio`:
$z^{\circ 2} = Q_{\Phi}(z) \cdot z^{\circledast 2}$. -/
theorem genSq_eq_quadRatio_smul_circularSq (Φ : PhsFunctional) (z : Vec2) :
    genSq Φ z = quadRatio Φ z • circularSq z := by
  rw [genSq_def, genMul_def, quadRatio_def, circularSq_def, sq]

/-- Expression of the generalized quadratic polynomial $f_{\Phi}(z)$ via `quadRatio`:
$f_{\Phi}(z) = Q_{\Phi}(z) \cdot z^{\circledast 2} \oplus p \cdot z \oplus q \cdot \mathbf{1}$. -/
theorem genQuadratic_eq (Φ : PhsFunctional) (p q : ℝ) (z : Vec2) :
    genQuadratic Φ p q z = quadRatio Φ z • circularSq z + p • z + q • unitVec := by
  rw [genQuadratic_def, genSq_eq_quadRatio_smul_circularSq]

/-- First coordinate of `genQuadratic Φ p q z`. -/
@[simp, grind =]
theorem genQuadratic_apply_zero (Φ : PhsFunctional) (p q : ℝ) (z : Vec2) :
    genQuadratic Φ p q z 0 = quadRatio Φ z * (z 0 ^ 2 - z 1 ^ 2) + p * z 0 + q := by
  rw [genQuadratic_eq]; simp

/-- Second coordinate of `genQuadratic Φ p q z`. -/
@[simp, grind =]
theorem genQuadratic_apply_one (Φ : PhsFunctional) (p q : ℝ) (z : Vec2) :
    genQuadratic Φ p q z 1 = 2 * quadRatio Φ z * z 0 * z 1 + p * z 1 := by
  rw [genQuadratic_eq]; simp; ring

/-- Equivalence between $f_{\Phi}(z) = \mathfrak{o}$ and the coupled system
$Q_{\Phi}(z) (x^2 - y^2) + p x + q = 0$, $2 Q_{\Phi}(z) x y + p y = 0$. -/
theorem genQuadratic_eq_zero_iff_system (Φ : PhsFunctional) (p q : ℝ) (z : Vec2) :
    genQuadratic Φ p q z = 0 ↔
      quadRatio Φ z * (z 0 ^ 2 - z 1 ^ 2) + p * z 0 + q = 0 ∧
        2 * quadRatio Φ z * z 0 * z 1 + p * z 1 = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun w ↦ w 0) h, by simpa using congrArg (fun w ↦ w 1) h⟩
  · rintro ⟨h0, h1⟩; ext <;> simpa using ‹_›

/-- Strict positivity $Q_{\Phi}(z) > 0$ of the quadratic ratio for every nonzero vector
$z \neq \mathfrak{o}$. -/
theorem quadRatio_pos (Φ : PhsFunctional) {z : Vec2} (hz : z ≠ 0) : 0 < quadRatio Φ z := by
  have hsq : circularSq z ≠ 0 := by
    rw [circularSq_def, Ne, circularMul_eq_zero_iff]; exact not_or.mpr ⟨hz, hz⟩
  exact div_pos (sq_pos_of_pos (Φ.pos_of_ne_zero hz)) (Φ.pos_of_ne_zero hsq)

/-- Scale invariance $Q_{\Phi}(c \cdot z) = Q_{\Phi}(z)$ for positive scalars $c > 0$. -/
theorem quadRatio_smul_pos (Φ : PhsFunctional) {c : ℝ} (hc : 0 < c) (z : Vec2) :
    quadRatio Φ (c • z) = quadRatio Φ z := by
  rw [quadRatio_def, quadRatio_def, Φ.map_smul_nonneg hc.le z, circularSq_smul,
    Φ.map_smul_nonneg (sq_nonneg c) (circularSq z), mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')

end GeneralizedMultiplication

section CartesianSolutionLocus

/-- Off-axis Cartesian characterization of solutions to $f_{\Phi}(z) = \mathfrak{o}$: every
solution $z = (x, y)^T$ with $y \neq 0$ satisfies $x = -p / (2 Q_{\Phi}(z))$,
$y^2 = q / Q_{\Phi}(z) - (p / (2 Q_{\Phi}(z)))^2$, and (for $p \neq 0$) lies on the circle
$(x + q / p)^2 + y^2 = (q / p)^2$. -/
theorem genQuadratic_sol_off_realAxis {Φ : PhsFunctional} {p q : ℝ} {z : Vec2}
    (hz : genQuadratic Φ p q z = 0) (hy : z 1 ≠ 0) :
    z 0 = -p / (2 * quadRatio Φ z) ∧
      z 1 ^ 2 = q / quadRatio Φ z - (p / (2 * quadRatio Φ z)) ^ 2 ∧
      (p ≠ 0 → (z 0 + q / p) ^ 2 + z 1 ^ 2 = (q / p) ^ 2) := by
  have hQne : quadRatio Φ z ≠ 0 := (quadRatio_pos Φ fun h ↦ hy (by simp [h])).ne'
  rw [genQuadratic_eq_zero_iff_system] at hz
  rcases hz with ⟨h1, h2⟩
  have hfac : z 1 * (2 * quadRatio Φ z * z 0 + p) = 0 := by linear_combination h2
  have h2Qx : 2 * quadRatio Φ z * z 0 + p = 0 := (mul_eq_zero.mp hfac).resolve_left hy
  have hx : z 0 = -p / (2 * quadRatio Φ z) := by field_simp [hQne]; linarith
  have hy2 : z 1 ^ 2 = q / quadRatio Φ z - (p / (2 * quadRatio Φ z)) ^ 2 := by
    rw [hx] at h1; field_simp [hQne] at h1 ⊢; linear_combination -h1
  refine ⟨hx, hy2, fun hp ↦ ?_⟩
  rw [hx, hy2]; field_simp [hQne, hp]; ring

/-- Existence of an off-axis solution $z = (x, y)^T$ ($y \neq 0$) to $f_{\Phi}(z) = \mathfrak{o}$
forces $q > 0$ and the strict inequality $p^2 / (4 q) < Q_{\Phi}(z)$. -/
theorem quadRatio_gt_discrim_ratio_of_sol_off_realAxis {Φ : PhsFunctional} {p q : ℝ}
    {z : Vec2} (hz : genQuadratic Φ p q z = 0) (hy : z 1 ≠ 0) :
    0 < q ∧ p ^ 2 / (4 * q) < quadRatio Φ z := by
  have hQ : 0 < quadRatio Φ z := quadRatio_pos Φ fun h ↦ hy (by simp [h])
  obtain ⟨_, hy2, _⟩ := genQuadratic_sol_off_realAxis hz hy
  have hy2_pos : 0 < z 1 ^ 2 := sq_pos_of_ne_zero hy
  have hlt : (p / (2 * quadRatio Φ z)) ^ 2 < q / quadRatio Φ z := by linarith
  have hq_pos : 0 < q := by
    have hmul : 0 < (q / quadRatio Φ z) * quadRatio Φ z :=
      mul_pos (lt_of_le_of_lt (sq_nonneg _) hlt) hQ
    rwa [div_mul_cancel₀ _ hQ.ne'] at hmul
  refine ⟨hq_pos, ?_⟩
  rw [div_lt_iff₀ (mul_pos (by norm_num) hq_pos)]
  have hmul := (lt_div_iff₀ hQ).mp hlt
  have hsq : (p / (2 * quadRatio Φ z)) ^ 2 * quadRatio Φ z = p ^ 2 / (4 * quadRatio Φ z) := by
    field_simp [hQ.ne']; ring
  rw [hsq, div_lt_iff₀ (mul_pos (by norm_num) hQ)] at hmul
  linarith

/-- Existence of an off-axis solution $z = (x, y)^T$ ($y \neq 0$) to $f_{\Phi}(z) = \mathfrak{o}$
forces $q > 0$ and $p^2 / (4 q) \le Q_{\Phi}(z)$. -/
theorem quadRatio_ge_discrim_ratio_of_sol_off_realAxis {Φ : PhsFunctional} {p q : ℝ}
    {z : Vec2} (hz : genQuadratic Φ p q z = 0) (hy : z 1 ≠ 0) :
    0 < q ∧ p ^ 2 / (4 * q) ≤ quadRatio Φ z :=
  let ⟨hq, hlt⟩ := quadRatio_gt_discrim_ratio_of_sol_off_realAxis hz hy
  ⟨hq, hlt.le⟩

/-- Positive horizontal-axis scaling law: $Q_{\Phi}(x \cdot \mathbf{1}) = \Phi(\mathbf{1})$ for
all $x > 0$. -/
theorem quadRatio_smul_unitVec_pos (Φ : PhsFunctional) {x : ℝ} (hx : 0 < x) :
    quadRatio Φ (x • unitVec) = Φ unitVec := by
  rw [quadRatio_smul_pos Φ hx unitVec, quadRatio_def, circularSq_def, unitVec_circularMul, sq]
  have hu : 0 < Φ unitVec :=
    Φ.pos_of_ne_zero (by intro h; have := congrArg (fun w ↦ w 0) h; simp at this)
  exact mul_div_cancel_right₀ (Φ unitVec) hu.ne'

/-- Negative horizontal-axis scaling law:
$Q_{\Phi}(x \cdot \mathbf{1}) = \Phi(-\mathbf{1})^2 / \Phi(\mathbf{1})$ for all $x < 0$. -/
theorem quadRatio_smul_unitVec_neg (Φ : PhsFunctional) {x : ℝ} (hx : x < 0) :
    quadRatio Φ (x • unitVec) = (Φ (-unitVec)) ^ 2 / Φ unitVec := by
  have hdecomp : x • unitVec = (-x) • (-unitVec) := by rw [smul_neg, neg_smul, neg_neg]
  rw [hdecomp, quadRatio_smul_pos Φ (neg_pos.mpr hx) (-unitVec), quadRatio_def, circularSq_neg,
    circularSq_def, unitVec_circularMul]

/-- Under horizontal-axis unit normalization $\Phi(\mathbf{1}) = 1$ and $\Phi(-\mathbf{1}) = 1$,
$Q_{\Phi}(x \cdot \mathbf{1}) = 1$ for every nonzero $x \neq 0$. -/
theorem quadRatio_smul_unitVec_eq_one {Φ : PhsFunctional} (hpos : Φ unitVec = 1)
    (hneg : Φ (-unitVec) = 1) {x : ℝ} (hx : x ≠ 0) :
    quadRatio Φ (x • unitVec) = 1 := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [quadRatio_smul_unitVec_neg Φ hlt, hneg, hpos]; norm_num
  · exact absurd rfl hx
  · rw [quadRatio_smul_unitVec_pos Φ hgt, hpos]

/-- On the horizontal axis $\{z : z_1 = 0\}$, $f_{\Phi}$ agrees with $f_{\circledast}$ whenever
$\Phi(\mathbf{1}) = 1$ and $\Phi(-\mathbf{1}) = 1$. -/
theorem genQuadratic_eq_circularQuadratic_of_snd_eq_zero {Φ : PhsFunctional}
    (hpos : Φ unitVec = 1) (hneg : Φ (-unitVec) = 1) (p q : ℝ) {z : Vec2} (hz : z 1 = 0) :
    genQuadratic Φ p q z = circularQuadratic p q z := by
  rcases eq_or_ne (z 0) 0 with hz0 | hz0
  · have hzero : z = 0 := vec2_ext hz0 hz
    subst hzero
    simp [genQuadratic_def, circularQuadratic_def, circularSq_def]
  · have haxis : z = (z 0) • unitVec := by ext <;> simp [hz]
    rw [genQuadratic_eq, circularQuadratic_def, haxis,
      quadRatio_smul_unitVec_eq_one hpos hneg hz0, one_smul]

/-- Sharp characterization of real-axis solutions to $f_{\Phi}(z) = \mathfrak{o}$: assuming
$\Phi(\mathbf{1}) = 1$, $\Phi(-\mathbf{1}) = 1$, and $p^2 / 4 - q \ge 0$, a point $z$ with
$z_1 = 0$ solves $f_{\Phi}(z) = \mathfrak{o}$ if and only if $z = x_{1/2} \cdot \mathbf{1}$ where
$x_{1/2}$ are the real roots of $x^2 + p x + q = 0$. -/
theorem genQuadratic_sol_on_realAxis {Φ : PhsFunctional} (hpos : Φ unitVec = 1)
    (hneg : Φ (-unitVec) = 1) {p q : ℝ} (hq : p ^ 2 / 4 - q ≥ 0) {z : Vec2}
    (hz : z 1 = 0) :
    genQuadratic Φ p q z = 0 ↔
      z = (realRootPos p q) • unitVec ∨ z = (realRootNeg p q) • unitVec := by
  rw [genQuadratic_eq_circularQuadratic_of_snd_eq_zero hpos hneg p q hz]
  exact circularQuadratic_eq_zero_iff_of_discrim_nonneg hq z

/-- Counterexample showing $Q_{\Phi}(\mathbf{1}) \neq 1$ for an unnormalized phs-functional:
the rescaled Euclidean phs-functional $\Phi_2(z) = 2\|z\|_2$ satisfies
$Q_{\Phi_2}(\mathbf{1}) = 2 \neq 1$. -/
theorem counterexample_quadRatio_realAxis_ne_one :
    ∃ Φ : PhsFunctional,
      quadRatio Φ ((1 : ℝ) • unitVec) = 2 ∧ quadRatio Φ ((1 : ℝ) • unitVec) ≠ 1 := by
  refine ⟨rescaledEuclidPhsFunctional 2 zero_lt_two, ?_⟩
  have hval : quadRatio (rescaledEuclidPhsFunctional 2 zero_lt_two) ((1 : ℝ) • unitVec) = 2 := by
    rw [quadRatio_smul_unitVec_pos _ zero_lt_one, rescaledEuclidPhsFunctional_apply, norm_unitVec,
      mul_one]
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Counterexample showing that omitting the normalization $\Phi(\mathbf{1}) = 1$ falsifies the
real-axis reduction even under all standing Section 4 hypotheses: for
$\Phi_4(z) = 4\|z\|_2$, $p = 4$, $q = 1$, and $z = -\frac{1}{2}\mathbf{1}$, we have $q \neq 0$,
$Q_{\Phi_4}(z) = 4 \ge \frac{p^2}{4q} = 4$, $\frac{p^2}{4} - q = 3 \ge 0$, and
$f_{\Phi_4}(z) = \mathfrak{o}$, yet $(-1/2)^2 + 4(-1/2) + 1 = -3/4 \neq 0$. -/
theorem counterexample_genQuadratic_realAxis_unnormalized :
    let Φ := rescaledEuclidPhsFunctional 4 (by norm_num : (0 : ℝ) < 4)
    let p : ℝ := 4
    let q : ℝ := 1
    let z : Vec2 := (-1 / 2 : ℝ) • unitVec
    q ≠ 0 ∧
      quadRatio Φ z ≥ p ^ 2 / (4 * q) ∧
      p ^ 2 / 4 - q ≥ 0 ∧
      z 1 = 0 ∧
      genQuadratic Φ p q z = 0 ∧
      (z 0) ^ 2 + p * (z 0) + q ≠ 0 := by
  dsimp
  have hQ : quadRatio (rescaledEuclidPhsFunctional 4 (by norm_num : (0 : ℝ) < 4))
      ((-1 / 2 : ℝ) • unitVec) = 4 := by
    have h := quadRatio_smul_unitVec_neg (rescaledEuclidPhsFunctional 4 (by norm_num : (0 : ℝ) < 4))
      (by norm_num : (-1 / 2 : ℝ) < 0)
    rw [rescaledEuclidPhsFunctional_apply, rescaledEuclidPhsFunctional_apply,
      norm_neg, norm_unitVec] at h
    linarith
  refine ⟨by norm_num, by rw [hQ]; norm_num, by norm_num, by simp, ?_, by simp; norm_num⟩
  ext
  · simp [hQ]; norm_num
  · simp

/-- Counterexample showing that normalizing $\Phi(\mathbf{1}) = 1$ alone without symmetry
($\Phi(-\mathbf{1}) = 1$) does not suffice for the real-axis reduction, even when all standing
Section 4 assumptions hold (both on the boundary $Q(z) = \frac{p^2}{4q}$ and in the strict
interior $Q(z) > \frac{p^2}{4q}$): for `asymmetricEuclidPhsFunctional` ($\Phi(\mathbf{1}) = 1$,
$\Phi(-\mathbf{1}) = 2$), at $z = -\frac{1}{2}\mathbf{1}$ we have $Q_{\Phi}(z) = 4$, which refutes
the real-axis root equivalence both for $(p, q) = (4, 1)$ ($Q = 4 \ge 4$) and for
$(p, q) = (0, -1)$ ($Q = 4 > 0$). -/
theorem counterexample_genQuadratic_realAxis_asymmetric :
    ∃ Φ : PhsFunctional,
      Φ unitVec = 1 ∧
        (let p : ℝ := 4
         let q : ℝ := 1
         let z : Vec2 := (-1 / 2 : ℝ) • unitVec
         q ≠ 0 ∧ quadRatio Φ z ≥ p ^ 2 / (4 * q) ∧ p ^ 2 / 4 - q ≥ 0 ∧
           z 1 = 0 ∧ genQuadratic Φ p q z = 0 ∧ (z 0) ^ 2 + p * (z 0) + q ≠ 0) ∧
        (let p : ℝ := 0
         let q : ℝ := -1
         let z : Vec2 := (-1 / 2 : ℝ) • unitVec
         q ≠ 0 ∧ quadRatio Φ z > p ^ 2 / (4 * q) ∧ p ^ 2 / 4 - q ≥ 0 ∧
           z 1 = 0 ∧ genQuadratic Φ p q z = 0 ∧ (z 0) ^ 2 + p * (z 0) + q ≠ 0) := by
  have hQ : quadRatio asymmetricEuclidPhsFunctional ((-1 / 2 : ℝ) • unitVec) = 4 := by
    have h := quadRatio_smul_unitVec_neg asymmetricEuclidPhsFunctional
      (by norm_num : (-1 / 2 : ℝ) < 0)
    rw [asymmetricEuclidPhsFunctional_neg_unitVec, asymmetricEuclidPhsFunctional_unitVec] at h
    linarith
  refine ⟨asymmetricEuclidPhsFunctional, asymmetricEuclidPhsFunctional_unitVec, ?_, ?_⟩
  · refine ⟨by norm_num, by rw [hQ]; norm_num, by norm_num, by simp, ?_, by simp; norm_num⟩
    ext
    · simp [hQ]; norm_num
    · simp
  · refine ⟨by norm_num, by rw [hQ]; norm_num, by norm_num, by simp, ?_, by simp; norm_num⟩
    ext
    · simp [hQ]; norm_num
    · simp

/-- Counterexample showing that negative-scalar homogeneity
$(\lambda z_1) \circ_{\Phi} (\mu z_2) = (\lambda \mu)(z_1 \circ_{\Phi} z_2)$ can fail when $\Phi$
is not centrally symmetric: for `asymmetricEuclidPhsFunctional` ($\Phi(\mathbf{1}) = 1$,
$\Phi(-\mathbf{1}) = 2$), taking $\lambda = \mu = -1$ and $z_1 = z_2 = \mathbf{1}$ gives
$((-1)\mathbf{1}) \circ_{\Phi} ((-1)\mathbf{1}) = 4\mathbf{1} \neq \mathbf{1} =
((-1)(-1))(\mathbf{1} \circ_{\Phi} \mathbf{1})$. -/
theorem counterexample_genMul_neg_smul :
    ∃ Φ : PhsFunctional,
      genMul Φ ((-1 : ℝ) • unitVec) ((-1 : ℝ) • unitVec) ≠
        ((-1 : ℝ) * (-1 : ℝ)) • genMul Φ unitVec unitVec := by
  refine ⟨asymmetricEuclidPhsFunctional, ?_⟩
  have h1 : asymmetricEuclidPhsFunctional (circularMul (-unitVec) (-unitVec)) = 1 := by
    have hmul : circularMul (-unitVec) (-unitVec) = unitVec := by
      rw [neg_circularMul, circularMul_neg, neg_neg, unitVec_circularMul]
    rw [hmul, asymmetricEuclidPhsFunctional_unitVec]
  intro heq
  have hcoord := congrArg (fun w ↦ w 0) heq
  rw [genMul_def, neg_one_smul, h1, asymmetricEuclidPhsFunctional_neg_unitVec] at hcoord
  have hunit : genMul asymmetricEuclidPhsFunctional unitVec unitVec = unitVec := by
    rw [genMul_def, unitVec_circularMul, asymmetricEuclidPhsFunctional_unitVec]
    norm_num
  rw [hunit] at hcoord
  simp at hcoord
  norm_num at hcoord

end CartesianSolutionLocus

section PolarRepresentation

/-- Angular norm $N_{\Phi}(\theta) = \Phi((\cos \theta, \sin \theta)^T)$ of a phs-functional $\Phi$
along the unit direction $(\cos \theta, \sin \theta)^T$. -/
noncomputable def polarNorm (Φ : PhsFunctional) (θ : ℝ) : ℝ :=
  Φ (vec2 (Real.cos θ) (Real.sin θ))

/-- Definitional unfolding of `polarNorm`. -/
theorem polarNorm_def (Φ : PhsFunctional) (θ : ℝ) :
    polarNorm Φ θ = Φ (vec2 (Real.cos θ) (Real.sin θ)) := rfl

/-- Strict positivity $N_{\Phi}(\theta) > 0$ of the angular norm for every angle
$\theta \in \mathbb{R}$. -/
theorem polarNorm_pos (Φ : PhsFunctional) (θ : ℝ) : 0 < polarNorm Φ θ := by
  rw [polarNorm_def]
  refine Φ.pos_of_ne_zero fun h ↦ ?_
  have hcos : Real.cos θ = 0 := by simpa using congrArg (fun w ↦ w 0) h
  have hsin : Real.sin θ = 0 := by simpa using congrArg (fun w ↦ w 1) h
  have h1 := Real.sin_sq_add_cos_sq θ
  rw [hcos, hsin] at h1; norm_num at h1

/-- Angular quadratic ratio
$Q_{\Phi}^{\circledast}(\theta) = N_{\Phi}(\theta)^2 / N_{\Phi}(2\theta)$ for $\Phi$. -/
noncomputable def polarQuadRatio (Φ : PhsFunctional) (θ : ℝ) : ℝ :=
  (polarNorm Φ θ) ^ 2 / polarNorm Φ (2 * θ)

/-- Definitional unfolding of `polarQuadRatio`. -/
theorem polarQuadRatio_def (Φ : PhsFunctional) (θ : ℝ) :
    polarQuadRatio Φ θ = (polarNorm Φ θ) ^ 2 / polarNorm Φ (2 * θ) := rfl

/-- Strict positivity $Q_{\Phi}^{\circledast}(\theta) > 0$ for every $\theta \in \mathbb{R}$. -/
theorem polarQuadRatio_pos (Φ : PhsFunctional) (θ : ℝ) : 0 < polarQuadRatio Φ θ :=
  div_pos (sq_pos_of_pos (polarNorm_pos Φ θ)) (polarNorm_pos Φ (2 * θ))

/-- Polar invariance of `quadRatio`: for $r > 0$,
$Q_{\Phi}((r \cos \theta, r \sin \theta)^T) = Q_{\Phi}^{\circledast}(\theta)$. -/
theorem quadRatio_polar (Φ : PhsFunctional) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    quadRatio Φ (vec2 (r * Real.cos θ) (r * Real.sin θ)) = polarQuadRatio Φ θ := by
  have hvec : vec2 (r * Real.cos θ) (r * Real.sin θ) = r • vec2 (Real.cos θ) (Real.sin θ) :=
    (smul_vec2 r (Real.cos θ) (Real.sin θ)).symm
  have hsq : circularSq (vec2 (r * Real.cos θ) (r * Real.sin θ)) =
      (r ^ 2) • vec2 (Real.cos (2 * θ)) (Real.sin (2 * θ)) := by
    rw [circularSq_polar, smul_vec2]
  rw [quadRatio_def, hsq, hvec, Φ.map_smul_nonneg hr.le, Φ.map_smul_nonneg (sq_nonneg r),
    mul_pow, polarQuadRatio_def, polarNorm_def, polarNorm_def]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hr.ne')

/-- Polar coordinate representation of off-axis solutions $z = (r \cos \theta, r \sin \theta)^T$
($r > 0$, $\sin \theta \neq 0$) to $f_{\Phi}(z) = \mathfrak{o}$:
$$\frac{N_{\Phi}(\theta)^2 \cos^2 \theta}{N_{\Phi}(2\theta)} = \frac{p^2}{4q} \quad\text{and}\quad
r = \frac{\sqrt{q N_{\Phi}(2\theta)}}{N_{\Phi}(\theta)}.$$ -/
theorem genQuadratic_polar {Φ : PhsFunctional} {p q r θ : ℝ} (hr : 0 < r)
    (hsin : Real.sin θ ≠ 0)
    (hz : genQuadratic Φ p q (vec2 (r * Real.cos θ) (r * Real.sin θ)) = 0) :
    (polarNorm Φ θ) ^ 2 * (Real.cos θ) ^ 2 / polarNorm Φ (2 * θ) = p ^ 2 / (4 * q) ∧
      r = Real.sqrt (q * polarNorm Φ (2 * θ)) / polarNorm Φ θ := by
  set z : Vec2 := vec2 (r * Real.cos θ) (r * Real.sin θ)
  have hz1 : z 1 ≠ 0 := by simp only [z, vec2_one]; exact mul_ne_zero hr.ne' hsin
  have hQ_eq : quadRatio Φ z = polarQuadRatio Φ θ := quadRatio_polar Φ hr θ
  have hN1_pos : 0 < polarNorm Φ θ := polarNorm_pos Φ θ
  have hN2_pos : 0 < polarNorm Φ (2 * θ) := polarNorm_pos Φ (2 * θ)
  have hQ_pos : 0 < quadRatio Φ z := hQ_eq ▸ polarQuadRatio_pos Φ θ
  obtain ⟨hx, hy2, _⟩ := genQuadratic_sol_off_realAxis hz hz1
  have hcos_prod : r * Real.cos θ = -p / (2 * quadRatio Φ z) := by simpa [z] using hx
  have hsin_sq : (r * Real.sin θ) ^ 2 =
      q / quadRatio Φ z - (p / (2 * quadRatio Φ z)) ^ 2 := by simpa [z] using hy2
  have hr_sq : r ^ 2 = q / quadRatio Φ z := by
    calc
      r ^ 2 = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by rw [Real.sin_sq_add_cos_sq, mul_one]
      _ = (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by ring
      _ = q / quadRatio Φ z := by rw [hcos_prod, hsin_sq]; ring
  have hq_pos : 0 < q := by
    have hmul : 0 < r ^ 2 * quadRatio Φ z := mul_pos (sq_pos_of_pos hr) hQ_pos
    rw [hr_sq, div_mul_cancel₀ _ hQ_pos.ne'] at hmul; exact hmul
  have hcos_sq : (polarNorm Φ θ) ^ 2 * (Real.cos θ) ^ 2 / polarNorm Φ (2 * θ) =
      p ^ 2 / (4 * q) := by
    have hprod_sq : r ^ 2 * (Real.cos θ) ^ 2 = (-p / (2 * quadRatio Φ z)) ^ 2 := by
      rw [← mul_pow, hcos_prod]
    rw [hr_sq, hQ_eq, polarQuadRatio_def] at hprod_sq
    field_simp [hN1_pos.ne', hN2_pos.ne', hq_pos.ne'] at hprod_sq ⊢
    linear_combination hprod_sq
  refine ⟨hcos_sq, ?_⟩
  have hr_sq' : r ^ 2 = (q * polarNorm Φ (2 * θ)) / (polarNorm Φ θ) ^ 2 := by
    rw [hr_sq, hQ_eq, polarQuadRatio_def]; field_simp [hN1_pos.ne', hN2_pos.ne']
  rw [← Real.sqrt_sq hr.le, hr_sq', Real.sqrt_div (mul_pos hq_pos hN2_pos).le,
    Real.sqrt_sq hN1_pos.le]

/-- Polar coordinate representation for off-axis solutions in the principal angular range
$\theta \in [0, 2\pi) \setminus \{0, \pi\}$, where $\sin \theta \neq 0$ holds automatically. -/
theorem genQuadratic_polar_of_mem_Ico {Φ : PhsFunctional} {p q r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) (h0 : θ ≠ 0) (hpi : θ ≠ Real.pi)
    (hz : genQuadratic Φ p q (vec2 (r * Real.cos θ) (r * Real.sin θ)) = 0) :
    (polarNorm Φ θ) ^ 2 * (Real.cos θ) ^ 2 / polarNorm Φ (2 * θ) = p ^ 2 / (4 * q) ∧
      r = Real.sqrt (q * polarNorm Φ (2 * θ)) / polarNorm Φ θ := by
  have hsin : Real.sin θ ≠ 0 := by
    rcases lt_or_gt_of_ne hpi with hlt | hgt
    · exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ.1 h0.symm) hlt).ne'
    · have hneg : Real.sin θ < 0 := by
        have h := Real.sin_pos_of_pos_of_lt_pi (show 0 < θ - Real.pi by linarith)
          (show θ - Real.pi < Real.pi by linarith [hθ.2])
        rw [Real.sin_sub_pi] at h
        linarith
      exact hneg.ne
  exact genQuadratic_polar hr hsin hz

/-- For the Euclidean phs-functional, the angular norm is identically $1$. -/
@[simp]
theorem polarNorm_euclideanPhsFunctional (θ : ℝ) : polarNorm euclideanPhsFunctional θ = 1 := by
  rw [polarNorm_def, euclideanPhsFunctional_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [vec2_zero, vec2_one, Real.norm_eq_abs, sq_abs]
  rw [add_comm, Real.sin_sq_add_cos_sq, Real.sqrt_one]

/-- For the Euclidean phs-functional, the angular quadratic ratio `polarQuadRatio` is
identically $1$, recovering the circular polar equations $r = \sqrt{q}$ and
$\cos^2 \theta = p^2 / (4q)$. -/
@[simp]
theorem polarQuadRatio_euclideanPhsFunctional (θ : ℝ) :
    polarQuadRatio euclideanPhsFunctional θ = 1 := by
  rw [polarQuadRatio_def, polarNorm_euclideanPhsFunctional, polarNorm_euclideanPhsFunctional]
  norm_num

/-- Reduction of the generalized polar equations to the circular polar equations when
$\Phi = \Phi_2$ is the Euclidean phs-functional. -/
theorem genQuadratic_polar_euclideanPhsFunctional {p q r θ : ℝ} (hr : 0 < r)
    (hsin : Real.sin θ ≠ 0)
    (hz : genQuadratic euclideanPhsFunctional p q (vec2 (r * Real.cos θ) (r * Real.sin θ)) = 0) :
    (Real.cos θ) ^ 2 = p ^ 2 / (4 * q) ∧ r = Real.sqrt q := by
  obtain ⟨hcos, hr_eq⟩ := genQuadratic_polar hr hsin hz
  simp only [polarNorm_euclideanPhsFunctional, one_pow, one_mul, div_one, mul_one] at hcos hr_eq
  exact ⟨hcos, hr_eq⟩

/-- Full signed polar representation for off-axis solutions when $\Phi = \Phi_2$ is the
Euclidean phs-functional, recovering $r = \sqrt{q}$, $\cos \theta = -p / (2\sqrt{q})$, and
$\sin \theta = \pm \sqrt{1 - p^2 / (4q)}$. -/
theorem genQuadratic_polar_euclideanPhsFunctional_full {p q r θ : ℝ} (hr : 0 < r)
    (hsin : Real.sin θ ≠ 0)
    (hz : genQuadratic euclideanPhsFunctional p q (vec2 (r * Real.cos θ) (r * Real.sin θ)) = 0) :
    r = Real.sqrt q ∧ Real.cos θ = -p / (2 * Real.sqrt q) ∧
      (Real.sin θ = Real.sqrt (1 - p ^ 2 / (4 * q)) ∨
        Real.sin θ = -Real.sqrt (1 - p ^ 2 / (4 * q))) := by
  have hz1 : (vec2 (r * Real.cos θ) (r * Real.sin θ)) 1 ≠ 0 := by
    simp only [vec2_one]; exact mul_ne_zero hr.ne' hsin
  obtain ⟨hq_pos, hlt⟩ := quadRatio_gt_discrim_ratio_of_sol_off_realAxis hz hz1
  have hQ1 : quadRatio euclideanPhsFunctional (vec2 (r * Real.cos θ) (r * Real.sin θ)) = 1 := by
    rw [quadRatio_polar euclideanPhsFunctional hr θ, polarQuadRatio_euclideanPhsFunctional]
  rw [hQ1] at hlt
  have hdisc : q - p ^ 2 / 4 > 0 := by
    rw [div_lt_iff₀ (mul_pos (by norm_num) hq_pos)] at hlt
    linarith
  rw [genQuadratic_euclideanPhsFunctional] at hz
  exact (circularQuadratic_polar_iff hdisc hr.le rfl).mp hz

/-- Benchmark sanity check on the generalized unit circle of `weightedSupPhsFunctional`:
for $\theta = \pi / 2$, $N_{\Phi}(\pi / 2) = 2$ and $N_{\Phi}(\pi) = 1$, so
$z^{\circ 2} \oplus \mathbf{1} = \mathfrak{o}$ is solved by $z = (0, 1 / 2)^T$ with
$r = \sqrt{1 \cdot 1} / 2 = 1 / 2$. -/
theorem weightedSup_polar_benchmark :
    polarNorm weightedSupPhsFunctional (Real.pi / 2) = 2 ∧
      polarNorm weightedSupPhsFunctional Real.pi = 1 ∧
      genQuadratic weightedSupPhsFunctional 0 1
        (vec2 ((1 / 2 : ℝ) * Real.cos (Real.pi / 2)) ((1 / 2 : ℝ) * Real.sin (Real.pi / 2))) =
        0 := by
  have h1 : polarNorm weightedSupPhsFunctional (Real.pi / 2) = 2 := by simp [polarNorm_def]
  have h2 : polarNorm weightedSupPhsFunctional Real.pi = 1 := by simp [polarNorm_def]
  have hcos : (1 / 2 : ℝ) * Real.cos (Real.pi / 2) = 0 := by simp
  have hsin : (1 / 2 : ℝ) * Real.sin (Real.pi / 2) = 1 / 2 := by simp
  have h2pi : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  refine ⟨h1, h2, ?_⟩
  have hQ : quadRatio weightedSupPhsFunctional (vec2 0 (1 / 2)) = 4 := by
    have hp := quadRatio_polar weightedSupPhsFunctional (by norm_num : (0 : ℝ) < 1 / 2)
      (Real.pi / 2)
    rw [hcos, hsin, polarQuadRatio_def, h1, h2pi, h2] at hp
    linarith
  rw [genQuadratic_eq_zero_iff_system, hcos, hsin, hQ]
  norm_num

/-- Non-degenerate non-Euclidean witness for the off-axis Cartesian and polar characterizations:
for $\Phi = \Phi_{\infty, w} \neq \Phi_2$, $p = -2 \neq 0$, $q = 2 > 0$,
$z = (1, 1)^T = (\sqrt{2}\cos(\pi/4), \sqrt{2}\sin(\pi/4))^T$ satisfies
$f_{\Phi}(z) = \mathfrak{o}$ and lies on the circle $(x + q / p)^2 + y^2 = (q / p)^2$. -/
theorem exists_nonEuclidean_genQuadratic_off_realAxis_witness :
    ∃ (Φ : PhsFunctional) (p q r θ : ℝ) (z : Vec2),
      Φ ≠ euclideanPhsFunctional ∧
        p ≠ 0 ∧
        0 < q ∧
        z 1 ≠ 0 ∧
        0 < r ∧
        Real.sin θ ≠ 0 ∧
        z = vec2 (r * Real.cos θ) (r * Real.sin θ) ∧
        genQuadratic Φ p q z = 0 ∧
        (z 0 + q / p) ^ 2 + z 1 ^ 2 = (q / p) ^ 2 := by
  refine ⟨weightedSupPhsFunctional, -2, 2, Real.sqrt 2, Real.pi / 4, vec2 1 1, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact weightedSupPhsFunctional_ne_euclidean (by rw [h])
  · norm_num
  · norm_num
  · simp
  · positivity
  · rw [Real.sin_pi_div_four]
    positivity
  · ext
    · simp only [vec2_zero, Real.cos_pi_div_four]
      rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num)]
      norm_num
    · simp only [vec2_one, Real.sin_pi_div_four]
      rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num)]
      norm_num
  · have hcsq : circularSq (vec2 1 1) = vec2 0 2 := by ext <;> simp
    have hQ : quadRatio weightedSupPhsFunctional (vec2 1 1) = 1 := by
      rw [quadRatio_def, hcsq]
      simp
      norm_num
    rw [genQuadratic_eq_zero_iff_system, hQ]
    simp
  · simp

end PolarRepresentation

end Papers.arxiv_2506_20429

end
