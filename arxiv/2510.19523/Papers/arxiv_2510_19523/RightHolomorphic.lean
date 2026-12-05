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

public import Papers.arxiv_2510_19523.ComplexRep
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Right Holomorphic Functions, Wirtinger Calculus, and Identity Theorems

This module develops right holomorphic functions $f : \mathbb{C} \to E$ taking values in a
quaternionic Hilbert space $E$ (including $E = \mathbb{H}$ and $E = \ell^2(\mathbb{N}, \mathbb{H})$)
under standard Lean axioms:

1. **Right holomorphic derivatives (`HasRightHolomDerivAt`, `IsRightHolomorphicAt`,
   `IsRightHolomorphicOn`, `rightHolomDeriv`, `iteratedRightHolomDeriv`)**: equivalence with
   complex differentiability into `ComplexRep E`, algebraic closure properties, Leibniz rule for
   right multiplication by complex holomorphic functions, and compatibility with bounded
   right-linear operators and quaternionic inner products.
2. **Wirtinger operators (`wirtingerDz`, `wirtingerDbar`) and four characterizations**:
   Cauchy--Riemann equation $\partial f / \partial \bar{z} = 0$, local Taylor series expansion with
   explicit factorial coefficients, convergent power series criterion, and left-$\mathbf{j}$
   complex component characterization for $\mathbb{H}$-valued functions.
3. **Identity theorems and constant-modulus phase lemma**: uniqueness from nonempty open subsets,
   accumulation points, or vanishing derivatives of all orders, plus constant phase extraction for
   unit-modulus holomorphic functions on connected open domains.
4. **Quadratic $S$-pencil Wirtinger derivative and total differential of $\langle \gamma_1,
   \gamma_2 \rangle_{\mathbb{H}}$**: computation of $\partial_{\bar{z}}(Q_z(T)\gamma(z))$, the
   total differential formula for quaternionic inner products of right holomorphic sections, and a
   concrete non-splitting counterexample caused by quaternionic noncommutativity.

## Main declarations

- `Papers.arxiv_2510_19523.HasRightHolomDerivAt`,
  `Papers.arxiv_2510_19523.hasRightHolomDerivAt_iff_hasDerivAt_ofQuat`,
  `Papers.arxiv_2510_19523.IsRightHolomorphicAt`,
  `Papers.arxiv_2510_19523.IsRightHolomorphicOn`,
  `Papers.arxiv_2510_19523.rightHolomDeriv`,
  `Papers.arxiv_2510_19523.iteratedRightHolomDeriv`,
  `Papers.arxiv_2510_19523.iteratedRightHolomDeriv_op_smul_holom`.
- `Papers.arxiv_2510_19523.wirtingerDz`, `Papers.arxiv_2510_19523.wirtingerDbar`,
  `Papers.arxiv_2510_19523.hasRightHolomDerivAt_iff_wirtingerDbar_eq_zero`,
  `Papers.arxiv_2510_19523.isRightHolomorphicOn_iff_wirtingerDbar_eq_zero`,
  `Papers.arxiv_2510_19523.isRightHolomorphicOn_iff_hasTaylorSeries`,
  `Papers.arxiv_2510_19523.isRightHolomorphicOn_quat_iff_components`.
- `Papers.arxiv_2510_19523.IsRightHolomorphicOn.eqOn_of_eqOn_nonempty_open`,
  `Papers.arxiv_2510_19523.IsRightHolomorphicOn.eqOn_zero_of_accPt`,
  `Papers.arxiv_2510_19523.IsRightHolomorphicOn.eqOn_zero_of_iteratedRightHolomDeriv_eq_zero`,
  `Papers.arxiv_2510_19523.exists_phase_of_differentiableOn_norm_eq_one`.
- `Papers.arxiv_2510_19523.wirtingerDbar_op_smul_star`,
  `Papers.arxiv_2510_19523.wirtingerDbar_sQuadraticPencil_apply`,
  `Papers.arxiv_2510_19523.hasFDerivAt_quatInner_rightHolomorphic`,
  `Papers.arxiv_2510_19523.fderiv_quatInner_rightHolomorphic_one`,
  `Papers.arxiv_2510_19523.exists_rightHolomorphic_wirtingerDz_star_mul_ne`.

## Source correspondence

Corresponds to `sn-article.tex`:
- Definition 2.9 (lines 488--493, 509): `HasRightHolomDerivAt`, `IsRightHolomorphicAt`,
  `IsRightHolomorphicOn`, `rightHolomDeriv`, `iteratedRightHolomDeriv`
- Remark 2.10 (lines 495--510): `wirtingerDz`, `wirtingerDbar`,
  `isRightHolomorphicOn_iff_wirtingerDbar_eq_zero`, `isRightHolomorphicOn_iff_hasTaylorSeries`,
  `isRightHolomorphicOn_quat_iff_components`
- Quadratic pencil $\bar{\partial}$-computation (lines 805--811): `wirtingerDbar_op_smul_star`,
  `wirtingerDbar_sQuadraticPencil_apply`
- Differential calculus for $\langle \gamma_1, \gamma_2 \rangle_{\mathbb{H}}$ (lines 1111--1156):
  `hasFDerivAt_quatInner_rightHolomorphic`, `fderiv_quatInner_rightHolomorphic_one`,
  `exists_rightHolomorphic_wirtingerDz_star_mul_ne`

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology MulOpposite
open scoped Quaternion RightActions ENNReal NNReal

namespace Papers.arxiv_2510_19523

/-! ### 1. Right Holomorphic Derivatives and Basic Closure Properties -/

section RightHolomorphicDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]

private theorem coeComplex_inv_eq (h : ℂ) : ((h⁻¹ : ℂ) : ℍ) = (h : ℍ)⁻¹ := by
  simpa only [Quaternion.sliceEmbed_imI] using
    Quaternion.sliceEmbed_inv Quaternion.imI_mem_imaginaryUnitSphere h

private theorem norm_coeComplex (z : ℂ) : ‖(z : ℍ)‖ = ‖z‖ := by
  simpa only [Quaternion.sliceEmbed_imI] using
    Quaternion.norm_sliceEmbed Quaternion.imI_mem_imaginaryUnitSphere z

private theorem coeComplex_I : ((Complex.I : ℂ) : ℍ) = ⟨0, 1, 0, 0⟩ := by
  ext <;> simp

private theorem coeComplex_star_eq (z : ℂ) : ((star z : ℂ) : ℍ) = star (z : ℍ) := by
  ext <;> simp

private theorem coeComplex_smul_real (r : ℝ) (z : ℂ) : ((r • z : ℂ) : ℍ) = r • (z : ℍ) := by
  simpa only [Quaternion.sliceEmbed_imI] using
    Quaternion.sliceEmbed_smul (⟨0, 1, 0, 0⟩ : ℍ) r z

omit [NormSMulClass ℍᵐᵒᵖ E] in
private theorem coeComplex_real_smul (r : ℝ) (x : E) :
    x <• ((r : ℂ) : ℍ) = r • x := by
  have hr : ((r : ℂ) : ℍ) = r • (1 : ℍ) := by ext <;> simp
  rw [hr]
  change op (r • (1 : ℍ)) • x = r • x
  rw [op_smul, smul_assoc, op_one, one_smul]

/-- Continuous $\mathbb{R}$-linear equivalence identifying $E$ with `ComplexRep E`. -/
private noncomputable def ofQuatRealLI : E ≃L[ℝ] ComplexRep E where
  toFun := ComplexRep.ofQuat
  invFun := ComplexRep.toQuat
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    ext
    change r • x = x <• ((r : ℂ) : ℍ)
    exact (coeComplex_real_smul r x).symm
  continuous_toFun := ComplexRep.isometry_ofQuat.continuous
  continuous_invFun := ComplexRep.isometry_toQuat.continuous

/-- A function $f : \mathbb{C} \to E$ has right holomorphic derivative $v \in E$ at $z \in
\mathbb{C}$ when $\lim_{h \to 0} (f(z + h) - f(z)) \cdot h^{-1} = v$. -/
def HasRightHolomDerivAt (f : ℂ → E) (v : E) (z : ℂ) : Prop :=
  Filter.Tendsto (fun h : ℂ ↦ (f (z + h) - f z) <• ((h : ℍ)⁻¹)) (𝓝[≠] 0) (𝓝 v)

omit [InnerProductSpace ℝ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
/-- Definitional unfolding of `HasRightHolomDerivAt`. -/
theorem hasRightHolomDerivAt_def (f : ℂ → E) (v : E) (z : ℂ) :
    HasRightHolomDerivAt f v z =
      Filter.Tendsto (fun h : ℂ ↦ (f (z + h) - f z) <• ((h : ℍ)⁻¹)) (𝓝[≠] 0) (𝓝 v) :=
  rfl

/-- Right holomorphic differentiability of $f$ at $z$ with derivative $v$ is equivalent to complex
differentiability of `ComplexRep.ofQuat ∘ f` at $z$ with derivative `ComplexRep.ofQuat v`. -/
theorem hasRightHolomDerivAt_iff_hasDerivAt_ofQuat {f : ℂ → E} {v : E} {z : ℂ} :
    HasRightHolomDerivAt f v z ↔
      HasDerivAt (fun w ↦ ComplexRep.ofQuat (f w)) (ComplexRep.ofQuat v) z := by
  rw [hasRightHolomDerivAt_def, hasDerivAt_iff_tendsto_slope_zero]
  have hfun : (fun t : ℂ ↦ t⁻¹ • (ComplexRep.ofQuat (f (z + t)) - ComplexRep.ofQuat (f z))) =
      fun t : ℂ ↦ ComplexRep.ofQuat ((f (z + t) - f z) <• ((t : ℍ)⁻¹)) := by
    ext t : 1
    rw [← ComplexRep.ofQuat_sub, ← ComplexRep.ofQuat_op_smul_coeComplex, coeComplex_inv_eq]
  rw [hfun]
  exact ⟨fun h ↦ (ComplexRep.isometry_ofQuat.continuous.tendsto v).comp h,
    fun h ↦ (ComplexRep.isometry_toQuat.continuous.tendsto (ComplexRep.ofQuat v)).comp h⟩

/-- A function $f : \mathbb{C} \to E$ is right holomorphic at $z \in \mathbb{C}$ if it admits a
right holomorphic derivative at $z$. -/
def IsRightHolomorphicAt (f : ℂ → E) (z : ℂ) : Prop :=
  ∃ v : E, HasRightHolomDerivAt f v z

omit [InnerProductSpace ℝ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
/-- Definitional unfolding of `IsRightHolomorphicAt`. -/
theorem isRightHolomorphicAt_def (f : ℂ → E) (z : ℂ) :
    IsRightHolomorphicAt f z = ∃ v : E, HasRightHolomDerivAt f v z :=
  rfl

/-- Right holomorphicity at $z$ is equivalent to complex differentiability of
`ComplexRep.ofQuat ∘ f` at $z$. -/
theorem isRightHolomorphicAt_iff_differentiableAt_ofQuat {f : ℂ → E} {z : ℂ} :
    IsRightHolomorphicAt f z ↔ DifferentiableAt ℂ (fun w ↦ ComplexRep.ofQuat (f w)) z := by
  rw [isRightHolomorphicAt_def]
  exact ⟨fun ⟨_, hv⟩ ↦ (hasRightHolomDerivAt_iff_hasDerivAt_ofQuat.mp hv).differentiableAt,
    fun h ↦ ⟨_, hasRightHolomDerivAt_iff_hasDerivAt_ofQuat.mpr h.hasDerivAt⟩⟩

/-- A function $f : \mathbb{C} \to E$ is right holomorphic on a set $\Omega \subseteq \mathbb{C}$ if
it is right holomorphic at every point of $\Omega$. -/
def IsRightHolomorphicOn (f : ℂ → E) (Ω : Set ℂ) : Prop :=
  ∀ z ∈ Ω, IsRightHolomorphicAt f z

omit [InnerProductSpace ℝ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
/-- Definitional unfolding of `IsRightHolomorphicOn`. -/
theorem isRightHolomorphicOn_def (f : ℂ → E) (Ω : Set ℂ) :
    IsRightHolomorphicOn f Ω = ∀ z ∈ Ω, IsRightHolomorphicAt f z :=
  rfl

/-- Pointwise complex-differentiability characterization of `IsRightHolomorphicOn`. -/
theorem isRightHolomorphicOn_iff_forall_differentiableAt_ofQuat {f : ℂ → E} {Ω : Set ℂ} :
    IsRightHolomorphicOn f Ω ↔
      ∀ z ∈ Ω, DifferentiableAt ℂ (fun w ↦ ComplexRep.ofQuat (f w)) z := by
  simp only [isRightHolomorphicOn_def, isRightHolomorphicAt_iff_differentiableAt_ofQuat]

/-- On an open set $\Omega \subseteq \mathbb{C}$, right holomorphicity of $f$ is equivalent to
complex differentiability of `ComplexRep.ofQuat ∘ f` on $\Omega$. -/
theorem isRightHolomorphicOn_iff_differentiableOn_ofQuat {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) :
    IsRightHolomorphicOn f Ω ↔ DifferentiableOn ℂ (fun w ↦ ComplexRep.ofQuat (f w)) Ω := by
  rw [isRightHolomorphicOn_iff_forall_differentiableAt_ofQuat]
  exact ⟨fun h z hz ↦ (h z hz).differentiableWithinAt,
    fun h z hz ↦ (h z hz).differentiableAt (hΩ.mem_nhds hz)⟩

/-- Right holomorphic derivative of $f : \mathbb{C} \to E$ at $z \in \mathbb{C}$, defined via the
complex derivative of `ComplexRep.ofQuat ∘ f`. -/
noncomputable def rightHolomDeriv (f : ℂ → E) (z : ℂ) : E :=
  (deriv (fun w ↦ ComplexRep.ofQuat (f w)) z).toQuat

/-- Definitional unfolding of `rightHolomDeriv`. -/
theorem rightHolomDeriv_def (f : ℂ → E) (z : ℂ) :
    rightHolomDeriv f z = (deriv (fun w ↦ ComplexRep.ofQuat (f w)) z).toQuat :=
  rfl

/-- Mapping `rightHolomDeriv` into `ComplexRep E` recovers `deriv (ComplexRep.ofQuat ∘ f)`. -/
@[simp, grind =]
theorem ofQuat_rightHolomDeriv (f : ℂ → E) (z : ℂ) :
    ComplexRep.ofQuat (rightHolomDeriv f z) = deriv (fun w ↦ ComplexRep.ofQuat (f w)) z :=
  rfl

/-- Iterated $k$-th right holomorphic derivative of $f : \mathbb{C} \to E$ at $z \in \mathbb{C}$. -/
noncomputable def iteratedRightHolomDeriv (k : ℕ) (f : ℂ → E) (z : ℂ) : E :=
  (iteratedDeriv k (fun w ↦ ComplexRep.ofQuat (f w)) z).toQuat

/-- Definitional unfolding of `iteratedRightHolomDeriv`. -/
theorem iteratedRightHolomDeriv_def (k : ℕ) (f : ℂ → E) (z : ℂ) :
    iteratedRightHolomDeriv k f z =
      (iteratedDeriv k (fun w ↦ ComplexRep.ofQuat (f w)) z).toQuat :=
  rfl

/-- Mapping `iteratedRightHolomDeriv` into `ComplexRep E` recovers
`iteratedDeriv k (ComplexRep.ofQuat ∘ f)`. -/
@[simp, grind =]
theorem ofQuat_iteratedRightHolomDeriv (k : ℕ) (f : ℂ → E) (z : ℂ) :
    ComplexRep.ofQuat (iteratedRightHolomDeriv k f z) =
      iteratedDeriv k (fun w ↦ ComplexRep.ofQuat (f w)) z :=
  rfl

/-- The zeroth right holomorphic derivative is the function itself. -/
@[simp, grind =]
theorem iteratedRightHolomDeriv_zero (f : ℂ → E) (z : ℂ) :
    iteratedRightHolomDeriv 0 f z = f z := by
  rw [iteratedRightHolomDeriv_def, iteratedDeriv_zero]

/-- The first iterated right holomorphic derivative equals `rightHolomDeriv`. -/
@[simp, grind =]
theorem iteratedRightHolomDeriv_one (f : ℂ → E) (z : ℂ) :
    iteratedRightHolomDeriv 1 f z = rightHolomDeriv f z := by
  rw [iteratedRightHolomDeriv_def, iteratedDeriv_one, rightHolomDeriv_def]

/-- Successor recursion for `iteratedRightHolomDeriv`. -/
theorem iteratedRightHolomDeriv_succ (k : ℕ) (f : ℂ → E) (z : ℂ) :
    iteratedRightHolomDeriv (k + 1) f z =
      rightHolomDeriv (iteratedRightHolomDeriv k f) z := by
  rw [iteratedRightHolomDeriv_def, iteratedDeriv_succ, rightHolomDeriv_def]
  rfl

/-- Alternative successor recursion differentiating first and iterating $k$ times. -/
theorem iteratedRightHolomDeriv_succ' (k : ℕ) (f : ℂ → E) (z : ℂ) :
    iteratedRightHolomDeriv (k + 1) f z =
      iteratedRightHolomDeriv k (rightHolomDeriv f) z := by
  rw [iteratedRightHolomDeriv_def, iteratedDeriv_succ', iteratedRightHolomDeriv_def]
  rfl

/-- Uniqueness of the right holomorphic derivative at a point. -/
theorem HasRightHolomDerivAt.unique {f : ℂ → E} {v₁ v₂ : E} {z : ℂ}
    (h₁ : HasRightHolomDerivAt f v₁ z) (h₂ : HasRightHolomDerivAt f v₂ z) :
    v₁ = v₂ :=
  congrArg ComplexRep.toQuat <|
    (hasRightHolomDerivAt_iff_hasDerivAt_ofQuat.mp h₁).unique
      (hasRightHolomDerivAt_iff_hasDerivAt_ofQuat.mp h₂)

/-- If $f$ has right holomorphic derivative $v$ at $z$, then `rightHolomDeriv f z = v`. -/
theorem HasRightHolomDerivAt.rightHolomDeriv_eq {f : ℂ → E} {v : E} {z : ℂ}
    (h : HasRightHolomDerivAt f v z) :
    rightHolomDeriv f z = v := by
  rw [rightHolomDeriv_def, (hasRightHolomDerivAt_iff_hasDerivAt_ofQuat.mp h).deriv]

omit [InnerProductSpace ℝ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
/-- Having a right holomorphic derivative implies being right holomorphic at that point. -/
theorem HasRightHolomDerivAt.isRightHolomorphicAt {f : ℂ → E} {v : E} {z : ℂ}
    (h : HasRightHolomDerivAt f v z) :
    IsRightHolomorphicAt f z :=
  ⟨v, h⟩

/-- A function right holomorphic at $z$ has right holomorphic derivative `rightHolomDeriv f z`. -/
theorem IsRightHolomorphicAt.hasRightHolomDerivAt {f : ℂ → E} {z : ℂ}
    (h : IsRightHolomorphicAt f z) :
    HasRightHolomDerivAt f (rightHolomDeriv f z) z := by
  obtain ⟨v, hv⟩ := h
  rwa [hv.rightHolomDeriv_eq]

/-- Right holomorphicity at $z$ implies continuity at $z$. -/
theorem IsRightHolomorphicAt.continuousAt {f : ℂ → E} {z : ℂ}
    (h : IsRightHolomorphicAt f z) : ContinuousAt f z :=
  (ComplexRep.isometry_toQuat.continuous.continuousAt).comp
    (isRightHolomorphicAt_iff_differentiableAt_ofQuat.mp h).continuousAt

/-- Right holomorphicity on $\Omega$ implies continuity on $\Omega$. -/
theorem IsRightHolomorphicOn.continuousOn {f : ℂ → E} {Ω : Set ℂ}
    (h : IsRightHolomorphicOn f Ω) : ContinuousOn f Ω :=
  fun z hz ↦ (h z hz).continuousAt.continuousWithinAt

omit [InnerProductSpace ℝ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
/-- Right holomorphicity is preserved under passing to subsets. -/
theorem IsRightHolomorphicOn.mono {f : ℂ → E} {Ω₁ Ω₂ : Set ℂ}
    (h : IsRightHolomorphicOn f Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    IsRightHolomorphicOn f Ω₁ :=
  fun z hz ↦ h z (hsub hz)

/-- Constant functions have right holomorphic derivative `0`. -/
theorem hasRightHolomDerivAt_const (c : E) (z : ℂ) :
    HasRightHolomDerivAt (fun _ : ℂ ↦ c) 0 z :=
  hasRightHolomDerivAt_iff_hasDerivAt_ofQuat.mpr (hasDerivAt_const z (ComplexRep.ofQuat c))

/-- Constant functions are right holomorphic at every point. -/
theorem isRightHolomorphicAt_const (c : E) (z : ℂ) :
    IsRightHolomorphicAt (fun _ : ℂ ↦ c) z :=
  (hasRightHolomDerivAt_const c z).isRightHolomorphicAt

/-- Constant functions are right holomorphic on every set. -/
theorem isRightHolomorphicOn_const (c : E) (Ω : Set ℂ) :
    IsRightHolomorphicOn (fun _ : ℂ ↦ c) Ω :=
  fun z _ ↦ isRightHolomorphicAt_const c z

/-- The right holomorphic derivative of a constant function is `0`. -/
@[simp]
theorem rightHolomDeriv_const (c : E) (z : ℂ) :
    rightHolomDeriv (fun _ : ℂ ↦ c) z = 0 :=
  (hasRightHolomDerivAt_const c z).rightHolomDeriv_eq

/-- Sum rule for `HasRightHolomDerivAt`. -/
theorem HasRightHolomDerivAt.add {f g : ℂ → E} {u v : E} {z : ℂ}
    (hf : HasRightHolomDerivAt f u z) (hg : HasRightHolomDerivAt g v z) :
    HasRightHolomDerivAt (fun w ↦ f w + g w) (u + v) z := by
  rw [hasRightHolomDerivAt_iff_hasDerivAt_ofQuat] at hf hg ⊢
  exact hf.fun_add hg

/-- Additivity of `IsRightHolomorphicAt`. -/
theorem IsRightHolomorphicAt.add {f g : ℂ → E} {z : ℂ}
    (hf : IsRightHolomorphicAt f z) (hg : IsRightHolomorphicAt g z) :
    IsRightHolomorphicAt (fun w ↦ f w + g w) z :=
  (hf.hasRightHolomDerivAt.add hg.hasRightHolomDerivAt).isRightHolomorphicAt

/-- Additivity of `IsRightHolomorphicOn`. -/
theorem IsRightHolomorphicOn.add {f g : ℂ → E} {Ω : Set ℂ}
    (hf : IsRightHolomorphicOn f Ω) (hg : IsRightHolomorphicOn g Ω) :
    IsRightHolomorphicOn (fun w ↦ f w + g w) Ω :=
  fun z hz ↦ (hf z hz).add (hg z hz)

/-- Negation rule for `HasRightHolomDerivAt`. -/
theorem HasRightHolomDerivAt.neg {f : ℂ → E} {v : E} {z : ℂ}
    (hf : HasRightHolomDerivAt f v z) :
    HasRightHolomDerivAt (fun w ↦ -f w) (-v) z := by
  rw [hasRightHolomDerivAt_iff_hasDerivAt_ofQuat] at hf ⊢
  exact hf.fun_neg

/-- Negation preserves `IsRightHolomorphicAt`. -/
theorem IsRightHolomorphicAt.neg {f : ℂ → E} {z : ℂ}
    (hf : IsRightHolomorphicAt f z) :
    IsRightHolomorphicAt (fun w ↦ -f w) z :=
  hf.hasRightHolomDerivAt.neg.isRightHolomorphicAt

/-- Negation preserves `IsRightHolomorphicOn`. -/
theorem IsRightHolomorphicOn.neg {f : ℂ → E} {Ω : Set ℂ}
    (hf : IsRightHolomorphicOn f Ω) :
    IsRightHolomorphicOn (fun w ↦ -f w) Ω :=
  fun z hz ↦ (hf z hz).neg

/-- Difference rule for `HasRightHolomDerivAt`. -/
theorem HasRightHolomDerivAt.sub {f g : ℂ → E} {u v : E} {z : ℂ}
    (hf : HasRightHolomDerivAt f u z) (hg : HasRightHolomDerivAt g v z) :
    HasRightHolomDerivAt (fun w ↦ f w - g w) (u - v) z := by
  rw [hasRightHolomDerivAt_iff_hasDerivAt_ofQuat] at hf hg ⊢
  exact hf.fun_sub hg

/-- Subtraction preserves `IsRightHolomorphicAt`. -/
theorem IsRightHolomorphicAt.sub {f g : ℂ → E} {z : ℂ}
    (hf : IsRightHolomorphicAt f z) (hg : IsRightHolomorphicAt g z) :
    IsRightHolomorphicAt (fun w ↦ f w - g w) z :=
  (hf.hasRightHolomDerivAt.sub hg.hasRightHolomDerivAt).isRightHolomorphicAt

/-- Subtraction preserves `IsRightHolomorphicOn`. -/
theorem IsRightHolomorphicOn.sub {f g : ℂ → E} {Ω : Set ℂ}
    (hf : IsRightHolomorphicOn f Ω) (hg : IsRightHolomorphicOn g Ω) :
    IsRightHolomorphicOn (fun w ↦ f w - g w) Ω :=
  fun z hz ↦ (hf z hz).sub (hg z hz)

/-- Finite-sum rule for `HasRightHolomDerivAt`. -/
theorem HasRightHolomDerivAt.sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → E} {v : ι → E} {z : ℂ}
    (hf : ∀ i ∈ s, HasRightHolomDerivAt (f i) (v i) z) :
    HasRightHolomDerivAt (fun w ↦ ∑ i ∈ s, f i w) (∑ i ∈ s, v i) z := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasRightHolomDerivAt_const (0 : E) z
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite sums preserve `IsRightHolomorphicOn`. -/
theorem IsRightHolomorphicOn.sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → E} {Ω : Set ℂ}
    (hf : ∀ i ∈ s, IsRightHolomorphicOn (f i) Ω) :
    IsRightHolomorphicOn (fun w ↦ ∑ i ∈ s, f i w) Ω :=
  fun z hz ↦
    (HasRightHolomDerivAt.sum fun i hi ↦
      (hf i hi z hz).hasRightHolomDerivAt).isRightHolomorphicAt

/-- Right scalar multiplication by a constant complex number preserves right holomorphicity. -/
theorem HasRightHolomDerivAt.op_smul_coeComplex_const {f : ℂ → E} {v : E} {z : ℂ}
    (hf : HasRightHolomDerivAt f v z) (c : ℂ) :
    HasRightHolomDerivAt (fun w ↦ f w <• (c : ℍ)) (v <• (c : ℍ)) z := by
  rw [hasRightHolomDerivAt_iff_hasDerivAt_ofQuat] at hf ⊢
  exact hf.fun_const_smul c

/-- Real scalar multiplication by a constant preserves right holomorphicity. -/
theorem HasRightHolomDerivAt.const_smul_real {f : ℂ → E} {v : E} {z : ℂ}
    (hf : HasRightHolomDerivAt f v z) (r : ℝ) :
    HasRightHolomDerivAt (fun w ↦ r • f w) (r • v) z := by
  simpa only [coeComplex_real_smul] using hf.op_smul_coeComplex_const (r : ℂ)

/-- Left multiplication by a constant quaternion preserves right holomorphicity of
$\mathbb{H}$-valued functions. -/
theorem HasRightHolomDerivAt.const_mul_quat {f : ℂ → ℍ} {v : ℍ} {z : ℂ}
    (hf : HasRightHolomDerivAt f v z) (q : ℍ) :
    HasRightHolomDerivAt (fun w ↦ q * f w) (q * v) z := by
  rw [hasRightHolomDerivAt_def] at hf ⊢
  have hfun : (fun h : ℂ ↦ (q * f (z + h) - q * f z) <• ((h : ℍ)⁻¹)) =
      fun h : ℂ ↦ q * ((f (z + h) - f z) <• ((h : ℍ)⁻¹)) := by
    ext h : 1
    change (q * f (z + h) - q * f z) * (h : ℍ)⁻¹ = q * ((f (z + h) - f z) * (h : ℍ)⁻¹)
    rw [← mul_sub, mul_assoc]
  rw [hfun]
  exact ((continuous_const.mul continuous_id).tendsto v).comp hf

/-- Product rule for right multiplication of a right holomorphic function by a complex
differentiable scalar function $g : \mathbb{C} \to \mathbb{C}$. -/
theorem HasRightHolomDerivAt.op_smul_coeComplex {f : ℂ → E} {v : E} {g : ℂ → ℂ} {g' z : ℂ}
    (hf : HasRightHolomDerivAt f v z) (hg : HasDerivAt g g' z) :
    HasRightHolomDerivAt (fun w ↦ f w <• (g w : ℍ))
      (f z <• (g' : ℍ) + v <• (g z : ℍ)) z := by
  rw [hasRightHolomDerivAt_iff_hasDerivAt_ofQuat] at hf ⊢
  have h := hg.fun_smul hf
  rw [add_comm] at h
  exact h

/-- Right multiplication by a complex holomorphic function preserves `IsRightHolomorphicOn`. -/
theorem IsRightHolomorphicOn.op_smul_coeComplex {f : ℂ → E} {g : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : IsRightHolomorphicOn f Ω) (hg : DifferentiableOn ℂ g Ω) :
    IsRightHolomorphicOn (fun w ↦ f w <• (g w : ℍ)) Ω :=
  fun z hz ↦
    ((hf z hz).hasRightHolomDerivAt.op_smul_coeComplex
      ((hg z hz).differentiableAt (hΩ.mem_nhds hz)).hasDerivAt).isRightHolomorphicAt

/-- Composition with a bounded right-linear operator $T : E \to_L[\mathbb{H}^{\mathrm{op}}] E$
preserves `HasRightHolomDerivAt`. -/
theorem HasRightHolomDerivAt.comp_clm {f : ℂ → E} {v : E} {z : ℂ}
    (hf : HasRightHolomDerivAt f v z) (T : E →L[ℍᵐᵒᵖ] E) :
    HasRightHolomDerivAt (fun w ↦ T (f w)) (T v) z := by
  rw [hasRightHolomDerivAt_iff_hasDerivAt_ofQuat] at hf ⊢
  have hT := (toComplexCLM T).hasFDerivAt.comp_hasDerivAt z hf
  simpa only [Function.comp_def, toComplexCLM_ofQuat] using hT

/-- Composition with a bounded right-linear operator preserves `IsRightHolomorphicOn`. -/
theorem IsRightHolomorphicOn.comp_clm {f : ℂ → E} {Ω : Set ℂ}
    (hf : IsRightHolomorphicOn f Ω) (T : E →L[ℍᵐᵒᵖ] E) :
    IsRightHolomorphicOn (fun w ↦ T (f w)) Ω :=
  fun z hz ↦ ((hf z hz).hasRightHolomDerivAt.comp_clm T).isRightHolomorphicAt

/-- The map $x \mapsto \langle x, y \rangle_{\mathbb{H}}$ as a continuous $\mathbb{C}$-linear map
from `ComplexRep E` to `ComplexRep ℍ`. -/
private noncomputable def quatInnerLeftComplexCLM (y : E) : ComplexRep E →L[ℂ] ComplexRep ℍ where
  toFun x := ComplexRep.ofQuat (quatInner x.toQuat y)
  map_add' x₁ x₂ := by
    rw [ComplexRep.toQuat_add, quatInner_add_left, ComplexRep.ofQuat_add]
  map_smul' c x := by
    rw [RingHom.id_apply, ComplexRep.toQuat_smul_complex, quatInner_op_smul_left]
    rfl
  cont := ComplexRep.isometry_ofQuat.continuous.comp
    ((quatInnerCLM.flip y).continuous.comp ComplexRep.isometry_toQuat.continuous)

/-- Pairing a right holomorphic function in the first slot of `quatInner` with a fixed vector $y$
yields an $\mathbb{H}$-valued right holomorphic function. -/
theorem HasRightHolomDerivAt.quatInner_const {f : ℂ → E} {v : E} {z : ℂ}
    (hf : HasRightHolomDerivAt f v z) (y : E) :
    HasRightHolomDerivAt (fun w ↦ quatInner (f w) y) (quatInner v y) z := by
  rw [hasRightHolomDerivAt_iff_hasDerivAt_ofQuat] at hf ⊢
  exact (quatInnerLeftComplexCLM y).hasFDerivAt.comp_hasDerivAt z hf

/-- Pairing with a fixed vector in the second slot of `quatInner` preserves
`IsRightHolomorphicOn`. -/
theorem IsRightHolomorphicOn.quatInner_const {f : ℂ → E} {Ω : Set ℂ}
    (hf : IsRightHolomorphicOn f Ω) (y : E) :
    IsRightHolomorphicOn (fun w ↦ quatInner (f w) y) Ω :=
  fun z hz ↦ ((hf z hz).hasRightHolomDerivAt.quatInner_const y).isRightHolomorphicAt

section HigherDerivatives

variable [CompleteSpace E]

/-- On an open set $\Omega$, `ComplexRep.ofQuat ∘ f` is complex analytic whenever $f$ is right
holomorphic on $\Omega$. -/
theorem IsRightHolomorphicOn.analyticOnNhd_ofQuat {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : IsRightHolomorphicOn f Ω) :
    AnalyticOnNhd ℂ (fun w ↦ ComplexRep.ofQuat (f w)) Ω :=
  ((isRightHolomorphicOn_iff_differentiableOn_ofQuat hΩ).mp hf).analyticOnNhd hΩ

/-- Every iterated right holomorphic derivative of a function right holomorphic on an open set
$\Omega$ is again right holomorphic on $\Omega$. -/
theorem IsRightHolomorphicOn.iteratedRightHolomDeriv {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : IsRightHolomorphicOn f Ω) (k : ℕ) :
    IsRightHolomorphicOn (iteratedRightHolomDeriv k f) Ω := by
  rw [isRightHolomorphicOn_iff_differentiableOn_ofQuat hΩ]
  have hdk : AnalyticOnNhd ℂ (iteratedDeriv k (fun w ↦ ComplexRep.ofQuat (f w))) Ω := by
    rw [iteratedDeriv_eq_iterate]
    exact (hf.analyticOnNhd_ofQuat hΩ).iterated_deriv k
  simpa only [ofQuat_iteratedRightHolomDeriv] using hdk.differentiableOn

private theorem iteratedDeriv_comp_clm_complex {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (L : ComplexRep E →L[ℂ] F) {g : ℂ → ComplexRep E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hg : DifferentiableOn ℂ g Ω) (k : ℕ) {z : ℂ} (hz : z ∈ Ω) :
    iteratedDeriv k (fun w ↦ L (g w)) z = L (iteratedDeriv k g z) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hgk : DifferentiableAt ℂ (iteratedDeriv k g) z := by
      have han : AnalyticAt ℂ (iteratedDeriv k g) z := by
        rw [iteratedDeriv_eq_iterate]
        exact (hg.analyticOnNhd hΩ).iterated_deriv k z hz
      exact han.differentiableAt
    have heq : iteratedDeriv k (fun w ↦ L (g w)) =ᶠ[𝓝 z] fun w ↦ L (iteratedDeriv k g w) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hz, fun w hw ↦ ih hw⟩
    rw [heq.deriv_eq]
    exact (L.hasFDerivAt.comp_hasDerivAt z hgk.hasDerivAt).deriv

/-- Iterated right holomorphic derivatives commute with bounded right-linear operators. -/
theorem iteratedRightHolomDeriv_comp_clm {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : IsRightHolomorphicOn f Ω) (T : E →L[ℍᵐᵒᵖ] E)
    (k : ℕ) {z : ℂ} (hz : z ∈ Ω) :
    iteratedRightHolomDeriv k (fun w ↦ T (f w)) z = T (iteratedRightHolomDeriv k f z) :=
  congrArg ComplexRep.toQuat <|
    iteratedDeriv_comp_clm_complex (toComplexCLM T) hΩ
      ((isRightHolomorphicOn_iff_differentiableOn_ofQuat hΩ).mp hf) k hz

/-- Iterated right holomorphic derivatives commute with `quatInner · y` for fixed $y \in E$. -/
theorem iteratedRightHolomDeriv_quatInner_const {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : IsRightHolomorphicOn f Ω) (y : E)
    (k : ℕ) {z : ℂ} (hz : z ∈ Ω) :
    iteratedRightHolomDeriv k (fun w ↦ quatInner (f w) y) z =
      quatInner (iteratedRightHolomDeriv k f z) y :=
  congrArg ComplexRep.toQuat <|
    iteratedDeriv_comp_clm_complex (quatInnerLeftComplexCLM y) hΩ
      ((isRightHolomorphicOn_iff_differentiableOn_ofQuat hΩ).mp hf) k hz

/-- Leibniz rule for iterated right holomorphic derivatives of $w \mapsto f(w) \cdot g(w)$ with
$g : \mathbb{C} \to \mathbb{C}$ holomorphic on an open set $\Omega$. -/
theorem iteratedRightHolomDeriv_op_smul_holom {f : ℂ → E} {g : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : IsRightHolomorphicOn f Ω) (hg : DifferentiableOn ℂ g Ω)
    (k : ℕ) {z : ℂ} (hz : z ∈ Ω) :
    iteratedRightHolomDeriv k (fun w ↦ f w <• (g w : ℍ)) z =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) •
          (iteratedRightHolomDeriv i f z <• ((iteratedDeriv (k - i) g z : ℂ) : ℍ)) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hderiv_at : ∀ w ∈ Ω,
        iteratedRightHolomDeriv k (fun u ↦ f u <• (g u : ℍ)) w =
          ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) •
              (iteratedRightHolomDeriv i f w <• ((iteratedDeriv (k - i) g w : ℂ) : ℍ)) :=
      fun w hw ↦ ih hw
    have hterm : ∀ i ∈ Finset.range (k + 1),
        HasRightHolomDerivAt
          (fun w ↦ (k.choose i : ℝ) •
            (iteratedRightHolomDeriv i f w <• ((iteratedDeriv (k - i) g w : ℂ) : ℍ)))
          ((k.choose i : ℝ) •
            (iteratedRightHolomDeriv i f z <• ((iteratedDeriv (k - i + 1) g z : ℂ) : ℍ) +
             iteratedRightHolomDeriv (i + 1) f z <• ((iteratedDeriv (k - i) g z : ℂ) : ℍ))) z := by
      intro i _
      have hfi : HasRightHolomDerivAt (iteratedRightHolomDeriv i f)
          (iteratedRightHolomDeriv (i + 1) f z) z := by
        rw [iteratedRightHolomDeriv_succ]
        exact (hf.iteratedRightHolomDeriv hΩ i z hz).hasRightHolomDerivAt
      have hgi : HasDerivAt (iteratedDeriv (k - i) g) (iteratedDeriv (k - i + 1) g z) z := by
        rw [iteratedDeriv_succ]
        have han : AnalyticAt ℂ (iteratedDeriv (k - i) g) z := by
          rw [iteratedDeriv_eq_iterate]
          exact (hg.analyticOnNhd hΩ).iterated_deriv (k - i) z hz
        exact han.differentiableAt.hasDerivAt
      exact (hfi.op_smul_coeComplex hgi).const_smul_real (k.choose i : ℝ)
    have hsum_deriv := HasRightHolomDerivAt.sum hterm
    have heq_nhds :
        iteratedRightHolomDeriv k (fun u ↦ f u <• (g u : ℍ)) =ᶠ[𝓝 z]
          fun w ↦ ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) •
              (iteratedRightHolomDeriv i f w <• ((iteratedDeriv (k - i) g w : ℂ) : ℍ)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hz, fun w hw ↦ hderiv_at w hw⟩
    have hstep : iteratedRightHolomDeriv (k + 1) (fun u ↦ f u <• (g u : ℍ)) z =
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) •
            (iteratedRightHolomDeriv i f z <• ((iteratedDeriv (k - i + 1) g z : ℂ) : ℍ) +
             iteratedRightHolomDeriv (i + 1) f z <• ((iteratedDeriv (k - i) g z : ℂ) : ℍ)) := by
      rw [iteratedRightHolomDeriv_succ, rightHolomDeriv_def]
      have hfeq : (fun w ↦ ComplexRep.ofQuat (iteratedRightHolomDeriv k
            (fun u ↦ f u <• (g u : ℍ)) w)) =ᶠ[𝓝 z]
          fun w ↦ ComplexRep.ofQuat (∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) •
              (iteratedRightHolomDeriv i f w <• ((iteratedDeriv (k - i) g w : ℂ) : ℍ))) :=
        heq_nhds.fun_comp ComplexRep.ofQuat
      rw [hfeq.deriv_eq]
      exact hsum_deriv.rightHolomDeriv_eq
    rw [hstep]
    let A : ℕ → E := fun i ↦
      iteratedRightHolomDeriv i f z <• ((iteratedDeriv (k + 1 - i) g z : ℂ) : ℍ)
    have hsplit :
        (∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) •
            (iteratedRightHolomDeriv i f z <• ((iteratedDeriv (k - i + 1) g z : ℂ) : ℍ) +
             iteratedRightHolomDeriv (i + 1) f z <• ((iteratedDeriv (k - i) g z : ℂ) : ℍ))) =
        (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) • A i) +
          ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) • A (i + 1) := by
      simp_rw [smul_add, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp [A, Nat.sub_add_comm hik]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [A, Nat.succ_sub_succ]
    rw [hsplit]
    have h1 : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) • A i =
        (k.choose 0 : ℝ) • A 0 + ∑ i ∈ Finset.range k, (k.choose (i + 1) : ℝ) • A (i + 1) := by
      rw [Finset.sum_range_succ']
      abel
    have h2 : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) • A (i + 1) =
        (∑ i ∈ Finset.range k, (k.choose i : ℝ) • A (i + 1)) +
          (k.choose k : ℝ) • A (k + 1) :=
      Finset.sum_range_succ _ k
    have h3 : ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) • A i =
        ((k + 1).choose 0 : ℝ) • A 0 +
          (∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℝ) • A (i + 1)) +
            ((k + 1).choose (k + 1) : ℝ) • A (k + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      abel
    rw [h1, h2, h3]
    have hmid :
        (∑ i ∈ Finset.range k, (k.choose (i + 1) : ℝ) • A (i + 1)) +
          ∑ i ∈ Finset.range k, (k.choose i : ℝ) • A (i + 1) =
        ∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℝ) • A (i + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← add_smul, add_comm, ← Nat.cast_add, Nat.choose_succ_succ]
    simp only [Nat.choose_zero_right, Nat.choose_self]
    rw [← hmid]
    abel

end HigherDerivatives

end RightHolomorphicDefs

/-! ### 2. Wirtinger Operators and Four Equivalent Characterizations -/

section WirtingerAndEquivalences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]

/-- Wirtinger holomorphic derivative
$\frac{\partial f}{\partial z} = \frac{1}{2}\left(\frac{\partial f}{\partial x} -
\frac{\partial f}{\partial y} \cdot \mathbf{i}\right)$. -/
noncomputable def wirtingerDz (f : ℂ → E) (z : ℂ) : E :=
  (2 : ℝ)⁻¹ • (fderiv ℝ f z 1 - fderiv ℝ f z Complex.I <• (⟨0, 1, 0, 0⟩ : ℍ))

omit [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
/-- Definitional unfolding of `wirtingerDz`. -/
theorem wirtingerDz_def (f : ℂ → E) (z : ℂ) :
    wirtingerDz f z =
      (2 : ℝ)⁻¹ • (fderiv ℝ f z 1 - fderiv ℝ f z Complex.I <• (⟨0, 1, 0, 0⟩ : ℍ)) :=
  rfl

/-- Wirtinger antiholomorphic derivative
$\frac{\partial f}{\partial \bar{z}} = \frac{1}{2}\left(\frac{\partial f}{\partial x} +
\frac{\partial f}{\partial y} \cdot \mathbf{i}\right)$. -/
noncomputable def wirtingerDbar (f : ℂ → E) (z : ℂ) : E :=
  (2 : ℝ)⁻¹ • (fderiv ℝ f z 1 + fderiv ℝ f z Complex.I <• (⟨0, 1, 0, 0⟩ : ℍ))

omit [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
/-- Definitional unfolding of `wirtingerDbar`. -/
theorem wirtingerDbar_def (f : ℂ → E) (z : ℂ) :
    wirtingerDbar f z =
      (2 : ℝ)⁻¹ • (fderiv ℝ f z 1 + fderiv ℝ f z Complex.I <• (⟨0, 1, 0, 0⟩ : ℍ)) :=
  rfl

omit [InnerProductSpace ℝ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
private theorem op_smul_imI_imI (x : E) :
    (x <• (⟨0, 1, 0, 0⟩ : ℍ)) <• (⟨0, 1, 0, 0⟩ : ℍ) = -x := by
  rw [← mul_smul, ← op_mul, Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere
    Quaternion.imI_mem_imaginaryUnitSphere, op_neg, op_one, neg_smul, one_smul]

omit [NormSMulClass ℍᵐᵒᵖ E] in
/-- Total differential decomposition $df(z)(v) = \frac{\partial f}{\partial z}(z) \cdot v +
\frac{\partial f}{\partial \bar{z}}(z) \cdot \bar{v}$. -/
theorem fderiv_eq_wirtingerDz_add_wirtingerDbar (f : ℂ → E) (z v : ℂ) :
    fderiv ℝ f z v =
      wirtingerDz f z <• (v : ℍ) + wirtingerDbar f z <• ((star v : ℂ) : ℍ) := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
  have hvq : (v : ℍ) = (v.re : ℍ) + v.im • (⟨0, 1, 0, 0⟩ : ℍ) := by ext <;> simp
  have hsvq : ((star v : ℂ) : ℍ) = (v.re : ℍ) - v.im • (⟨0, 1, 0, 0⟩ : ℍ) := by ext <;> simp
  have hreal : ∀ (r : ℝ) (x : E), x <• (r : ℍ) = r • x := fun r x ↦ by
    simpa only [show ((r : ℂ) : ℍ) = (r : ℍ) from rfl] using coeComplex_real_smul r x
  have hsmulI : ∀ (r : ℝ) (x : E), x <• (r • (⟨0, 1, 0, 0⟩ : ℍ)) =
      r • (x <• (⟨0, 1, 0, 0⟩ : ℍ)) := fun r x ↦ by rw [op_smul, smul_assoc]
  have hsum : wirtingerDz f z + wirtingerDbar f z = fderiv ℝ f z 1 := by
    rw [wirtingerDz_def, wirtingerDbar_def, ← smul_add]
    have h2 : (fderiv ℝ f z 1 - fderiv ℝ f z Complex.I <• (⟨0, 1, 0, 0⟩ : ℍ)) +
        (fderiv ℝ f z 1 + fderiv ℝ f z Complex.I <• (⟨0, 1, 0, 0⟩ : ℍ)) =
        (2 : ℝ) • fderiv ℝ f z 1 := by rw [two_smul]; abel
    rw [h2, inv_smul_smul₀ two_ne_zero]
  have hdiff : (wirtingerDz f z - wirtingerDbar f z) <• (⟨0, 1, 0, 0⟩ : ℍ) =
      fderiv ℝ f z Complex.I := by
    rw [wirtingerDz_def, wirtingerDbar_def, ← smul_sub]
    have h2 : (fderiv ℝ f z 1 - fderiv ℝ f z Complex.I <• (⟨0, 1, 0, 0⟩ : ℍ)) -
        (fderiv ℝ f z 1 + fderiv ℝ f z Complex.I <• (⟨0, 1, 0, 0⟩ : ℍ)) =
        -((2 : ℝ) • (fderiv ℝ f z Complex.I <• (⟨0, 1, 0, 0⟩ : ℍ))) := by rw [two_smul]; abel
    rw [h2, smul_neg, inv_smul_smul₀ two_ne_zero, smul_neg, op_smul_imI_imI, neg_neg]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, ← hsum, ← hdiff, hvq, hsvq]
  simp only [op_add, op_sub, add_smul, sub_smul, hreal, hsmulI, smul_add, smul_sub]
  abel

omit [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
/-- Additivity of `wirtingerDbar` on real-differentiable functions. -/
theorem wirtingerDbar_add {f g : ℂ → E} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDbar (fun w ↦ f w + g w) z = wirtingerDbar f z + wirtingerDbar g z := by
  simp only [wirtingerDbar_def, fderiv_fun_add hf hg, add_apply, smul_add]
  abel

omit [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
/-- Subtraction rule for `wirtingerDbar` on real-differentiable functions. -/
theorem wirtingerDbar_sub {f g : ℂ → E} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDbar (fun w ↦ f w - g w) z = wirtingerDbar f z - wirtingerDbar g z := by
  simp only [wirtingerDbar_def, fderiv_fun_sub hf hg, sub_apply, smul_sub, smul_add]
  abel

omit [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] in
/-- Negation rule for `wirtingerDbar`. -/
theorem wirtingerDbar_neg (f : ℂ → E) (z : ℂ) :
    wirtingerDbar (fun w ↦ -f w) z = -wirtingerDbar f z := by
  simp only [wirtingerDbar_def, fderiv_fun_neg, neg_apply, smul_neg, smul_add]
  abel

/-- Cauchy--Riemann characterization of `HasRightHolomDerivAt`: $f$ has right holomorphic
derivative $v$ at $z$ if and only if $f$ is real differentiable at $z$,
$\frac{\partial f}{\partial \bar{z}}(z) = 0$, and $\frac{\partial f}{\partial z}(z) = v$. -/
theorem hasRightHolomDerivAt_iff_wirtingerDbar_eq_zero {f : ℂ → E} {v : E} {z : ℂ} :
    HasRightHolomDerivAt f v z ↔
      DifferentiableAt ℝ f z ∧ wirtingerDbar f z = 0 ∧ wirtingerDz f z = v := by
  rw [hasRightHolomDerivAt_iff_hasDerivAt_ofQuat]
  let F : ℂ → ComplexRep E := fun w ↦ ComplexRep.ofQuat (f w)
  let L : ℂ →L[ℂ] ComplexRep E := (ContinuousLinearMap.id ℂ ℂ).smulRight (ComplexRep.ofQuat v)
  have hF_iff : HasDerivAt F (ComplexRep.ofQuat v) z ↔
      HasFDerivAt (𝕜 := ℝ) F (L.restrictScalars ℝ) z := by
    rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero,
      hasFDerivAt_iff_isLittleO_nhds_zero]
    rfl
  rw [hF_iff]
  constructor
  · intro hF
    have hf_fderiv : HasFDerivAt (𝕜 := ℝ) f
        ((ofQuatRealLI.symm.toContinuousLinearMap).comp (L.restrictScalars ℝ)) z :=
      ofQuatRealLI.symm.toContinuousLinearMap.hasFDerivAt.comp z hF
    have hdiff : DifferentiableAt ℝ f z := hf_fderiv.differentiableAt
    have hfd : ∀ w : ℂ, fderiv ℝ f z w = v <• (w : ℍ) := fun w ↦ by
      rw [hf_fderiv.fderiv]
      rfl
    have h1 : fderiv ℝ f z 1 = v := by simpa using hfd 1
    have hI : fderiv ℝ f z Complex.I = v <• (⟨0, 1, 0, 0⟩ : ℍ) := by
      simpa [coeComplex_I] using hfd Complex.I
    refine ⟨hdiff, ?_, ?_⟩
    · rw [wirtingerDbar_def, h1, hI, op_smul_imI_imI, add_neg_cancel, smul_zero]
    · rw [wirtingerDz_def, h1, hI, op_smul_imI_imI, sub_neg_eq_add, ← two_smul ℝ v,
        inv_smul_smul₀ two_ne_zero]
  · rintro ⟨hdiff, hdbar, hdz⟩
    have hf_eq : ∀ w : ℂ, fderiv ℝ f z w = v <• (w : ℍ) := fun w ↦ by
      rw [fderiv_eq_wirtingerDz_add_wirtingerDbar, hdbar, hdz, smul_zero, add_zero]
    have hF_fderiv : HasFDerivAt (𝕜 := ℝ) F
        (ofQuatRealLI.toContinuousLinearMap.comp (fderiv ℝ f z)) z :=
      ofQuatRealLI.toContinuousLinearMap.hasFDerivAt.comp z hdiff.hasFDerivAt
    have hmap : ofQuatRealLI.toContinuousLinearMap.comp (fderiv ℝ f z) = L.restrictScalars ℝ := by
      ext w : 1
      change ComplexRep.ofQuat (fderiv ℝ f z w) = w • ComplexRep.ofQuat v
      rw [hf_eq w, ComplexRep.ofQuat_op_smul_coeComplex]
    rwa [hmap] at hF_fderiv

/-- For a real-differentiable function at $z$, right holomorphicity at $z$ is equivalent to
$\frac{\partial f}{\partial \bar{z}}(z) = 0$. -/
theorem isRightHolomorphicAt_iff_wirtingerDbar_eq_zero {f : ℂ → E} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    IsRightHolomorphicAt f z ↔ wirtingerDbar f z = 0 := by
  constructor
  · rintro ⟨v, hv⟩
    exact (hasRightHolomDerivAt_iff_wirtingerDbar_eq_zero.mp hv).2.1
  · intro hdbar
    exact ⟨wirtingerDz f z,
      hasRightHolomDerivAt_iff_wirtingerDbar_eq_zero.mpr ⟨hf, hdbar, rfl⟩⟩

/-- For a real-differentiable function on an open set $\Omega$, right holomorphicity on $\Omega$ is
equivalent to $\frac{\partial f}{\partial \bar{z}} \equiv 0$ on $\Omega$. -/
theorem isRightHolomorphicOn_iff_wirtingerDbar_eq_zero {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℝ f Ω) :
    IsRightHolomorphicOn f Ω ↔ ∀ z ∈ Ω, wirtingerDbar f z = 0 := by
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · exact (isRightHolomorphicAt_iff_wirtingerDbar_eq_zero
      ((hf z hz).differentiableAt (hΩ.mem_nhds hz))).mp (h z hz)
  · exact (isRightHolomorphicAt_iff_wirtingerDbar_eq_zero
      ((hf z hz).differentiableAt (hΩ.mem_nhds hz))).mpr (h z hz)

/-- At a point of right holomorphicity, `wirtingerDz f z` equals `rightHolomDeriv f z`. -/
theorem IsRightHolomorphicAt.wirtingerDz_eq {f : ℂ → E} {z : ℂ}
    (hf : IsRightHolomorphicAt f z) :
    wirtingerDz f z = rightHolomDeriv f z :=
  (hasRightHolomDerivAt_iff_wirtingerDbar_eq_zero.mp hf.hasRightHolomDerivAt).2.2

/-- A right holomorphic function at $z$ is real differentiable at $z$. -/
theorem IsRightHolomorphicAt.differentiableAt_real {f : ℂ → E} {z : ℂ}
    (hf : IsRightHolomorphicAt f z) :
    DifferentiableAt ℝ f z :=
  (hasRightHolomDerivAt_iff_wirtingerDbar_eq_zero.mp hf.hasRightHolomDerivAt).1

section PowerSeriesAndTaylor

/-- Formal multilinear series associated to a sequence of vector coefficients `a : ℕ → E` via
`ComplexRep.ofQuat`. -/
private noncomputable def rightPowerSeries (a : ℕ → E) :
    FormalMultilinearSeries ℂ ℂ (ComplexRep E) :=
  fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (ComplexRep.ofQuat (a n))

private theorem rightPowerSeries_apply (a : ℕ → E) (n : ℕ) (w : ℂ) :
    rightPowerSeries a n (fun _ ↦ w) = ComplexRep.ofQuat (a n <• ((w ^ n : ℂ) : ℍ)) := by
  simp [rightPowerSeries, ComplexRep.ofQuat_op_smul_coeComplex]

private theorem norm_rightPowerSeries (a : ℕ → E) (n : ℕ) :
    ‖rightPowerSeries a n‖ = ‖a n‖ := by
  simp [rightPowerSeries, ContinuousMultilinearMap.norm_mkPiRing]

/-- A function represented by a pointwise convergent right power series on `Metric.ball z₀ r` is
right holomorphic on `Metric.ball z₀ r`, with $k$-th right holomorphic derivative at $z_0$ equal to
$k!\, a_k$. -/
theorem isRightHolomorphicOn_of_hasSum_powerSeries [CompleteSpace E] {f : ℂ → E} {a : ℕ → E}
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hsum : ∀ z ∈ Metric.ball z₀ r,
      HasSum (fun n : ℕ ↦ a n <• (((z - z₀) ^ n : ℂ) : ℍ)) (f z)) :
    IsRightHolomorphicOn f (Metric.ball z₀ r) ∧
      ∀ k : ℕ, iteratedRightHolomDeriv k f z₀ = (k.factorial : ℝ) • a k := by
  let p := rightPowerSeries a
  have hr_le : ENNReal.ofReal r ≤ p.radius := by
    refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
    have ht_lt_top : t < ⊤ := lt_of_lt_of_le ht le_top
    lift t to ℝ≥0 using ht_lt_top.ne
    have htr : (t : ℝ) < r := by rwa [ENNReal.coe_lt_ofReal] at ht
    have hz_mem : z₀ + (t : ℂ) ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      simpa using htr
    have hterm : Filter.Tendsto (fun n : ℕ ↦ a n <• ((((t : ℂ)) ^ n : ℂ) : ℍ)) atTop (𝓝 0) := by
      have hs := hsum (z₀ + (t : ℂ)) hz_mem
      simp only [add_sub_cancel_left] at hs
      exact Nat.cofinite_eq_atTop ▸ hs.summable.tendsto_cofinite_zero
    have hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖a n‖ * (t : ℝ) ^ n ≤ C := by
      have hnorm0 :
          Filter.Tendsto (fun n : ℕ ↦ ‖a n <• ((((t : ℂ)) ^ n : ℂ) : ℍ)‖) atTop (𝓝 0) := by
        simpa using hterm.norm
      have hnorm : Filter.Tendsto (fun n : ℕ ↦ ‖a n‖ * (t : ℝ) ^ n) atTop (𝓝 0) :=
        hnorm0.congr fun n ↦ by
          rw [norm_smul, norm_op, norm_coeComplex, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg t.coe_nonneg, mul_comm]
      obtain ⟨C, hC⟩ := hnorm.bddAbove_range
      exact ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩
    obtain ⟨C, hC⟩ := hbdd
    refine p.le_radius_of_bound C fun n ↦ ?_
    simpa only [p, norm_rightPowerSeries] using hC n
  have hfps : HasFPowerSeriesOnBall (fun w ↦ ComplexRep.ofQuat (f w)) p z₀ (ENNReal.ofReal r) :=
    { r_le := hr_le
      r_pos := ENNReal.ofReal_pos.mpr hr
      hasSum := fun {y} hy ↦ by
        have hyr : ‖y‖ < r := by
          rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_ofReal] at hy
          exact hy
        have hmem : z₀ + y ∈ Metric.ball z₀ r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          exact hyr
        have h0 := ofQuatRealLI.toContinuousLinearMap.hasSum (hsum (z₀ + y) hmem)
        change HasSum (fun n : ℕ ↦ ComplexRep.ofQuat (a n <• (((z₀ + y - z₀) ^ n : ℂ) : ℍ)))
          (ComplexRep.ofQuat (f (z₀ + y))) at h0
        simp only [add_sub_cancel_left] at h0
        simpa only [p, rightPowerSeries_apply] using h0 }
  constructor
  · rw [isRightHolomorphicOn_iff_differentiableOn_ofQuat Metric.isOpen_ball]
    have hball : Metric.eball z₀ (ENNReal.ofReal r) = Metric.ball z₀ r := by
      ext w
      rw [Metric.mem_eball, Metric.mem_ball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hr]
    rw [← hball]
    exact hfps.differentiableOn
  · intro k
    have hval : iteratedDeriv k (fun w ↦ ComplexRep.ofQuat (f w)) z₀ =
        (k.factorial : ℂ) • ComplexRep.ofQuat (a k) := by
      rw [iteratedDeriv_eq_iteratedFDeriv, ← hfps.factorial_smul (y := 1) (n := k)]
      simp [p, rightPowerSeries, Nat.cast_smul_eq_nsmul]
    rw [iteratedRightHolomDeriv_def, hval, ComplexRep.toQuat_smul_complex,
      show ((k.factorial : ℂ) : ℍ) = (((k.factorial : ℝ) : ℂ) : ℍ) from by simp,
      coeComplex_real_smul]

/-- A power series $\sum_{n=0}^\infty a_n (z - z_0)^n$ with coefficient bound
$\|a_n\| r^n \le C$ converges on `Metric.ball z₀ r` to a right holomorphic function whose $k$-th
derivative at $z_0$ is $k!\, a_k$. -/
theorem isRightHolomorphicOn_tsum_powerSeries_of_bound [CompleteSpace E]
    {a : ℕ → E} {z₀ : ℂ} {r C : ℝ} (hr : 0 < r) (hC : ∀ n : ℕ, ‖a n‖ * r ^ n ≤ C) :
    let f : ℂ → E := fun z ↦ ∑' n : ℕ, a n <• (((z - z₀) ^ n : ℂ) : ℍ)
    (∀ z ∈ Metric.ball z₀ r, HasSum (fun n : ℕ ↦ a n <• (((z - z₀) ^ n : ℂ) : ℍ)) (f z)) ∧
      IsRightHolomorphicOn f (Metric.ball z₀ r) ∧
      ∀ k : ℕ, iteratedRightHolomDeriv k f z₀ = (k.factorial : ℝ) • a k := by
  intro f
  have hsum : ∀ z ∈ Metric.ball z₀ r,
      HasSum (fun n : ℕ ↦ a n <• (((z - z₀) ^ n : ℂ) : ℍ)) (f z) := by
    intro z hz
    have hzr : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hq_lt : ‖z - z₀‖ / r < 1 := (div_lt_one hr).mpr hzr
    have hq_nonneg : 0 ≤ ‖z - z₀‖ / r := div_nonneg (norm_nonneg _) hr.le
    have hgeom : Summable (fun n : ℕ ↦ max C 0 * (‖z - z₀‖ / r) ^ n) :=
      (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left (max C 0)
    have hnorm_sum : Summable (fun n : ℕ ↦ ‖a n <• (((z - z₀) ^ n : ℂ) : ℍ)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
      rw [norm_smul, norm_op, norm_coeComplex, norm_pow, mul_comm, div_pow]
      have hrn : 0 < r ^ n := pow_pos hr n
      calc ‖a n‖ * ‖z - z₀‖ ^ n
          = (‖a n‖ * r ^ n) * (‖z - z₀‖ ^ n / r ^ n) := by field_simp [hrn.ne']
        _ ≤ max C 0 * (‖z - z₀‖ ^ n / r ^ n) :=
            mul_le_mul_of_nonneg_right ((hC n).trans (le_max_left C 0))
              (div_nonneg (pow_nonneg (norm_nonneg _) _) hrn.le)
    exact hnorm_sum.of_norm.hasSum
  obtain ⟨hhol, hder⟩ := isRightHolomorphicOn_of_hasSum_powerSeries hr hsum
  exact ⟨hsum, hhol, hder⟩

/-- Geometric-bound variant of `isRightHolomorphicOn_tsum_powerSeries_of_bound`: if
$\|a_n\| \le C R^n$ with $R > 0$, then $\sum_{n=0}^\infty a_n (z - z_0)^n$ converges on
`Metric.ball z₀ R⁻¹` to a right holomorphic function with $k$-th derivative $k!\, a_k$ at $z_0$. -/
theorem isRightHolomorphicOn_tsum_powerSeries_of_geom_bound [CompleteSpace E]
    {a : ℕ → E} {z₀ : ℂ} {R C : ℝ} (hR : 0 < R) (hC : ∀ n : ℕ, ‖a n‖ ≤ C * R ^ n) :
    let f : ℂ → E := fun z ↦ ∑' n : ℕ, a n <• (((z - z₀) ^ n : ℂ) : ℍ)
    (∀ z ∈ Metric.ball z₀ R⁻¹, HasSum (fun n : ℕ ↦ a n <• (((z - z₀) ^ n : ℂ) : ℍ)) (f z)) ∧
      IsRightHolomorphicOn f (Metric.ball z₀ R⁻¹) ∧
      ∀ k : ℕ, iteratedRightHolomDeriv k f z₀ = (k.factorial : ℝ) • a k := by
  refine isRightHolomorphicOn_tsum_powerSeries_of_bound (C := C) (inv_pos.mpr hR) fun n ↦ ?_
  calc ‖a n‖ * (R⁻¹) ^ n
      ≤ (C * R ^ n) * (R⁻¹) ^ n :=
        mul_le_mul_of_nonneg_right (hC n) (pow_nonneg (inv_nonneg.mpr hR.le) n)
    _ = C * (R * R⁻¹) ^ n := by rw [mul_assoc, ← mul_pow]
    _ = C := by rw [mul_inv_cancel₀ hR.ne', one_pow, mul_one]

/-- Explicit Taylor series expansion of a right holomorphic function on any open ball contained in
its domain of holomorphicity. -/
theorem IsRightHolomorphicOn.hasSum_taylorSeries_on_ball [CompleteSpace E]
    {f : ℂ → E} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hf : IsRightHolomorphicOn f Ω)
    {z₀ : ℂ} {r : ℝ} (hball : Metric.ball z₀ r ⊆ Ω) {z : ℂ} (hz : z ∈ Metric.ball z₀ r) :
    HasSum
      (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ •
        (Papers.arxiv_2510_19523.iteratedRightHolomDeriv n f z₀ <• (((z - z₀) ^ n : ℂ) : ℍ)))
      (f z) := by
  have hzr : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  obtain ⟨R_real, hR1, hR2⟩ := exists_between hzr
  have hRpos : 0 < R_real := lt_of_le_of_lt (norm_nonneg _) hR1
  let R : ℝ≥0 := ⟨R_real, hRpos.le⟩
  have hcl : Metric.closedBall z₀ R ⊆ Ω := fun w hw ↦ hball (lt_of_le_of_lt hw hR2)
  have hdiff : DifferentiableOn ℂ (fun w ↦ ComplexRep.ofQuat (f w)) (Metric.closedBall z₀ R) :=
    ((isRightHolomorphicOn_iff_differentiableOn_ofQuat hΩ).mp hf).mono hcl
  have hfps := hdiff.hasFPowerSeriesOnBall (show (0 : ℝ≥0) < R from hRpos)
  have hmem : z - z₀ ∈ Metric.eball (0 : ℂ) (R : ℝ≥0∞) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe]
    exact hR1
  have hsumC : HasSum (fun n : ℕ ↦ cauchyPowerSeries (fun w ↦ ComplexRep.ofQuat (f w)) z₀ R n
      (fun _ ↦ z - z₀)) (ComplexRep.ofQuat (f z)) := by
    simpa only [add_sub_cancel] using hfps.hasSum hmem
  have hterm : ∀ n : ℕ,
      cauchyPowerSeries (fun w ↦ ComplexRep.ofQuat (f w)) z₀ R n (fun _ ↦ z - z₀) =
        ComplexRep.ofQuat ((n.factorial : ℝ)⁻¹ •
          (Papers.arxiv_2510_19523.iteratedRightHolomDeriv n f z₀ <•
            (((z - z₀) ^ n : ℂ) : ℍ))) := by
    intro n
    have hcoeff : iteratedDeriv n (fun w ↦ ComplexRep.ofQuat (f w)) z₀ =
        (n.factorial : ℂ) •
          cauchyPowerSeries (fun w ↦ ComplexRep.ofQuat (f w)) z₀ R n (fun _ ↦ 1) := by
      rw [iteratedDeriv_eq_iteratedFDeriv, ← hfps.factorial_smul (y := 1) (n := n),
        Nat.cast_smul_eq_nsmul]
    have hscale :
        cauchyPowerSeries (fun w ↦ ComplexRep.ofQuat (f w)) z₀ R n (fun _ ↦ z - z₀) =
          ((z - z₀) ^ n) •
            cauchyPowerSeries (fun w ↦ ComplexRep.ofQuat (f w)) z₀ R n (fun _ ↦ 1) := by
      simp
    rw [hscale]
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hinv : cauchyPowerSeries (fun w ↦ ComplexRep.ofQuat (f w)) z₀ R n (fun _ ↦ 1) =
        (n.factorial : ℂ)⁻¹ • iteratedDeriv n (fun w ↦ ComplexRep.ofQuat (f w)) z₀ := by
      rw [hcoeff, inv_smul_smul₀ hfac]
    rw [hinv, smul_comm, ← ofQuat_iteratedRightHolomDeriv, ← ComplexRep.ofQuat_op_smul_coeComplex]
    ext
    rw [ComplexRep.toQuat_smul_complex,
      show (((n.factorial : ℂ)⁻¹ : ℂ) : ℍ) = ((((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) : ℍ) by
        push_cast; rfl,
      coeComplex_real_smul]
  simp_rw [hterm] at hsumC
  exact ofQuatRealLI.symm.toContinuousLinearMap.hasSum hsumC

/-- Power-series characterization of right holomorphicity on an open set $\Omega$. -/
theorem isRightHolomorphicOn_iff_hasTaylorSeries [CompleteSpace E] {f : ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) :
    IsRightHolomorphicOn f Ω ↔
      ∀ z₀ ∈ Ω, ∃ r > 0, Metric.ball z₀ r ⊆ Ω ∧
        ∃ a : ℕ → E, ∀ z ∈ Metric.ball z₀ r,
          HasSum (fun n : ℕ ↦ a n <• (((z - z₀) ^ n : ℂ) : ℍ)) (f z) := by
  constructor
  · intro hf z₀ hz₀
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀
    refine ⟨r, hr, hball, fun n ↦ (n.factorial : ℝ)⁻¹ • iteratedRightHolomDeriv n f z₀,
      fun z hz ↦ ?_⟩
    have h := hf.hasSum_taylorSeries_on_ball hΩ hball hz
    refine h.congr_fun fun n ↦ ?_
    change ((n.factorial : ℝ)⁻¹ • iteratedRightHolomDeriv n f z₀) <• (((z - z₀) ^ n : ℂ) : ℍ) =
      (n.factorial : ℝ)⁻¹ • (iteratedRightHolomDeriv n f z₀ <• (((z - z₀) ^ n : ℂ) : ℍ))
    exact smul_comm (op (((z - z₀) ^ n : ℂ) : ℍ)) (n.factorial : ℝ)⁻¹ _
  · intro h z₀ hz₀
    obtain ⟨r, hr, _, a, hsum⟩ := h z₀ hz₀
    exact (isRightHolomorphicOn_of_hasSum_powerSeries hr hsum).1 z₀ (Metric.mem_ball_self hr)

end PowerSeriesAndTaylor

section QuatValuedComponents

/-- Continuous $\mathbb{C}$-linear equivalence identifying `ComplexRep ℍ` with $\mathbb{C} \times
\mathbb{C}$ via left-$\mathbf{j}$ coordinates $q = b + \mathbf{j} c$. -/
private noncomputable def complexRepQuatEquiv : ComplexRep ℍ ≃L[ℂ] ℂ × ℂ where
  toFun q := (quatLeftJst q.toQuat, quatLeftJSnd q.toQuat)
  invFun p := ComplexRep.ofQuat ((p.1 : ℍ) + (⟨0, 0, 1, 0⟩ : ℍ) * (p.2 : ℍ))
  left_inv q := by
    ext : 1
    exact coeComplex_quatLeftJst_add_j_mul_quatLeftJSnd q.toQuat
  right_inv p := by
    ext <;> simp [quatLeftJst_def, quatLeftJSnd_def]
  map_add' q₁ q₂ := by
    ext <;> simp
  map_smul' c q := by
    have hmul : ∀ (x : ℍ), quatLeftJst (x * (c : ℍ)) = c * quatLeftJst x ∧
        quatLeftJSnd (x * (c : ℍ)) = c * quatLeftJSnd x := fun x ↦ by
      constructor <;> apply Complex.ext <;> simp [quatLeftJst_def, quatLeftJSnd_def] <;> ring
    change (quatLeftJst (q.toQuat * (c : ℍ)), quatLeftJSnd (q.toQuat * (c : ℍ))) =
      (c * quatLeftJst q.toQuat, c * quatLeftJSnd q.toQuat)
    rw [(hmul q.toQuat).1, (hmul q.toQuat).2]
  continuous_toFun := by
    have h1 : Continuous fun q : ComplexRep ℍ ↦ quatLeftJst q.toQuat := by
      have : (fun q : ComplexRep ℍ ↦ quatLeftJst q.toQuat) =
          fun q ↦ (q.toQuat.re : ℂ) + (q.toQuat.imI : ℂ) * Complex.I := by
        ext q : 1
        apply Complex.ext <;> simp [quatLeftJst_def]
      rw [this]
      exact (Complex.continuous_ofReal.comp
        (Quaternion.continuous_re.comp ComplexRep.isometry_toQuat.continuous)).add
        ((Complex.continuous_ofReal.comp
          (Quaternion.continuous_imI.comp ComplexRep.isometry_toQuat.continuous)).mul
          continuous_const)
    have h2 : Continuous fun q : ComplexRep ℍ ↦ quatLeftJSnd q.toQuat := by
      have : (fun q : ComplexRep ℍ ↦ quatLeftJSnd q.toQuat) =
          fun q ↦ (q.toQuat.imJ : ℂ) - (q.toQuat.imK : ℂ) * Complex.I := by
        ext q : 1
        apply Complex.ext <;> simp [quatLeftJSnd_def]
      rw [this]
      exact (Complex.continuous_ofReal.comp
        (Quaternion.continuous_imJ.comp ComplexRep.isometry_toQuat.continuous)).sub
        ((Complex.continuous_ofReal.comp
          (Quaternion.continuous_imK.comp ComplexRep.isometry_toQuat.continuous)).mul
          continuous_const)
    exact h1.prodMk h2
  continuous_invFun := by
    refine ComplexRep.isometry_ofQuat.continuous.comp ?_
    have hcoe : Continuous (fun z : ℂ ↦ (z : ℍ)) := by
      have : (fun z : ℂ ↦ (z : ℍ)) = Quaternion.sliceEmbed ⟨0, 1, 0, 0⟩ := by
        ext z : 1
        exact (Quaternion.sliceEmbed_imI z).symm
      rw [this]
      exact Quaternion.continuous_sliceEmbed _
    exact (hcoe.comp continuous_fst).add (continuous_const.mul (hcoe.comp continuous_snd))

/-- Left-$\mathbf{j}$ component characterization of right holomorphicity at a point for
$\mathbb{H}$-valued functions: $f = f_1 + \mathbf{j} f_2$ is right holomorphic at $z$ if and only
if $f_1, f_2 : \mathbb{C} \to \mathbb{C}$ are complex differentiable at $z$. -/
theorem isRightHolomorphicAt_quat_iff_components {f : ℂ → ℍ} {z : ℂ} :
    IsRightHolomorphicAt f z ↔
      DifferentiableAt ℂ (fun w ↦ quatLeftJst (f w)) z ∧
        DifferentiableAt ℂ (fun w ↦ quatLeftJSnd (f w)) z := by
  rw [isRightHolomorphicAt_iff_differentiableAt_ofQuat]
  constructor
  · intro hf
    have hprod : DifferentiableAt ℂ (fun w ↦ (quatLeftJst (f w), quatLeftJSnd (f w))) z :=
      complexRepQuatEquiv.differentiableAt.comp z hf
    exact ⟨hprod.fst, hprod.snd⟩
  · rintro ⟨h1, h2⟩
    have hprod : DifferentiableAt ℂ (fun w ↦ (quatLeftJst (f w), quatLeftJSnd (f w))) z :=
      h1.prodMk h2
    have hcomp := complexRepQuatEquiv.symm.differentiableAt.comp z hprod
    have heq : (fun w ↦ complexRepQuatEquiv.symm (quatLeftJst (f w), quatLeftJSnd (f w))) =
        fun w ↦ ComplexRep.ofQuat (f w) := by
      ext w : 1
      exact complexRepQuatEquiv.symm_apply_apply (ComplexRep.ofQuat (f w))
    rwa [Function.comp_def, heq] at hcomp

/-- Left-$\mathbf{j}$ component characterization of right holomorphicity on an open set $\Omega$ for
$\mathbb{H}$-valued functions. -/
theorem isRightHolomorphicOn_quat_iff_components {f : ℂ → ℍ} {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    IsRightHolomorphicOn f Ω ↔
      DifferentiableOn ℂ (fun z ↦ quatLeftJst (f z)) Ω ∧
        DifferentiableOn ℂ (fun z ↦ quatLeftJSnd (f z)) Ω := by
  simp only [isRightHolomorphicOn_def, isRightHolomorphicAt_quat_iff_components]
  constructor
  · intro h
    exact ⟨fun z hz ↦ (h z hz).1.differentiableWithinAt,
      fun z hz ↦ (h z hz).2.differentiableWithinAt⟩
  · rintro ⟨h1, h2⟩ z hz
    exact ⟨(h1 z hz).differentiableAt (hΩ.mem_nhds hz),
      (h2 z hz).differentiableAt (hΩ.mem_nhds hz)⟩

end QuatValuedComponents

end WirtingerAndEquivalences

/-! ### 3. Identity Theorems and Constant-Modulus Phase Lemma -/

section IdentityAndConstantModulus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [CompleteSpace E]

/-- Identity theorem from a nonempty open subset: two right holomorphic functions on a connected
open set $\Omega$ agreeing on a nonempty open subset $U \subseteq \Omega$ agree on all of
$\Omega$. -/
theorem IsRightHolomorphicOn.eqOn_of_eqOn_nonempty_open {f g : ℂ → E} {Ω U : Set ℂ}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hf : IsRightHolomorphicOn f Ω) (hg : IsRightHolomorphicOn g Ω)
    (hU_sub : U ⊆ Ω) (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (heq : Set.EqOn f g U) :
    Set.EqOn f g Ω := by
  obtain ⟨z₀, hz₀⟩ := hU_ne
  have hF : AnalyticOnNhd ℂ (fun w ↦ ComplexRep.ofQuat (f w)) Ω := hf.analyticOnNhd_ofQuat hΩ
  have hG : AnalyticOnNhd ℂ (fun w ↦ ComplexRep.ofQuat (g w)) Ω := hg.analyticOnNhd_ofQuat hΩ
  have hev : (fun w ↦ ComplexRep.ofQuat (f w)) =ᶠ[𝓝 z₀] (fun w ↦ ComplexRep.ofQuat (g w)) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨U, hU_open.mem_nhds hz₀, fun w hw ↦ congrArg ComplexRep.ofQuat (heq hw)⟩
  have hres := hF.eqOn_of_preconnected_of_eventuallyEq hG hconn (hU_sub hz₀) hev
  intro z hz
  exact congrArg ComplexRep.toQuat (hres hz)

/-- Identity theorem from an accumulation point: a right holomorphic function on a connected open
set $\Omega$ vanishing on a set $s$ with an accumulation point $\omega_0 \in \Omega$ vanishes
identically on $\Omega$. -/
theorem IsRightHolomorphicOn.eqOn_zero_of_accPt {f : ℂ → E} {Ω s : Set ℂ} {ω₀ : ℂ}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (hf : IsRightHolomorphicOn f Ω)
    (hω₀ : ω₀ ∈ Ω) (hacc : AccPt ω₀ (Filter.principal s)) (hzero : ∀ z ∈ s, f z = 0) :
    ∀ z ∈ Ω, f z = 0 := by
  have hF : AnalyticOnNhd ℂ (fun w ↦ ComplexRep.ofQuat (f w)) Ω := hf.analyticOnNhd_ofQuat hΩ
  have hfreq : ∃ᶠ z in 𝓝[≠] ω₀, ComplexRep.ofQuat (f z) = (0 : ComplexRep E) :=
    (accPt_iff_frequently_nhdsNE.mp hacc).mono fun z hz ↦ by simp [hzero z hz]
  have hres := hF.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hconn hω₀ hfreq
  intro z hz
  exact congrArg ComplexRep.toQuat (hres hz)

/-- Identity theorem from vanishing derivatives of all orders at a point $z_0 \in \Omega$. -/
theorem IsRightHolomorphicOn.eqOn_zero_of_iteratedRightHolomDeriv_eq_zero
    {f : ℂ → E} {Ω : Set ℂ} {z₀ : ℂ}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (hf : IsRightHolomorphicOn f Ω)
    (hz₀ : z₀ ∈ Ω)
    (hderiv : ∀ k : ℕ, Papers.arxiv_2510_19523.iteratedRightHolomDeriv k f z₀ = 0) :
    ∀ z ∈ Ω, f z = 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀
  have hzero_ball : Set.EqOn f (fun _ ↦ 0) (Metric.ball z₀ r) := by
    intro z hz
    have hsum := hf.hasSum_taylorSeries_on_ball hΩ hball hz
    have h0 : (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ •
        (Papers.arxiv_2510_19523.iteratedRightHolomDeriv n f z₀ <•
          (((z - z₀) ^ n : ℂ) : ℍ))) = fun _ ↦ 0 := by
      ext n
      simp [hderiv n]
    rw [h0] at hsum
    exact hsum.unique hasSum_zero
  exact hf.eqOn_of_eqOn_nonempty_open hΩ hconn (isRightHolomorphicOn_const 0 Ω)
    hball Metric.isOpen_ball ⟨z₀, Metric.mem_ball_self hr⟩ hzero_ball

/-- A complex holomorphic function of constant modulus $1$ on a connected open set $\Delta$ is a
constant phase $e^{i\theta}$ with $\theta \in [0, 2\pi)$. -/
theorem exists_phase_of_differentiableOn_norm_eq_one {Δ : Set ℂ} {f : ℂ → ℂ}
    (hΔ_open : IsOpen Δ) (hΔ_conn : IsPreconnected Δ)
    (hf : DifferentiableOn ℂ f Δ) (hnorm : ∀ z ∈ Δ, ‖f z‖ = 1) :
    ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ z ∈ Δ, f z = Complex.exp (θ * Complex.I) := by
  rcases Δ.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact ⟨0, ⟨le_rfl, mul_pos two_pos Real.pi_pos⟩, fun z hz ↦ False.elim hz⟩
  · have hmax : IsMaxOn (norm ∘ f) Δ c := fun z hz ↦ by simp [hnorm z hz, hnorm c hc]
    have hconst : Set.EqOn f (Function.const ℂ (f c)) Δ :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hΔ_conn hΔ_open hf hc hmax
    have hwc : Complex.exp ((f c).arg * Complex.I) = f c := by
      simpa [hnorm c hc] using Complex.norm_mul_exp_arg_mul_I (f c)
    by_cases harg : 0 ≤ (f c).arg
    · refine ⟨(f c).arg, ⟨harg, lt_of_le_of_lt (Complex.arg_le_pi _) (by linarith [Real.pi_pos])⟩,
        fun z hz ↦ by rw [hconst hz, Function.const_apply, hwc]⟩
    · push Not at harg
      refine ⟨(f c).arg + 2 * Real.pi,
        ⟨by linarith [Complex.neg_pi_lt_arg (f c), Real.pi_pos], by linarith⟩,
        fun z hz ↦ ?_⟩
      rw [hconst hz, Function.const_apply]
      push_cast
      rw [add_mul, Complex.exp_add, show (2 : ℂ) * ↑Real.pi * Complex.I =
        2 * Real.pi * Complex.I from rfl, Complex.exp_two_pi_mul_I, mul_one, hwc]

end IdentityAndConstantModulus

/-! ### 4. Quadratic $S$-Pencil Wirtinger Derivative and Inner-Product Total Differential -/

section QuadraticPencilAndInnerDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]

/-- Continuous $\mathbb{R}$-bilinear map $(x, w) \mapsto x \cdot \iota_{\mathbb{C}}(w)$ on
$E \times \mathbb{C}$. -/
private noncomputable def opSmulCoeComplexCLM : E →L[ℝ] ℂ →L[ℝ] E :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (x : E) (w : ℂ) ↦ x <• (w : ℍ))
      (fun x₁ x₂ w ↦ smul_add (op (w : ℍ)) x₁ x₂)
      (fun r x w ↦ smul_comm (op (w : ℍ)) r x)
      (fun x w₁ w₂ ↦ by rw [Quaternion.coeComplex_add, op_add, add_smul])
      (fun r x w ↦ by rw [coeComplex_smul_real, op_smul, smul_assoc]))
    1 fun x w ↦ by
      change ‖x <• (w : ℍ)‖ ≤ 1 * ‖x‖ * ‖w‖
      rw [one_mul, norm_smul, norm_op, norm_coeComplex, mul_comm]

/-- Product rule for `wirtingerDbar` applied to $w \mapsto f(w) \cdot \varphi(w)$ with
$\varphi : \mathbb{C} \to \mathbb{C}$ real differentiable at $z$. -/
theorem wirtingerDbar_op_smul_coeComplex {f : ℂ → E} {φ : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hφ : DifferentiableAt ℝ φ z) :
    wirtingerDbar (fun w ↦ f w <• (φ w : ℍ)) z =
      wirtingerDbar f z <• (φ z : ℍ) +
        f z <• (((2 : ℝ)⁻¹ • (fderiv ℝ φ z 1 + fderiv ℝ φ z Complex.I * Complex.I) : ℂ) : ℍ) := by
  have hprod := opSmulCoeComplexCLM.hasFDerivAt_of_bilinear hf.hasFDerivAt hφ.hasFDerivAt
  have hfd : ∀ v : ℂ, fderiv ℝ (fun w ↦ f w <• (φ w : ℍ)) z v =
      (fderiv ℝ f z v) <• (φ z : ℍ) + f z <• ((fderiv ℝ φ z v : ℂ) : ℍ) := fun v ↦ by
    change fderiv ℝ (fun w ↦ opSmulCoeComplexCLM (f w) (φ w)) z v = _
    rw [hprod.fderiv]
    exact add_comm _ _
  have hcomm : ∀ x : E, (x <• (φ z : ℍ)) <• (⟨0, 1, 0, 0⟩ : ℍ) =
      (x <• (⟨0, 1, 0, 0⟩ : ℍ)) <• (φ z : ℍ) := fun x ↦ by
    rw [← mul_smul, ← mul_smul, ← op_mul, ← op_mul,
      show (φ z : ℍ) * (⟨0, 1, 0, 0⟩ : ℍ) = (⟨0, 1, 0, 0⟩ : ℍ) * (φ z : ℍ) by ext <;> simp]
  have hmulI : ∀ c : ℂ, (f z <• (c : ℍ)) <• (⟨0, 1, 0, 0⟩ : ℍ) =
      f z <• (((c * Complex.I : ℂ) : ℍ)) := fun c ↦ by
    rw [← mul_smul, ← op_mul, Quaternion.coeComplex_mul, coeComplex_I]
  rw [wirtingerDbar_def, hfd 1, hfd Complex.I, smul_add (op (⟨0, 1, 0, 0⟩ : ℍ)), hcomm, hmulI]
  have hrearr :
      ((fderiv ℝ f z 1) <• (φ z : ℍ) + f z <• ((fderiv ℝ φ z 1 : ℂ) : ℍ)) +
        ((fderiv ℝ f z Complex.I <• (⟨0, 1, 0, 0⟩ : ℍ)) <• (φ z : ℍ) +
          f z <• (((fderiv ℝ φ z Complex.I * Complex.I : ℂ) : ℍ))) =
      (fderiv ℝ f z 1 + fderiv ℝ f z Complex.I <• (⟨0, 1, 0, 0⟩ : ℍ)) <• (φ z : ℍ) +
        f z <• (((fderiv ℝ φ z 1 + fderiv ℝ φ z Complex.I * Complex.I : ℂ) : ℍ)) := by
    rw [smul_add, Quaternion.coeComplex_add, op_add, add_smul]
    abel
  rw [hrearr, smul_add, wirtingerDbar_def]
  congr 1
  · exact (smul_comm (op (φ z : ℍ)) (2 : ℝ)⁻¹ _).symm
  · rw [coeComplex_smul_real, op_smul, smul_assoc]

/-- For $f$ right holomorphic at $z$, $\frac{\partial}{\partial \bar{z}}(f(\omega)\bar{\omega}) =
f(z)$. -/
theorem wirtingerDbar_op_smul_star {f : ℂ → E} {z : ℂ} (hf : IsRightHolomorphicAt f z) :
    wirtingerDbar (fun ω ↦ f ω <• ((star ω : ℂ) : ℍ)) z = f z := by
  have hconj : HasFDerivAt (𝕜 := ℝ) (star : ℂ → ℂ) Complex.conjCLE.toContinuousLinearMap z :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
  rw [wirtingerDbar_op_smul_coeComplex hf.differentiableAt_real hconj.differentiableAt,
    (isRightHolomorphicAt_iff_wirtingerDbar_eq_zero hf.differentiableAt_real).mp hf,
    smul_zero, zero_add, hconj.fderiv]
  have h1 : (2 : ℝ)⁻¹ •
      (Complex.conjCLE.toContinuousLinearMap (1 : ℂ) +
        Complex.conjCLE.toContinuousLinearMap Complex.I * Complex.I) = 1 := by
    apply Complex.ext
    · simp; norm_num
    · simp
  rw [h1, Quaternion.coeComplex_one, op_one, one_smul]

/-- Wirtinger $\bar{\partial}$-derivative of the quadratic $S$-pencil applied to a right
holomorphic section $\gamma$:
$\frac{\partial}{\partial \bar{z}}(Q_z(T)\gamma(z))\big|_{\omega} = -(T\gamma(\omega) -
\gamma(\omega)\omega)$. -/
theorem wirtingerDbar_sQuadraticPencil_apply (T : E →L[ℍᵐᵒᵖ] E) {γ : ℂ → E} {ω : ℂ}
    (hγ : IsRightHolomorphicAt γ ω) :
    wirtingerDbar (fun z : ℂ ↦ Quaternion.sQuadraticPencil (z : ℍ) T (γ z)) ω =
      -(T (γ ω) - γ ω <• (ω : ℍ)) := by
  let g₁ : ℂ → E := fun z ↦ T (T (γ z)) - T (γ z) <• (z : ℍ)
  let g₂ : ℂ → E := fun z ↦ (T (γ z)) <• ((star z : ℂ) : ℍ)
  let g₃ : ℂ → E := fun z ↦ (γ z <• (z : ℍ)) <• ((star z : ℂ) : ℍ)
  have hfun : (fun z : ℂ ↦ Quaternion.sQuadraticPencil (z : ℍ) T (γ z)) =
      fun z ↦ g₁ z - g₂ z + g₃ z := by
    ext z : 1
    rw [Quaternion.sQuadraticPencil_def, pow_two T]
    simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp]
    have h2re : (2 * (z : ℍ).re) • T (γ z) =
        T (γ z) <• (z : ℍ) + T (γ z) <• ((star z : ℂ) : ℍ) := by
      rw [← coeComplex_real_smul, ← add_smul, ← op_add]
      congr 2
      ext <;> simp [two_mul]
    have hnorm : (‖(z : ℍ)‖ ^ 2) • γ z = (γ z <• (z : ℍ)) <• ((star z : ℂ) : ℍ) := by
      rw [← coeComplex_real_smul, ← mul_smul, ← op_mul, ← Quaternion.coeComplex_mul]
      congr 2
      apply congrArg Quaternion.coeComplex
      apply Complex.ext
      · simp [norm_coeComplex, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      · simp [-Complex.ofReal_pow, mul_comm]
    rw [h2re, hnorm]
    simp only [g₁, g₂, g₃]
    abel
  have hTγ : IsRightHolomorphicAt (fun z ↦ T (γ z)) ω :=
    (hγ.hasRightHolomDerivAt.comp_clm T).isRightHolomorphicAt
  have hTTγ : IsRightHolomorphicAt (fun z ↦ T (T (γ z))) ω :=
    (hTγ.hasRightHolomDerivAt.comp_clm T).isRightHolomorphicAt
  have hγz : IsRightHolomorphicAt (fun z ↦ γ z <• (z : ℍ)) ω :=
    (hγ.hasRightHolomDerivAt.op_smul_coeComplex (hasDerivAt_id ω)).isRightHolomorphicAt
  have hTγz : IsRightHolomorphicAt (fun z ↦ T (γ z) <• (z : ℍ)) ω :=
    (hTγ.hasRightHolomDerivAt.op_smul_coeComplex (hasDerivAt_id ω)).isRightHolomorphicAt
  have hg₁ : IsRightHolomorphicAt g₁ ω := hTTγ.sub hTγz
  have hconj : DifferentiableAt ℝ (star : ℂ → ℂ) ω :=
    Complex.conjCLE.toContinuousLinearMap.differentiableAt
  have hg₂_diff : DifferentiableAt ℝ g₂ ω :=
    (opSmulCoeComplexCLM.hasFDerivAt_of_bilinear
      hTγ.differentiableAt_real.hasFDerivAt hconj.hasFDerivAt).differentiableAt
  have hg₃_diff : DifferentiableAt ℝ g₃ ω :=
    (opSmulCoeComplexCLM.hasFDerivAt_of_bilinear
      hγz.differentiableAt_real.hasFDerivAt hconj.hasFDerivAt).differentiableAt
  rw [hfun, wirtingerDbar_add (hg₁.differentiableAt_real.fun_sub hg₂_diff) hg₃_diff,
    wirtingerDbar_sub hg₁.differentiableAt_real hg₂_diff,
    (isRightHolomorphicAt_iff_wirtingerDbar_eq_zero hg₁.differentiableAt_real).mp hg₁,
    wirtingerDbar_op_smul_star hTγ, wirtingerDbar_op_smul_star hγz]
  abel

/-- Continuous $\mathbb{R}$-linear map $v \mapsto a \cdot \iota_{\mathbb{C}}(v) +
\iota_{\mathbb{C}}(\bar{v}) \cdot b$ encoding the total differential of
$w \mapsto \langle \gamma_1(w), \gamma_2(w) \rangle_{\mathbb{H}}$. -/
noncomputable def quatInnerRightHolomDerivMap (a b : ℍ) : ℂ →L[ℝ] ℍ where
  toLinearMap :=
    { toFun := fun v ↦ a * (v : ℍ) + ((star v : ℂ) : ℍ) * b
      map_add' := fun v₁ v₂ ↦ by
        rw [Quaternion.coeComplex_add, star_add, Quaternion.coeComplex_add, mul_add, add_mul]
        abel
      map_smul' := fun r v ↦ by
        rw [RingHom.id_apply, coeComplex_smul_real, star_smul, star_trivial, coeComplex_smul_real,
          mul_smul_comm, smul_mul_assoc, smul_add] }
  cont := by
    have hcoe : Continuous (fun v : ℂ ↦ (v : ℍ)) := by
      have : (fun v : ℂ ↦ (v : ℍ)) = Quaternion.sliceEmbed ⟨0, 1, 0, 0⟩ := by
        ext v : 1
        exact (Quaternion.sliceEmbed_imI v).symm
      rw [this]
      exact Quaternion.continuous_sliceEmbed _
    exact (continuous_const.mul hcoe).add
      ((hcoe.comp Complex.conjCLE.continuous).mul continuous_const)

/-- Evaluation formula for `quatInnerRightHolomDerivMap`. -/
@[simp, grind =]
theorem quatInnerRightHolomDerivMap_apply (a b : ℍ) (v : ℂ) :
    quatInnerRightHolomDerivMap a b v = a * (v : ℍ) + ((star v : ℂ) : ℍ) * b :=
  rfl

/-- Total differential formula for the quaternionic inner product of two right holomorphic
sections $\gamma_1, \gamma_2 : \mathbb{C} \to E$:
$d\langle \gamma_1, \gamma_2 \rangle_{\mathbb{H}}(v) =
\langle \gamma_1'(z), \gamma_2(z) \rangle_{\mathbb{H}} v +
\bar{v} \langle \gamma_1(z), \gamma_2'(z) \rangle_{\mathbb{H}}$. -/
theorem hasFDerivAt_quatInner_rightHolomorphic {γ₁ γ₂ : ℂ → E} {z : ℂ}
    (hγ₁ : IsRightHolomorphicAt γ₁ z) (hγ₂ : IsRightHolomorphicAt γ₂ z) :
    HasFDerivAt (𝕜 := ℝ) (fun w ↦ quatInner (γ₁ w) (γ₂ w))
      (quatInnerRightHolomDerivMap
        (quatInner (rightHolomDeriv γ₁ z) (γ₂ z))
        (quatInner (γ₁ z) (rightHolomDeriv γ₂ z))) z := by
  have h1 : HasFDerivAt (𝕜 := ℝ) (fun w ↦ quatInnerCLM (γ₁ w))
      (quatInnerCLM.comp (fderiv ℝ γ₁ z)) z :=
    quatInnerCLM.hasFDerivAt.comp z hγ₁.differentiableAt_real.hasFDerivAt
  have hcomb := h1.clm_apply hγ₂.differentiableAt_real.hasFDerivAt
  have heq :
      (quatInnerCLM (γ₁ z)).comp (fderiv ℝ γ₂ z) +
        (quatInnerCLM.comp (fderiv ℝ γ₁ z)).flip (γ₂ z) =
      quatInnerRightHolomDerivMap
        (quatInner (rightHolomDeriv γ₁ z) (γ₂ z))
        (quatInner (γ₁ z) (rightHolomDeriv γ₂ z)) := by
    ext v : 1
    have hfd1 : fderiv ℝ γ₁ z v = rightHolomDeriv γ₁ z <• (v : ℍ) := by
      rw [fderiv_eq_wirtingerDz_add_wirtingerDbar,
        (isRightHolomorphicAt_iff_wirtingerDbar_eq_zero hγ₁.differentiableAt_real).mp hγ₁,
        hγ₁.wirtingerDz_eq, smul_zero, add_zero]
    have hfd2 : fderiv ℝ γ₂ z v = rightHolomDeriv γ₂ z <• (v : ℍ) := by
      rw [fderiv_eq_wirtingerDz_add_wirtingerDbar,
        (isRightHolomorphicAt_iff_wirtingerDbar_eq_zero hγ₂.differentiableAt_real).mp hγ₂,
        hγ₂.wirtingerDz_eq, smul_zero, add_zero]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      quatInnerCLM_apply, quatInnerRightHolomDerivMap_apply, hfd1, hfd2,
      quatInner_op_smul_left, quatInner_op_smul_right, coeComplex_star_eq, add_comm]
  rw [heq] at hcomb
  exact hcomb

/-- Evaluating the real Fréchet derivative of $w \mapsto \langle \gamma_1(w), \gamma_2(w)
\rangle_{\mathbb{H}}$ in direction $v \in \mathbb{C}$. -/
theorem fderiv_quatInner_rightHolomorphic_apply {γ₁ γ₂ : ℂ → E} {z : ℂ}
    (hγ₁ : IsRightHolomorphicAt γ₁ z) (hγ₂ : IsRightHolomorphicAt γ₂ z) (v : ℂ) :
    fderiv ℝ (fun w ↦ quatInner (γ₁ w) (γ₂ w)) z v =
      quatInner (rightHolomDeriv γ₁ z) (γ₂ z) * (v : ℍ) +
        ((star v : ℂ) : ℍ) * quatInner (γ₁ z) (rightHolomDeriv γ₂ z) := by
  rw [(hasFDerivAt_quatInner_rightHolomorphic hγ₁ hγ₂).fderiv, quatInnerRightHolomDerivMap_apply]

/-- Evaluating the real Fréchet derivative of $w \mapsto \langle \gamma_1(w), \gamma_2(w)
\rangle_{\mathbb{H}}$ in the real unit direction $1$. -/
theorem fderiv_quatInner_rightHolomorphic_one {γ₁ γ₂ : ℂ → E} {z : ℂ}
    (hγ₁ : IsRightHolomorphicAt γ₁ z) (hγ₂ : IsRightHolomorphicAt γ₂ z) :
    fderiv ℝ (fun w ↦ quatInner (γ₁ w) (γ₂ w)) z 1 =
      quatInner (rightHolomDeriv γ₁ z) (γ₂ z) + quatInner (γ₁ z) (rightHolomDeriv γ₂ z) := by
  rw [fderiv_quatInner_rightHolomorphic_apply hγ₁ hγ₂ 1]
  simp

/-- Non-splitting witness for the Wirtinger $\partial/\partial z$ derivative of $\bar{g} f$:
because quaternion multiplication does not commute, $\frac{\partial (\bar{g} f)}{\partial z}$ need
not equal $\bar{g} \frac{\partial f}{\partial z}$ even for entire right holomorphic functions
$f, g : \mathbb{C} \to \mathbb{H}$. -/
theorem exists_rightHolomorphic_wirtingerDz_star_mul_ne :
    ∃ f g : ℂ → ℍ, IsRightHolomorphicOn f Set.univ ∧ IsRightHolomorphicOn g Set.univ ∧
      wirtingerDz (fun z ↦ star (g z) * f z) 0 ≠ star (g 0) * wirtingerDz f 0 := by
  refine ⟨fun _ ↦ (⟨0, 0, 1, 0⟩ : ℍ), fun z ↦ (z : ℍ),
    isRightHolomorphicOn_const _ Set.univ, ?_, ?_⟩
  · intro z _
    have h1 : HasRightHolomDerivAt (fun _ : ℂ ↦ (1 : ℍ)) 0 z := hasRightHolomDerivAt_const 1 z
    have hid := h1.op_smul_coeComplex (hasDerivAt_id z)
    refine ⟨1, ?_⟩
    simpa [op_smul_eq_mul] using hid
  · have hprod : (fun z : ℂ ↦ star (z : ℍ) * (⟨0, 0, 1, 0⟩ : ℍ)) =
        fun z : ℂ ↦ (⟨0, 0, 1, 0⟩ : ℍ) * (z : ℍ) := by
      funext z
      ext <;> simp
    have hprod_hol : HasRightHolomDerivAt (fun z : ℂ ↦ (⟨0, 0, 1, 0⟩ : ℍ) * (z : ℍ))
        (⟨0, 0, 1, 0⟩ : ℍ) 0 := by
      have h1 : HasRightHolomDerivAt (fun _ : ℂ ↦ (⟨0, 0, 1, 0⟩ : ℍ)) 0 0 :=
        hasRightHolomDerivAt_const _ 0
      simpa using h1.op_smul_coeComplex (hasDerivAt_id (0 : ℂ))
    have hdz_prod : wirtingerDz (fun z : ℂ ↦ star (z : ℍ) * (⟨0, 0, 1, 0⟩ : ℍ)) 0 =
        ⟨0, 0, 1, 0⟩ := by
      rw [hprod]
      exact (hasRightHolomDerivAt_iff_wirtingerDbar_eq_zero.mp hprod_hol).2.2
    have hdz_f : wirtingerDz (fun _ : ℂ ↦ (⟨0, 0, 1, 0⟩ : ℍ)) 0 = 0 := by
      rw [(isRightHolomorphicAt_const _ 0).wirtingerDz_eq, rightHolomDeriv_const]
    rw [hdz_prod, hdz_f, mul_zero]
    intro h0
    have him := congrArg QuaternionAlgebra.imJ h0
    simp at him

end QuadraticPencilAndInnerDiff

end Papers.arxiv_2510_19523
