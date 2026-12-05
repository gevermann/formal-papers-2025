module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Beals, Jacek Szmigielski, "A
   generalization of the beam problem: Connection to multi-component Camassa-Holm dynamics",
   arXiv:2509.14639 (v1), https://arxiv.org/abs/2509.14639. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Interval.Finset.Fin
public import Papers.arxiv_2509_14639.ZeroCurvature

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis

/-!
# Symmetric Camassa–Holm Operators and Clifford Vector/Bivector Calculus

This module formalizes the symmetric Camassa–Holm differential operators and the Clifford
1-vector / bivector commutator and compatibility calculus from Subsections 2.1 and 2.3 of
Beals and Szmigielski (`arXiv:2509.14639v1`):

1. **Symmetric Camassa–Holm operators**:
   `chSymmOp` (`L_M f = (M f)_x + M f_x`) on normed algebras and `vecChSymmOp`
   (`L_{\vec{M}} u = (u \vec{M})_x + u_x \vec{M}`) on normed spaces.
2. **Clifford 1-vectors and bivectors**:
   `cliffordVec`, `frameInner`, `cliffordVec_injective`, `cliffordVec_mul_add`,
   `cliffordVec_comm`, `cliffordBivec`, `wedgeMat`, `cliffordBivec_eq_zero_iff`,
   `cliffordBivec_injective_of_skew`, `smul_one_add_cliffordVec_eq_zero_iff`, and
   `cliffordBivec_comm_vec` (`[A_cl, M] = 2 ∑ μ, (∑ ν, a_{μν} ε_ν m_ν) e_μ`).
3. **Shared zero-curvature compatibility reduction**:
   `general_cliffordBeam_compat` reduces the `α`-zero-curvature compatibility system for
   `b(x; λ) = u(x) + λ⁻¹ β(x) C` and `a(x) = cliffordBivec F (A x)` to the constraint and
   evolution equations in `Cl(W)` and `ℝ^d`.

## Main declarations

* `chSymmOp`, `chSymmOp_def`, `chSymmOp_eq`, `chSymmOp_real_eq`, `chSymmOp_add_left`,
  `chSymmOp_const_one`, `chSymmOp_eq_symmOp_scalar`
* `vecChSymmOp`, `vecChSymmOp_eq`, `vecChSymmOp_apply`
* `cliffordVec`, `cliffordVec_apply`, `cliffordVec_single`, `cliffordVec_injective`,
  `cliffordVec_inj`
* `frameInner`, `frameInner_def`, `frameInner_eq_bilin`, `frameInner_eq_dotProduct_diagonal`
* `cliffordVec_mul_add`, `cliffordVec_mul_add_eq_sum`, `cliffordVec_comm`
* `cliffordBivec`, `cliffordBivec_apply`, `wedgeMat`, `wedgeMat_apply`, `wedgeMat_transpose`,
  `cliffordVec_comm_eq_cliffordBivec`, `cliffordBivec_eq_zero_iff`,
  `cliffordBivec_injective_of_skew`, `smul_one_add_cliffordVec_eq_zero_iff`
* `cliffordBivec_comm_vec`, `cliffordBivec_comm_vec_eq`
* `hasDerivAt_cliffordVec`, `hasDerivAt_cliffordBivec`, `cliffordVec_vecChSymmOp`,
  `hasDerivAt_pair_vec`
* `general_cliffordBeam_compat`

## Source correspondence

* Subsection 2.1 (`\eqref{eq:Clifdef}`–`\eqref{eq:Cliffbeamcomp}`, `\eqref{eq:VCliff}`):
  `chSymmOp`, `vecChSymmOp`, `cliffordVec`, `cliffordBivec`, `cliffordBivec_comm_vec`,
  `general_cliffordBeam_compat`.

## Formalization Notes

None. Note that in `\eqref{eq:VCliff}`, the source writes `(\vec{M}u)_x + (\vec{M})_x u` as a
typographical slip for `(\vec{M}u)_x + \vec{M} u_x`, matching the component formula
`\eqref{eq:Cliffbeamcomp}` and Examples 2.7 and 2.17; this formalization uses
`L_M f = (M f)_x + M f_x` throughout.
-/

@[expose] public section

namespace Papers.arxiv_2509_14639

open Filter Topology
open scoped Matrix
open scoped Papers.arxiv_2509_14639

/-! ### Right-Acting Symmetric Camassa–Holm Differential Operator -/

/-- Right-acting symmetric Camassa–Holm differential operator `L_M f = (M f)_x + M f_x` on
functions valued in a normed `ℝ`-algebra `A`. -/
noncomputable def chSymmOp {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (M f : ℝ → A) (x : ℝ) : A :=
  symmOp M f x

/-- Definition expansion `chSymmOp M f x = deriv (fun y ↦ M y * f y) x + M x * deriv f x`. -/
lemma chSymmOp_def {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (M f : ℝ → A) (x : ℝ) :
    chSymmOp M f x = deriv (fun y ↦ M y * f y) x + M x * deriv f x :=
  rfl

/-- Expanding `chSymmOp M f x` at points where `M` and `f` are differentiable. -/
theorem chSymmOp_eq {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {M f : ℝ → A} {M' f' : A} {x : ℝ} (hM : HasDerivAt M M' x) (hf : HasDerivAt f f' x) :
    chSymmOp M f x = M' * f x + M x * f' + M x * f' :=
  symmOp_eq hM hf

/-- Scalar specialization of `chSymmOp` on real-valued functions:
`L_m u = (m u)_x + u_x m = m_x u + 2 u_x m`. -/
theorem chSymmOp_real_eq {m u : ℝ → ℝ} {m' u' x : ℝ}
    (hm : HasDerivAt m m' x) (hu : HasDerivAt u u' x) :
    chSymmOp m u x = m' * u x + 2 * (u' * m x) := by
  rw [chSymmOp_eq hm hu]; ring

/-- Linearity of `chSymmOp` in its first argument at differentiable functions. -/
theorem chSymmOp_add_left {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {M₁ M₂ f : ℝ → A} {M₁' M₂' f' : A} {x : ℝ}
    (hM₁ : HasDerivAt M₁ M₁' x) (hM₂ : HasDerivAt M₂ M₂' x) (hf : HasDerivAt f f' x) :
    chSymmOp (fun y ↦ M₁ y + M₂ y) f x = chSymmOp M₁ f x + chSymmOp M₂ f x := by
  rw [chSymmOp_eq (hM₁.fun_add hM₂) hf, chSymmOp_eq hM₁ hf, chSymmOp_eq hM₂ hf]
  simp only [add_mul]; abel

/-- Evaluating `chSymmOp` on the constant function `1` yields the derivative `deriv M x`. -/
theorem chSymmOp_const_one {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (M : ℝ → A) (x : ℝ) :
    chSymmOp M (fun _ ↦ (1 : A)) x = deriv M x := by
  simp [chSymmOp_def]

/-- `chSymmOp` coincides with `symmOp`. -/
theorem chSymmOp_eq_symmOp {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (M f : ℝ → A) (x : ℝ) :
    chSymmOp M f x = symmOp M f x :=
  rfl

/-- Vector-valued symmetric Camassa–Holm differential operator
`L_{\vec{M}} u = (u \vec{M})_x + u_x \vec{M}` acting on functions valued in a normed space `E`. -/
noncomputable def vecChSymmOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℝ → E) (u : ℝ → ℝ) (x : ℝ) : E :=
  deriv (fun y ↦ u y • M y) x + deriv u x • M x

/-- Expanding `vecChSymmOp M u x` at points where `M` and `u` are differentiable. -/
theorem vecChSymmOp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℝ → E} {u : ℝ → ℝ} {M' : E} {u' x : ℝ}
    (hM : HasDerivAt M M' x) (hu : HasDerivAt u u' x) :
    vecChSymmOp M u x = u' • M x + u x • M' + u' • M x := by
  unfold vecChSymmOp
  rw [(hu.fun_smul hM).deriv, hu.deriv, add_comm (u x • M') (u' • M x)]

/-- Componentwise formula for `vecChSymmOp` on coordinate functions `ℝ → (Fin d → ℝ)`. -/
theorem vecChSymmOp_apply {d : ℕ} {m : ℝ → Fin d → ℝ} {u : ℝ → ℝ}
    {m' : Fin d → ℝ} {u' x : ℝ} (hm : HasDerivAt m m' x) (hu : HasDerivAt u u' x) (μ : Fin d) :
    vecChSymmOp m u x μ = chSymmOp (fun y ↦ m y μ) u x := by
  rw [vecChSymmOp_eq hm hu, chSymmOp_real_eq (hasDerivAt_pi.mp hm μ) hu]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-! ### Clifford 1-Vectors, Bivectors, and Commutator Identities -/

section CliffordAlgebraVectors

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {B : LinearMap.BilinForm ℝ W} {d : ℕ}
  (F : CliffordOrthonormalFrame B d)

/-- Linear embedding of coordinate vectors `Fin d → ℝ` into the degree-1 subspace `Cl_1(W)` of
`CliffordAlgebra B.toQuadraticMap` via the orthonormal frame `F`. -/
noncomputable def cliffordVec : (Fin d → ℝ) →ₗ[ℝ] CliffordAlgebra B.toQuadraticMap :=
  (CliffordAlgebra.ι B.toQuadraticMap).comp F.basis.equivFun.symm.toLinearMap

/-- Coordinate expansion `cliffordVec F m = ∑ μ, m μ • ι (F.basis μ)`. -/
theorem cliffordVec_apply (m : Fin d → ℝ) :
    cliffordVec F m = ∑ μ : Fin d, m μ • CliffordAlgebra.ι B.toQuadraticMap (F.basis μ) := by
  simp [cliffordVec, Module.Basis.equivFun_symm_apply, map_sum, map_smul]

/-- Action of `cliffordVec F` on a standard basis vector `Pi.single μ r`. -/
@[simp]
theorem cliffordVec_single (μ : Fin d) (r : ℝ) :
    cliffordVec F (Pi.single μ r) = r • CliffordAlgebra.ι B.toQuadraticMap (F.basis μ) := by
  rw [cliffordVec_apply]; simp

/-- Injectivity of the Clifford 1-vector embedding `cliffordVec F`. -/
theorem cliffordVec_injective : Function.Injective (cliffordVec F) :=
  (CliffordAlgebra.ι_injective B.toQuadraticMap).comp F.basis.equivFun.symm.injective

/-- Two Clifford 1-vectors are equal if and only if their coordinate vectors coincide. -/
@[simp]
theorem cliffordVec_inj (m n : Fin d → ℝ) :
    cliffordVec F m = cliffordVec F n ↔ m = n :=
  (cliffordVec_injective F).eq_iff

/-- Frame inner product `∑ μ, F.sign μ * m μ * c μ` induced by the orthonormal frame `F`. -/
def frameInner (m c : Fin d → ℝ) : ℝ :=
  ∑ μ : Fin d, F.sign μ * m μ * c μ

/-- Coordinate sum formula `frameInner F m c = ∑ μ, F.sign μ * m μ * c μ`. -/
lemma frameInner_def (m c : Fin d → ℝ) :
    frameInner F m c = ∑ μ : Fin d, F.sign μ * m μ * c μ :=
  rfl

/-- Agreement between `frameInner F m c` and the bilinear form `B` evaluated on the frame
reconstructions of `m` and `c`. -/
theorem frameInner_eq_bilin (m c : Fin d → ℝ) :
    frameInner F m c = B (F.basis.equivFun.symm m) (F.basis.equivFun.symm c) := by
  rw [frameInner, Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    F.bilin_basis, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun μ _ ↦ by ring

/-- Matrix dot-product expression `m ⬝ᵥ (Matrix.diagonal F.sign *ᵥ c)` for `frameInner F m c`. -/
theorem frameInner_eq_dotProduct_diagonal (m c : Fin d → ℝ) :
    frameInner F m c = m ⬝ᵥ (Matrix.diagonal F.sign *ᵥ c) := by
  simp only [frameInner, dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun μ _ ↦ by ring

/-- Fundamental anticommutation relation `M C + C M = 2 B(M, C)` for Clifford 1-vectors. -/
theorem cliffordVec_mul_add (m c : Fin d → ℝ) :
    cliffordVec F m * cliffordVec F c + cliffordVec F c * cliffordVec F m =
      algebraMap ℝ (CliffordAlgebra B.toQuadraticMap)
        (2 * B (F.basis.equivFun.symm m) (F.basis.equivFun.symm c)) :=
  CliffordOrthonormalFrame.clifford_ι_mul_add F.isSymm
    (F.basis.equivFun.symm m) (F.basis.equivFun.symm c)

/-- Coordinate form of `cliffordVec_mul_add`: `M C + C M = 2 (∑ μ, ε_μ m_μ c_μ) • 1`. -/
theorem cliffordVec_mul_add_eq_sum (m c : Fin d → ℝ) :
    cliffordVec F m * cliffordVec F c + cliffordVec F c * cliffordVec F m =
      (2 * frameInner F m c) • (1 : CliffordAlgebra B.toQuadraticMap) := by
  rw [cliffordVec_mul_add, ← frameInner_eq_bilin, Algebra.smul_def, mul_one]

lemma sum_fin_pair_split {E : Type*} [AddCommGroup E] {n : ℕ} (g : Fin n → Fin n → E) :
    (∑ μ : Fin n, ∑ ν : Fin n, g μ ν) =
      (∑ μ : Fin n, g μ μ) + ∑ μ : Fin n, ∑ ν ∈ Finset.Ioi μ, (g μ ν + g ν μ) := by
  have hsplit : ∀ μ ν : Fin n,
      g μ ν = (if μ = ν then g μ ν else 0) +
        (if μ < ν then g μ ν else 0) + (if ν < μ then g μ ν else 0) := fun μ ν ↦ by
    rcases lt_trichotomy μ ν with h | rfl | h
    · simp [h, ne_of_lt h, not_lt.mpr (le_of_lt h)]
    · simp
    · simp [h, ne_of_gt h, not_lt.mpr (le_of_lt h)]
  conv_lhs => arg 2; ext μ; arg 2; ext ν; rw [hsplit μ ν]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h1 : (∑ μ : Fin n, ∑ ν : Fin n, if μ < ν then g μ ν else 0) =
      ∑ μ : Fin n, ∑ ν ∈ Finset.Ioi μ, g μ ν :=
    Finset.sum_congr rfl fun μ _ ↦ (Finset.sum_filter _ _).symm.trans (by congr 1; ext ν; simp)
  have h2 : (∑ μ : Fin n, ∑ ν : Fin n, if ν < μ then g μ ν else 0) =
      ∑ μ : Fin n, ∑ ν ∈ Finset.Ioi μ, g ν μ :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun ν _ ↦
      (Finset.sum_filter _ _).symm.trans (by congr 1; ext μ; simp))
  rw [h1, h2, add_assoc]

/-- Commutator expansion of two Clifford 1-vectors:
`[M, C] = 2 ∑ μ < ν, (m_μ c_ν - m_ν c_μ) e_μ e_ν`. -/
theorem cliffordVec_comm (m c : Fin d → ℝ) :
    cliffordVec F m * cliffordVec F c - cliffordVec F c * cliffordVec F m =
      (2 : ℝ) • ∑ μ : Fin d, ∑ ν ∈ Finset.Ioi μ,
        (m μ * c ν - m ν * c μ) •
          (CliffordAlgebra.ι B.toQuadraticMap (F.basis μ) *
            CliffordAlgebra.ι B.toQuadraticMap (F.basis ν)) := by
  let e : Fin d → CliffordAlgebra B.toQuadraticMap :=
    fun μ ↦ CliffordAlgebra.ι B.toQuadraticMap (F.basis μ)
  have hexp : cliffordVec F m * cliffordVec F c - cliffordVec F c * cliffordVec F m =
      ∑ μ : Fin d, ∑ ν : Fin d, (m μ * c ν) • (e μ * e ν - e ν * e μ) := by
    rw [cliffordVec_apply, cliffordVec_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul]
    change (∑ x : Fin d, ∑ x_1 : Fin d, (m x * c x_1) • (e x * e x_1)) -
        (∑ x : Fin d, ∑ x_1 : Fin d, (c x * m x_1) • (e x * e x_1)) =
      ∑ μ : Fin d, ∑ ν : Fin d, (m μ * c ν) • (e μ * e ν - e ν * e μ)
    have hswap : (∑ x : Fin d, ∑ x_1 : Fin d, (c x * m x_1) • (e x * e x_1)) =
        ∑ μ : Fin d, ∑ ν : Fin d, (m μ * c ν) • (e ν * e μ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by rw [mul_comm]
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ν _ ↦ (smul_sub _ _ _).symm
  rw [hexp, sum_fin_pair_split]
  have hdiag : (∑ μ : Fin d, (m μ * c μ) • (e μ * e μ - e μ * e μ)) = 0 := by simp
  rw [hdiag, zero_add, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hanti : e ν * e μ = -(e μ * e ν) := by
    have hadd := CliffordOrthonormalFrame.clifford_basis_mul_add F F.isSymm μ ν
    simp only [ne_of_lt (Finset.mem_Ioi.mp hν), ↓reduceIte, map_zero] at hadd
    exact eq_neg_of_add_eq_zero_right hadd
  change (m μ * c ν) • (e μ * e ν - e ν * e μ) + (m ν * c μ) • (e ν * e μ - e μ * e ν) =
    (2 : ℝ) • ((m μ * c ν - m ν * c μ) • (e μ * e ν))
  rw [hanti, sub_neg_eq_add]
  simp only [smul_add, smul_sub, smul_neg, smul_smul]
  module

/-- Linear map sending a `d × d` real matrix `a` to the Clifford bivector
`∑ μ < ν, a_{μν} e_μ e_ν`. -/
noncomputable def cliffordBivec :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] CliffordAlgebra B.toQuadraticMap where
  toFun a := ∑ μ : Fin d, ∑ ν ∈ Finset.Ioi μ,
    a μ ν • (CliffordAlgebra.ι B.toQuadraticMap (F.basis μ) *
      CliffordAlgebra.ι B.toQuadraticMap (F.basis ν))
  map_add' a b := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r a := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, ← smul_assoc, Finset.smul_sum]

/-- Expanding `cliffordBivec F a` as the upper-triangular sum `∑ μ < ν, a_{μν} e_μ e_ν`. -/
theorem cliffordBivec_apply (a : Matrix (Fin d) (Fin d) ℝ) :
    cliffordBivec F a = ∑ μ : Fin d, ∑ ν ∈ Finset.Ioi μ,
      a μ ν • (CliffordAlgebra.ι B.toQuadraticMap (F.basis μ) *
        CliffordAlgebra.ι B.toQuadraticMap (F.basis ν)) :=
  rfl

/-- Skew-symmetric outer-product matrix `(m ⊗ c - c ⊗ m)_{μν} = m_μ c_ν - m_ν c_μ`. -/
def wedgeMat (m c : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun μ ν ↦ m μ * c ν - m ν * c μ

@[simp] lemma wedgeMat_apply (m c : Fin d → ℝ) (μ ν : Fin d) :
    wedgeMat m c μ ν = m μ * c ν - m ν * c μ := rfl

/-- Skew-symmetry of `wedgeMat m c`. -/
theorem wedgeMat_transpose (m c : Fin d → ℝ) :
    (wedgeMat m c)ᵀ = -wedgeMat m c := by
  ext μ ν; simp [wedgeMat]

/-- Expressing the 1-vector commutator `[M, C]` via `cliffordBivec F (wedgeMat m c)`. -/
theorem cliffordVec_comm_eq_cliffordBivec (m c : Fin d → ℝ) :
    cliffordVec F m * cliffordVec F c - cliffordVec F c * cliffordVec F m =
      (2 : ℝ) • cliffordBivec F (wedgeMat m c) :=
  cliffordVec_comm F m c

private lemma polar_toQuadraticMap_apply (hB : B.IsSymm) (u v : W) :
    QuadraticMap.polar B.toQuadraticMap u v = 2 * B u v := by
  change B (u + v) (u + v) - B u u - B v v = 2 * B u v
  simp only [map_add, LinearMap.add_apply, hB.eq v u]; ring

private lemma isOrthoᵢ_basis :
    (QuadraticMap.associated B.toQuadraticMap).IsOrthoᵢ F.basis := by
  intro μ ν hμν
  change (⅟2 : ℝ) • QuadraticMap.polar B.toQuadraticMap (F.basis μ) (F.basis ν) = 0
  rw [polar_toQuadraticMap_apply F.isSymm, F.bilin_basis, ite_eq_right hμν, mul_zero, smul_zero]

private lemma pair_eq_pair_iff_of_lt {μ ν μ₀ ν₀ : Fin d} (h1 : μ < ν) (h2 : μ₀ < ν₀) :
    ({μ, ν} : Finset (Fin d)) = {μ₀, ν₀} ↔ μ = μ₀ ∧ ν = ν₀ := by
  constructor
  · intro h
    have hμ : μ ∈ ({μ₀, ν₀} : Finset (Fin d)) := h ▸ Finset.mem_insert_self μ {ν}
    have hν : ν ∈ ({μ₀, ν₀} : Finset (Fin d)) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self ν)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hμ hν
    rcases hμ with rfl | rfl <;> rcases hν with rfl | rfl
    · exact False.elim (lt_irrefl _ h1)
    · exact ⟨rfl, rfl⟩
    · exact False.elim (lt_asymm h1 h2)
    · exact False.elim (lt_irrefl _ h1)
  · rintro ⟨rfl, rfl⟩; rfl

private lemma repr_cliffordBivec_pair (a : Matrix (Fin d) (Fin d) ℝ) {μ ν : Fin d} (hμν : μ < ν) :
    (CliffordAlgebra.basis B.toQuadraticMap F.basis).repr (cliffordBivec F a) {μ, ν} = a μ ν := by
  let cB := CliffordAlgebra.basis B.toQuadraticMap F.basis
  have hpair : ∀ {ρ σ : Fin d}, ρ < σ →
      cB {ρ, σ} = CliffordAlgebra.ι B.toQuadraticMap (F.basis ρ) *
        CliffordAlgebra.ι B.toQuadraticMap (F.basis σ) := by
    intro ρ σ hρσ
    rw [CliffordAlgebra.basis_eq_prod_map_sort (isOrthoᵢ_basis F)]
    have hsort : ({ρ, σ} : Finset (Fin d)).sort (· ≤ ·) = [ρ, σ] := by
      rw [Finset.sort_insert (r := (· ≤ ·)) (a := ρ) (s := {σ})
        (fun b hb ↦ by simp only [Finset.mem_singleton] at hb; exact hb ▸ le_of_lt hρσ)
        (by simp [ne_of_lt hρσ]), Finset.sort_singleton]
    simp [hsort]
  have hbiv : cliffordBivec F a = ∑ ρ : Fin d, ∑ σ ∈ Finset.Ioi ρ, a ρ σ • cB {ρ, σ} := by
    rw [cliffordBivec_apply]
    exact Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun σ hσ ↦
      (congrArg (a ρ σ • ·) (hpair (Finset.mem_Ioi.mp hσ))).symm
  rw [hbiv, map_sum, Finset.sum_apply']
  have hterm : ∀ ρ : Fin d,
      (cB.repr (∑ σ ∈ Finset.Ioi ρ, a ρ σ • cB {ρ, σ})) {μ, ν} =
        if ρ = μ then a μ ν else 0 := by
    intro ρ
    rw [map_sum, Finset.sum_apply']
    have hinner : ∀ σ ∈ Finset.Ioi ρ,
        (cB.repr (a ρ σ • cB {ρ, σ})) {μ, ν} =
          if ({ρ, σ} : Finset (Fin d)) = {μ, ν} then a ρ σ else 0 := fun σ _ ↦ by
      rw [map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl hinner]
    by_cases hρ : ρ = μ
    · subst hρ
      have hcongr : (∑ σ ∈ Finset.Ioi ρ,
          if ({ρ, σ} : Finset (Fin d)) = {ρ, ν} then a ρ σ else 0) =
          ∑ σ ∈ Finset.Ioi ρ, if σ = ν then a ρ σ else 0 :=
        Finset.sum_congr rfl fun σ hσ ↦ by
          simp only [pair_eq_pair_iff_of_lt (Finset.mem_Ioi.mp hσ) hμν, true_and]
      rw [hcongr, Finset.sum_ite_eq']; simp [hμν]
    · simp only [ite_eq_right hρ]
      exact Finset.sum_eq_zero fun σ hσ ↦ by
        simp only [pair_eq_pair_iff_of_lt (Finset.mem_Ioi.mp hσ) hμν, hρ, false_and, ↓reduceIte]
  rw [Finset.sum_congr rfl fun ρ _ ↦ hterm ρ, Finset.sum_ite_eq']
  simp

/-- Vanishing criterion for `cliffordBivec F a`: `cliffordBivec F a = 0` if and only if all
strictly upper-triangular entries `a μ ν` (`μ < ν`) vanish. -/
theorem cliffordBivec_eq_zero_iff (a : Matrix (Fin d) (Fin d) ℝ) :
    cliffordBivec F a = 0 ↔ ∀ μ ν : Fin d, μ < ν → a μ ν = 0 := by
  constructor
  · intro h μ ν hμν
    have hr := repr_cliffordBivec_pair F a hμν
    rw [h, map_zero, Finsupp.zero_apply] at hr; exact hr.symm
  · intro h
    rw [cliffordBivec_apply]
    exact Finset.sum_eq_zero fun μ _ ↦ Finset.sum_eq_zero fun ν hν ↦ by
      rw [h μ ν (Finset.mem_Ioi.mp hν), zero_smul]

/-- Injectivity of `cliffordBivec F` restricted to skew-symmetric matrices `aᵀ = -a`. -/
theorem cliffordBivec_injective_of_skew {a b : Matrix (Fin d) (Fin d) ℝ}
    (ha : aᵀ = -a) (hb : bᵀ = -b) (h : cliffordBivec F a = cliffordBivec F b) :
    a = b := by
  have hsub : cliffordBivec F (a - b) = 0 := by rw [map_sub, h, sub_self]
  have hlt : ∀ μ ν : Fin d, μ < ν → a μ ν = b μ ν := fun μ ν hμν ↦
    sub_eq_zero.mp ((cliffordBivec_eq_zero_iff F (a - b)).mp hsub μ ν hμν)
  ext μ ν
  rcases lt_trichotomy μ ν with h1 | rfl | h1
  · exact hlt μ ν h1
  · have ha0 : a μ μ = -a μ μ := by simpa using congrFun (congrFun ha μ) μ
    have hb0 : b μ μ = -b μ μ := by simpa using congrFun (congrFun hb μ) μ
    linarith
  · have ha' : a μ ν = -a ν μ := by simpa using congrFun (congrFun ha ν) μ
    have hb' : b μ ν = -b ν μ := by simpa using congrFun (congrFun hb ν) μ
    rw [ha', hb', hlt ν μ h1]

/-- Direct-sum separation between scalar multiples of `1` and Clifford 1-vectors:
`r • 1 + cliffordVec F m = 0 ↔ r = 0 ∧ m = 0`. -/
theorem smul_one_add_cliffordVec_eq_zero_iff (r : ℝ) (m : Fin d → ℝ) :
    r • (1 : CliffordAlgebra B.toQuadraticMap) + cliffordVec F m = 0 ↔ r = 0 ∧ m = 0 := by
  constructor
  · intro h
    let cB := CliffordAlgebra.basis B.toQuadraticMap F.basis
    have hvec_empty : cB.repr (cliffordVec F m) ∅ = 0 := by
      have hvec : cliffordVec F m = ∑ ρ : Fin d, m ρ • cB {ρ} := by
        rw [cliffordVec_apply]
        exact Finset.sum_congr rfl fun ρ _ ↦
          congrArg (m ρ • ·) (CliffordAlgebra.basis_singleton F.basis ρ).symm
      rw [hvec, map_sum, Finset.sum_apply']
      exact Finset.sum_eq_zero fun ρ _ ↦ by
        rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single,
          Finsupp.single_eq_of_ne (Finset.singleton_ne_empty ρ).symm]
    have h0 := congrArg (fun x ↦ cB.repr x ∅) h
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, map_zero, Finsupp.zero_apply] at h0
    have hOne : cB.repr (1 : CliffordAlgebra B.toQuadraticMap) ∅ = 1 := by
      rw [← CliffordAlgebra.basis_empty F.basis, Module.Basis.repr_self,
        Finsupp.single_eq_same]
    rw [hOne, mul_one, hvec_empty, add_zero] at h0
    refine ⟨h0, ?_⟩
    rw [h0, zero_smul, zero_add, ← map_zero (cliffordVec F)] at h
    exact cliffordVec_injective F h
  · rintro ⟨rfl, rfl⟩; simp

private lemma clifford_basis_bivec_comm_vec (μ ν ρ : Fin d) :
    CliffordAlgebra.ι B.toQuadraticMap (F.basis μ) *
        CliffordAlgebra.ι B.toQuadraticMap (F.basis ν) *
        CliffordAlgebra.ι B.toQuadraticMap (F.basis ρ) -
      CliffordAlgebra.ι B.toQuadraticMap (F.basis ρ) *
        (CliffordAlgebra.ι B.toQuadraticMap (F.basis μ) *
          CliffordAlgebra.ι B.toQuadraticMap (F.basis ν)) =
      (if ν = ρ then (2 * F.sign ρ) • CliffordAlgebra.ι B.toQuadraticMap (F.basis μ) else 0) -
        (if μ = ρ then (2 * F.sign ρ) • CliffordAlgebra.ι B.toQuadraticMap (F.basis ν) else 0) := by
  have hlie := CliffordAlgebra.ι_mul_ι_lie_ι (Q := B.toQuadraticMap)
    (F.basis μ) (F.basis ν) (F.basis ρ)
  rw [Ring.lie_def] at hlie
  rw [hlie, polar_toQuadraticMap_apply F.isSymm, polar_toQuadraticMap_apply F.isSymm,
    F.bilin_basis ν ρ, F.bilin_basis μ ρ, map_sub, map_smul, map_smul]
  split_ifs with h1 h2 <;> simp_all [mul_comm]

/-- Commutator action of a skew-symmetric Clifford bivector `A_cl = cliffordBivec F a` on a
Clifford 1-vector `M = cliffordVec F m`:
`[A_cl, M] = 2 ∑ μ, (∑ ν, a_{μν} ε_ν m_ν) e_μ`. -/
theorem cliffordBivec_comm_vec (a : Matrix (Fin d) (Fin d) ℝ) (ha : aᵀ = -a) (m : Fin d → ℝ) :
    cliffordBivec F a * cliffordVec F m - cliffordVec F m * cliffordBivec F a =
      (2 : ℝ) • ∑ μ : Fin d, (∑ ν : Fin d, a μ ν * F.sign ν * m ν) •
        CliffordAlgebra.ι B.toQuadraticMap (F.basis μ) := by
  let e : Fin d → CliffordAlgebra B.toQuadraticMap :=
    fun μ ↦ CliffordAlgebra.ι B.toQuadraticMap (F.basis μ)
  have hexp : cliffordBivec F a * cliffordVec F m - cliffordVec F m * cliffordBivec F a =
      ∑ μ : Fin d, ∑ ν ∈ Finset.Ioi μ,
        (2 : ℝ) • ((a μ ν * F.sign ν * m ν) • e μ - (a μ ν * F.sign μ * m μ) • e ν) := by
    rw [cliffordBivec_apply, cliffordVec_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.Ioi μ)]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ ρ : Fin d,
        (a μ ν * m ρ) • (e μ * e ν * e ρ) - (m ρ * a μ ν) • (e ρ * (e μ * e ν)) =
          (if ν = ρ then (2 * (a μ ν * F.sign ρ * m ρ)) • e μ else 0) -
            (if μ = ρ then (2 * (a μ ν * F.sign ρ * m ρ)) • e ν else 0) := by
      intro ρ
      rw [mul_comm (m ρ) (a μ ν), ← smul_sub, clifford_basis_bivec_comm_vec F μ ν ρ]
      simp only [smul_sub]
      by_cases h1 : ν = ρ <;> by_cases h2 : μ = ρ
      · subst h1 h2
        simp only [↓reduceIte, smul_smul]
        congr 1 <;> (congr 1; ring)
      · subst h1
        simp only [↓reduceIte, ite_eq_right h2, smul_smul, smul_zero, sub_zero]
        congr 1; ring
      · subst h2
        simp only [↓reduceIte, ite_eq_right h1, smul_smul, smul_zero, zero_sub]
        congr 2; ring
      · simp [h1, h2]
    change ∑ ρ : Fin d,
        ((a μ ν * m ρ) • (e μ * e ν * e ρ) - (m ρ * a μ ν) • (e ρ * (e μ * e ν))) = _
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      smul_sub, smul_smul]
  rw [hexp]
  have hexp2 : (∑ μ : Fin d, ∑ ν ∈ Finset.Ioi μ,
        (2 : ℝ) • ((a μ ν * F.sign ν * m ν) • e μ - (a μ ν * F.sign μ * m μ) • e ν)) =
      (2 : ℝ) • ∑ μ : Fin d, ∑ ν ∈ Finset.Ioi μ,
        ((a μ ν * F.sign ν * m ν) • e μ - (a μ ν * F.sign μ * m μ) • e ν) := by
    simp_rw [Finset.smul_sum]
  rw [hexp2]
  congr 1
  simp_rw [Finset.sum_sub_distrib]
  have hsplit := sum_fin_pair_split (fun μ ν : Fin d ↦ (a μ ν * F.sign ν * m ν) • e μ)
  have hdiag : (∑ μ : Fin d, (a μ μ * F.sign μ * m μ) • e μ) = 0 := by
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    have ha0 : a μ μ = -a μ μ := by simpa using congrFun (congrFun ha μ) μ
    have ha0' : a μ μ = 0 := by linarith
    simp [ha0']
  have hneg : (∑ μ : Fin d, ∑ ν ∈ Finset.Ioi μ, (a ν μ * F.sign μ * m μ) • e ν) =
      -∑ μ : Fin d, ∑ ν ∈ Finset.Ioi μ, (a μ ν * F.sign μ * m μ) • e ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have hskew : a ν μ = -a μ ν := by simpa using congrFun (congrFun ha μ) ν
    rw [hskew]; simp [neg_mul]
  rw [hdiag, zero_add] at hsplit
  simp_rw [Finset.sum_add_distrib, hneg, ← sub_eq_add_neg] at hsplit
  simp_rw [Finset.sum_smul]
  exact hsplit.symm

/-- Vector-matrix form of `cliffordBivec_comm_vec`:
`[cliffordBivec F a, cliffordVec F m] = 2 • cliffordVec F (a *ᵥ (Matrix.diagonal F.sign *ᵥ m))`. -/
theorem cliffordBivec_comm_vec_eq (a : Matrix (Fin d) (Fin d) ℝ) (ha : aᵀ = -a) (m : Fin d → ℝ) :
    cliffordBivec F a * cliffordVec F m - cliffordVec F m * cliffordBivec F a =
      (2 : ℝ) • cliffordVec F (a *ᵥ (Matrix.diagonal F.sign *ᵥ m)) := by
  rw [cliffordBivec_comm_vec F a ha m, cliffordVec_apply]
  refine congrArg _ (Finset.sum_congr rfl fun μ _ ↦ ?_)
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun ν _ ↦ by ring

/-! ### Derivatives of Clifford Vector and Bivector Curves -/

section CliffordCalculus

variable [FiniteDimensional ℝ W]

/-- Differentiating a curve of Clifford 1-vectors `y ↦ cliffordVec F (m y)` componentwise. -/
theorem hasDerivAt_cliffordVec {m : ℝ → Fin d → ℝ} {m' : Fin d → ℝ} {x : ℝ}
    (hm : HasDerivAt m m' x) :
    HasDerivAt (fun y ↦ cliffordVec F (m y)) (cliffordVec F m') x := by
  simp_rw [cliffordVec_apply]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun μ _ ↦
    (hasDerivAt_pi.mp hm μ).smul_const (CliffordAlgebra.ι B.toQuadraticMap (F.basis μ))

/-- Differentiating a curve of Clifford bivectors `y ↦ cliffordBivec F (A y)` entrywise. -/
theorem hasDerivAt_cliffordBivec {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {A' : Matrix (Fin d) (Fin d) ℝ} {x : ℝ} (hA : HasDerivAt A A' x) :
    HasDerivAt (fun y ↦ cliffordBivec F (A y)) (cliffordBivec F A') x := by
  simp_rw [cliffordBivec_apply]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun μ _ ↦
    HasDerivAt.fun_sum (u := Finset.Ioi μ) fun ν _ ↦
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA μ) ν).smul_const
        (CliffordAlgebra.ι B.toQuadraticMap (F.basis μ) *
          CliffordAlgebra.ι B.toQuadraticMap (F.basis ν))

/-- Compatibility of `cliffordVec F` with the symmetric Camassa–Holm differential operator:
`cliffordVec F (vecChSymmOp m u x) = chSymmOp (cliffordVec F ∘ m) (u • 1) x`. -/
theorem cliffordVec_vecChSymmOp {m : ℝ → Fin d → ℝ} {u : ℝ → ℝ}
    {m' : Fin d → ℝ} {u' x : ℝ} (hm : HasDerivAt m m' x) (hu : HasDerivAt u u' x) :
    cliffordVec F (vecChSymmOp m u x) =
      chSymmOp (fun y ↦ cliffordVec F (m y))
        (fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap)) x := by
  rw [vecChSymmOp_eq hm hu, chSymmOp_eq (hasDerivAt_cliffordVec F hm)
    (hu.smul_const (1 : CliffordAlgebra B.toQuadraticMap))]
  simp only [map_add, map_smul, mul_smul_comm, mul_one]
  module

end CliffordCalculus

end CliffordAlgebraVectors

/-! ### Shared Compatibility Reduction for Clifford Matrix String Deformations -/

section SharedCompat

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  {B : LinearMap.BilinForm ℝ W} {d : ℕ} (F : CliffordOrthonormalFrame B d)

lemma skew_deriv_at {A A' : ℝ → Matrix (Fin d) (Fin d) ℝ} {x : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 x) (hA : ∀ y ∈ s, HasDerivAt A (A' y) y)
    (hAskew : ∀ y ∈ s, (A y)ᵀ = -(A y)) :
    (A' x)ᵀ = -(A' x) := by
  have hx : x ∈ s := mem_of_mem_nhds hs
  have h1 : HasDerivAt (fun y μ ν ↦ A y ν μ) (fun μ ν ↦ A' x ν μ) x := by
    rw [hasDerivAt_pi]
    intro μ
    rw [hasDerivAt_pi]
    intro ν
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp (hA x hx) ν) μ
  have h2 : HasDerivAt (fun y μ ν ↦ -(A y μ ν)) (fun μ ν ↦ -(A' x μ ν)) x := by
    rw [hasDerivAt_pi]
    intro μ
    rw [hasDerivAt_pi]
    intro ν
    exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hA x hx) μ) ν).neg
  have hev : (fun y μ ν ↦ A y ν μ) =ᶠ[𝓝 x] fun y μ ν ↦ -(A y μ ν) := by
    filter_upwards [hs] with y hy
    ext μ ν
    exact congrFun (congrFun (hAskew y hy) μ) ν
  exact h1.unique (h2.congr_of_eventuallyEq hev)

private lemma mul_scalar_add_vec_symm (m c : Fin d → ℝ) (r s : ℝ) :
    cliffordVec F m * (r • (1 : CliffordAlgebra B.toQuadraticMap) + s • cliffordVec F c) +
      (r • (1 : CliffordAlgebra B.toQuadraticMap) + s • cliffordVec F c) * cliffordVec F m =
      (2 * r) • cliffordVec F m +
        (2 * s * frameInner F m c) • (1 : CliffordAlgebra B.toQuadraticMap) := by
  have hadd := cliffordVec_mul_add_eq_sum F m c
  have h1 : cliffordVec F m * (s • cliffordVec F c) + (s • cliffordVec F c) * cliffordVec F m =
      s • (cliffordVec F m * cliffordVec F c + cliffordVec F c * cliffordVec F m) := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add]
  have hr : cliffordVec F m * (r • (1 : CliffordAlgebra B.toQuadraticMap)) +
      (r • (1 : CliffordAlgebra B.toQuadraticMap)) * cliffordVec F m =
      (2 * r) • cliffordVec F m := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul, ← smul_add,
      ← two_smul ℝ (cliffordVec F m), smul_smul, mul_comm]
  rw [mul_add, add_mul]
  calc cliffordVec F m * (r • (1 : CliffordAlgebra B.toQuadraticMap)) +
        cliffordVec F m * (s • cliffordVec F c) +
        ((r • (1 : CliffordAlgebra B.toQuadraticMap)) * cliffordVec F m +
          (s • cliffordVec F c) * cliffordVec F m)
      = (cliffordVec F m * (r • (1 : CliffordAlgebra B.toQuadraticMap)) +
          (r • (1 : CliffordAlgebra B.toQuadraticMap)) * cliffordVec F m) +
        (cliffordVec F m * (s • cliffordVec F c) +
          (s • cliffordVec F c) * cliffordVec F m) := by abel
    _ = (2 * r) • cliffordVec F m +
          (2 * s * frameInner F m c) • (1 : CliffordAlgebra B.toQuadraticMap) := by
        rw [hr, h1, hadd, smul_smul]
        congr 2; ring

/-- General compatibility reduction for `α`-Clifford matrix string deformations with ansatz
`b(x; λ) = u(x) • 1 + (λ⁻¹ β(x)) • C` and `a(x) = cliffordBivec F (A x)`. -/
theorem general_cliffordBeam_compat
    {β β' β'' u u' u'' u''' : ℝ → ℝ} {m m' : ℝ → Fin d → ℝ} {c : Fin d → ℝ}
    {A A' : ℝ → Matrix (Fin d) (Fin d) ℝ} (m_t : Fin d → ℝ)
    {alpha lam x : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 x) (hlam : lam ≠ 0)
    (hβ₁ : ∀ y ∈ s, HasDerivAt β (β' y) y) (hβ₂ : ∀ y ∈ s, HasDerivAt β' (β'' y) y)
    (hβ₃ : HasDerivAt β'' 0 x)
    (hu₁ : ∀ y ∈ s, HasDerivAt u (u' y) y) (hu₂ : ∀ y ∈ s, HasDerivAt u' (u'' y) y)
    (hu₃ : HasDerivAt u'' (u''' x) x) (hm₁ : HasDerivAt m (m' x) x)
    (hA₁ : ∀ y ∈ s, HasDerivAt A (A' y) y) (hAskew : ∀ y ∈ s, (A y)ᵀ = -(A y))
    (hαβ : alpha * β' x = 0) :
    let M : ℝ → CliffordAlgebra B.toQuadraticMap := fun y ↦ cliffordVec F (m y)
    let C_cl : CliffordAlgebra B.toQuadraticMap := cliffordVec F c
    let b : ℝ → CliffordAlgebra B.toQuadraticMap :=
      fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap) + (lam⁻¹ * β y) • C_cl
    let b' : ℝ → CliffordAlgebra B.toQuadraticMap :=
      fun y ↦ u' y • (1 : CliffordAlgebra B.toQuadraticMap) + (lam⁻¹ * β' y) • C_cl
    let b'' : ℝ → CliffordAlgebra B.toQuadraticMap :=
      fun y ↦ u'' y • (1 : CliffordAlgebra B.toQuadraticMap) + (lam⁻¹ * β'' y) • C_cl
    let b''' : ℝ → CliffordAlgebra B.toQuadraticMap :=
      fun y ↦ u''' y • (1 : CliffordAlgebra B.toQuadraticMap)
    let a : ℝ → CliffordAlgebra B.toQuadraticMap := fun y ↦ cliffordBivec F (A y)
    let a' : ℝ → CliffordAlgebra B.toQuadraticMap := fun y ↦ cliffordBivec F (A' y)
    let M_t : CliffordAlgebra B.toQuadraticMap := cliffordVec F m_t
    HasDerivAt M (cliffordVec F (m' x)) x ∧
    (∀ y ∈ s, HasDerivAt b (b' y) y) ∧ (∀ y ∈ s, HasDerivAt b' (b'' y) y) ∧
    HasDerivAt b'' (b''' x) x ∧ (∀ y ∈ s, HasDerivAt a (a' y) y) ∧
    (∀ y ∈ s, a' y + lam • (b y * M y - M y * b y) = 0 ↔
      ∀ μ ν : Fin d, μ < ν → A' y μ ν = 2 * β y * (m y μ * c ν - m y ν * c μ)) ∧
    ((lam • M_t = -(1 / 2 : ℝ) • b''' x + (2 * alpha) • b' x +
        (lam / 2) • (deriv (fun y ↦ M y * b y + b y * M y) x +
          M x * b' x + b' x * M x + (a x * M x - M x * a x))) ↔
      (u''' x - 4 * alpha * u' x = 2 * frameInner F (vecChSymmOp m β x) c ∧
        M_t = chSymmOp M (fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap)) x +
          (1 / 2 : ℝ) • (a x * M x - M x * a x))) := by
  intro M C_cl b b' b'' b''' a a' M_t
  have hx : x ∈ s := mem_of_mem_nhds hs
  have hM₁ : HasDerivAt M (cliffordVec F (m' x)) x := hasDerivAt_cliffordVec F hm₁
  have hb₁ : ∀ y ∈ s, HasDerivAt b (b' y) y := fun y hy ↦
    ((hu₁ y hy).smul_const (1 : CliffordAlgebra B.toQuadraticMap)).fun_add
      (((hβ₁ y hy).const_mul lam⁻¹).smul_const C_cl)
  have hb₂ : ∀ y ∈ s, HasDerivAt b' (b'' y) y := fun y hy ↦
    ((hu₂ y hy).smul_const (1 : CliffordAlgebra B.toQuadraticMap)).fun_add
      (((hβ₂ y hy).const_mul lam⁻¹).smul_const C_cl)
  have hb₃ : HasDerivAt b'' (b''' x) x := by
    have h0 : HasDerivAt (fun y ↦ (lam⁻¹ * β'' y) • C_cl) 0 x := by
      simpa using ((hβ₃.const_mul lam⁻¹).smul_const C_cl)
    simpa [b'''] using (hu₃.smul_const (1 : CliffordAlgebra B.toQuadraticMap)).fun_add h0
  have ha₁ : ∀ y ∈ s, HasDerivAt a (a' y) y := fun y hy ↦ hasDerivAt_cliffordBivec F (hA₁ y hy)
  refine ⟨hM₁, hb₁, hb₂, hb₃, ha₁, ?_, ?_⟩
  · intro y hy
    have hcomm : b y * M y - M y * b y =
        (-(2 * lam⁻¹ * β y)) • cliffordBivec F (wedgeMat (m y) c) := by
      have hcommCM : C_cl * M y - M y * C_cl =
          -(2 : ℝ) • cliffordBivec F (wedgeMat (m y) c) := by
        rw [← neg_sub (M y * C_cl) (C_cl * M y), cliffordVec_comm_eq_cliffordBivec, neg_smul]
      have h1 : b y * M y - M y * b y = (lam⁻¹ * β y) • (C_cl * M y - M y * C_cl) := by
        dsimp only [b]
        rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc,
          mul_smul_comm, mul_smul_comm, one_mul, mul_one]
        module
      rw [h1, hcommCM, smul_smul]
      congr 1; ring
    have hcomb : a' y + lam • (b y * M y - M y * b y) =
        cliffordBivec F (A' y - (2 * β y) • wedgeMat (m y) c) := by
      rw [hcomm, smul_smul]
      have hlam' : lam * -(2 * lam⁻¹ * β y) = -(2 * β y) := by field_simp [hlam]
      rw [hlam', neg_smul, ← sub_eq_add_neg, map_sub, map_smul]
    rw [hcomb, cliffordBivec_eq_zero_iff]
    exact forall₃_congr fun μ ν _ ↦ by simp [sub_eq_zero]
  · have hfi : HasDerivAt (fun y ↦ frameInner F (m y) c) (frameInner F (m' x) c) x := by
      simp_rw [frameInner]
      exact HasDerivAt.fun_sum (u := Finset.univ) fun μ _ ↦
        ((hasDerivAt_pi.mp hm₁ μ).const_mul (F.sign μ)).mul_const (c μ)
    have hMb_deriv : deriv (fun y ↦ M y * b y + b y * M y) x =
        (2 * u' x) • M x + (2 * u x) • cliffordVec F (m' x) +
          (2 * lam⁻¹ * (β' x * frameInner F (m x) c + β x * frameInner F (m' x) c)) •
            (1 : CliffordAlgebra B.toQuadraticMap) := by
      have hsum : (fun y ↦ M y * b y + b y * M y) =
          fun y ↦ (2 * u y) • M y + (2 * lam⁻¹ * (β y * frameInner F (m y) c)) •
            (1 : CliffordAlgebra B.toQuadraticMap) := by
        ext y
        dsimp only [M, b, C_cl]
        rw [mul_scalar_add_vec_symm]
        congr 2; ring
      have hd1 := ((hu₁ x hx).const_mul 2).fun_smul hM₁
      have hd2 := (((hβ₁ x hx).fun_mul hfi).const_mul (2 * lam⁻¹)).smul_const
        (1 : CliffordAlgebra B.toQuadraticMap)
      rw [hsum, (hd1.fun_add hd2).deriv, add_comm ((2 * u x) • cliffordVec F (m' x))]
    have hMb'_eq : M x * b' x + b' x * M x =
        (2 * u' x) • M x + (2 * lam⁻¹ * β' x * frameInner F (m x) c) •
          (1 : CliffordAlgebra B.toQuadraticMap) := by
      simpa only [mul_assoc] using mul_scalar_add_vec_symm F (m x) c (u' x) (lam⁻¹ * β' x)
    have hinner_vec : frameInner F (vecChSymmOp m β x) c =
        β' x * frameInner F (m x) c + β x * frameInner F (m' x) c +
          β' x * frameInner F (m x) c := by
      simp only [frameInner, vecChSymmOp_eq hm₁ (hβ₁ x hx), Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      have hterm : ∀ μ : Fin d,
          F.sign μ * (β' x * m x μ + β x * m' x μ + β' x * m x μ) * c μ =
            β' x * (F.sign μ * m x μ * c μ) + β x * (F.sign μ * m' x μ * c μ) +
              β' x * (F.sign μ * m x μ * c μ) := fun μ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hrhs_split :
        -(1 / 2 : ℝ) • b''' x + (2 * alpha) • b' x +
          (lam / 2) • (deriv (fun y ↦ M y * b y + b y * M y) x +
            M x * b' x + b' x * M x + (a x * M x - M x * a x)) =
        (-(1 / 2 : ℝ) * u''' x + 2 * alpha * u' x + frameInner F (vecChSymmOp m β x) c) •
          (1 : CliffordAlgebra B.toQuadraticMap) +
        lam • (chSymmOp M (fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap)) x +
          (1 / 2 : ℝ) • (a x * M x - M x * a x)) := by
      rw [add_assoc (deriv (fun y ↦ M y * b y + b y * M y) x) (M x * b' x) (b' x * M x),
        hMb_deriv, hMb'_eq]
      have h2αb' : (2 * alpha) • b' x =
          (2 * alpha * u' x) • (1 : CliffordAlgebra B.toQuadraticMap) := by
        simp only [b', smul_add, smul_smul]
        have h0 : 2 * alpha * (lam⁻¹ * β' x) = 0 := by
          calc 2 * alpha * (lam⁻¹ * β' x) = 2 * lam⁻¹ * (alpha * β' x) := by ring
            _ = 0 := by rw [hαβ, mul_zero]
        rw [h0, zero_smul, add_zero]
      have hch : chSymmOp M (fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap)) x =
          (2 * u' x) • M x + u x • cliffordVec F (m' x) := by
        rw [chSymmOp_eq hM₁ ((hu₁ x hx).smul_const (1 : CliffordAlgebra B.toQuadraticMap))]
        dsimp only [M]
        simp only [mul_smul_comm, mul_one]
        module
      rw [h2αb', hch]
      dsimp only [b''']
      simp only [smul_add, smul_smul]
      have hlam1 : lam / 2 * (2 * lam⁻¹ * (β' x * frameInner F (m x) c +
          β x * frameInner F (m' x) c)) +
          lam / 2 * (2 * lam⁻¹ * β' x * frameInner F (m x) c) =
          frameInner F (vecChSymmOp m β x) c := by
        rw [hinner_vec]; field_simp [hlam]
      have hlam2 : lam / 2 * (2 * u' x) + lam / 2 * (2 * u' x) = lam * (2 * u' x) := by ring
      have hlam3 : lam / 2 * (2 * u x) = lam * u x := by ring
      have hlam4 : lam / 2 = lam * (1 / 2 : ℝ) := by ring
      rw [← hlam1, ← hlam2, ← hlam3, ← hlam4]
      simp only [add_smul]
      module
    rw [hrhs_split]
    have hevol_vec :
        chSymmOp M (fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap)) x +
          (1 / 2 : ℝ) • (a x * M x - M x * a x) =
        cliffordVec F (vecChSymmOp m u x + A x *ᵥ (Matrix.diagonal F.sign *ᵥ m x)) := by
      rw [map_add, cliffordVec_vecChSymmOp F hm₁ (hu₁ x hx)]
      congr 1; rw [cliffordBivec_comm_vec_eq F (A x) (hAskew x hx) (m x), smul_smul]; norm_num
    constructor
    · intro heq
      have heq' : lam • M_t = (-(1 / 2 : ℝ) * u''' x + 2 * alpha * u' x +
          frameInner F (vecChSymmOp m β x) c) • (1 : CliffordAlgebra B.toQuadraticMap) +
          lam • cliffordVec F (vecChSymmOp m u x + A x *ᵥ (Matrix.diagonal F.sign *ᵥ m x)) := by
        rwa [← hevol_vec]
      have hzero : (-(1 / 2 : ℝ) * u''' x + 2 * alpha * u' x +
          frameInner F (vecChSymmOp m β x) c) • (1 : CliffordAlgebra B.toQuadraticMap) +
          cliffordVec F (lam • (vecChSymmOp m u x +
            A x *ᵥ (Matrix.diagonal F.sign *ᵥ m x) - m_t)) = 0 := by
        rw [map_smul, map_sub, smul_sub]
        have hheq'' : (-(1 / 2 : ℝ) * u''' x + 2 * alpha * u' x +
            frameInner F (vecChSymmOp m β x) c) • (1 : CliffordAlgebra B.toQuadraticMap) +
            (lam • cliffordVec F (vecChSymmOp m u x + A x *ᵥ (Matrix.diagonal F.sign *ᵥ m x)) -
              lam • cliffordVec F m_t) = 0 := by
          calc (-(1 / 2 : ℝ) * u''' x + 2 * alpha * u' x +
                frameInner F (vecChSymmOp m β x) c) • (1 : CliffordAlgebra B.toQuadraticMap) +
                (lam • cliffordVec F (vecChSymmOp m u x + A x *ᵥ (Matrix.diagonal F.sign *ᵥ m x)) -
                  lam • cliffordVec F m_t)
              = ((-(1 / 2 : ℝ) * u''' x + 2 * alpha * u' x +
                  frameInner F (vecChSymmOp m β x) c) • (1 : CliffordAlgebra B.toQuadraticMap) +
                lam • cliffordVec F (vecChSymmOp m u x +
                  A x *ᵥ (Matrix.diagonal F.sign *ᵥ m x))) - lam • M_t := by
                  simp only [M_t]; module
            _ = lam • M_t - lam • M_t := by rw [← heq']
            _ = 0 := sub_self _
        exact hheq''
      obtain ⟨hs0, hv0⟩ := (smul_one_add_cliffordVec_eq_zero_iff F _ _).mp hzero
      refine ⟨by linarith, ?_⟩
      rcases smul_eq_zero.mp hv0 with h0 | hv0'
      · exact False.elim (hlam h0)
      · have hsub : m_t = vecChSymmOp m u x + A x *ᵥ (Matrix.diagonal F.sign *ᵥ m x) :=
          (sub_eq_zero.mp hv0').symm
        rw [hevol_vec, ← hsub]
    · rintro ⟨hu_eq, hm_eq⟩
      have hs0 : -(1 / 2 : ℝ) * u''' x + 2 * alpha * u' x +
          frameInner F (vecChSymmOp m β x) c = 0 := by linarith
      have hv0 : m_t = vecChSymmOp m u x + A x *ᵥ (Matrix.diagonal F.sign *ᵥ m x) :=
        cliffordVec_injective F (hm_eq.trans hevol_vec)
      rw [hevol_vec, hs0, zero_smul, zero_add, ← hv0]

lemma hasDerivAt_pair_vec {m₀ m₁ : ℝ → ℝ} {m₀' m₁' x : ℝ}
    (hm₀ : HasDerivAt m₀ m₀' x) (hm₁ : HasDerivAt m₁ m₁' x) :
    HasDerivAt (fun y ↦ ![m₀ y, m₁ y]) ![m₀', m₁'] x := by
  rw [hasDerivAt_pi]; intro μ; fin_cases μ <;> simpa using ‹_›

end SharedCompat

end Papers.arxiv_2509_14639
