module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun He, Xiaosong Peng, Yi Zhang, "Multiple
   Rota-Baxter algebra and multiple Rota-Baxter modules", arXiv:2504.16643v1,
   https://arxiv.org/abs/2504.16643. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Papers.arxiv_2504_16643.HomFunctor
public import Papers.arxiv_2504_16643.OperatorRing
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic

/-!
# Tensor Products of Multiple Rota–Baxter Modules and Tensor–Hom Adjunction

This module formalizes $(R, P_\Omega)$-bilinear maps, the quotient-group construction of the tensor
product $M \otimes_{(R, P_\Omega)} N$ of a right and a left multiple Rota–Baxter module, its bridge
to the balanced tensor product over the operator ring $R_{\mathrm{MRB}}\langle Q_\Omega\rangle$,
additive tensor functors into $\mathbf{Ab}$, bimodule-induced multiple Rota–Baxter module structures
on tensor products, and the tensor–$\mathrm{Hom}$ adjunction under standard Lean axioms.

## Main declarations

- `IsMRBBilinear`, `IsMRBTensorProduct`, `IsMRBTensorProduct.uniqueAddEquiv`:
  $(R, P_\Omega)$-bilinear maps $\varphi : M \times N \to G$, universal property of the tensor
  product $M \otimes_{(R, P_\Omega)} N$, and canonical uniqueness up to additive isomorphism.
- `mrbTensorRelSet`, `mrbTensorRelSubgroup`, `MRBTensor`, `MRBTensor.zeta`, `MRBTensor.tmul`,
  `MRBTensor.isMRBBilinear_zeta`, `MRBTensor.induction_on`, `MRBTensor.lift`, `MRBTensor.hom_ext`,
  `MRBTensor.liftEquiv`, `MRBTensor.isMRBTensorProduct_mrbTensor`: explicit quotient construction
  $G / I$ on `FreeAbelianGroup (M × N)`, pure-tensor calculus, and proof of the universal property.
- `mrbTensorEquivOperatorTensor`, `MRBTensor.op_smul_tmul_barOp`,
  `mrbTensorOperatorRingRightAddEquiv`: canonical additive isomorphism identifying
  $M \otimes_{(R, P_\Omega)} N$ with the balanced tensor product
  $M \otimes_{R_{\mathrm{MRB}}\langle Q_\Omega\rangle} N$ over the operator ring, together with the
  right-unit additive isomorphism
  $M \otimes_{(R, P_\Omega)} R_{\mathrm{MRB}}\langle Q_\Omega\rangle \simeq+ M$.
- `MRBTensor.map`, `MRBTensor.congr`, `leftTensorMRBFunctor`, `leftTensorMRBCatFunctor`,
  `rightTensorMRBFunctor`, `rightTensorMRBCatFunctor`: bifunctoriality on morphisms and additive
  covariant tensor functors $F_M : {}_{(R, P_\Omega)}\mathbf{Mod} \to \mathbf{Ab}$ and
  $G_M : \mathbf{Mod}_{(R, P_\Omega)} \to \mathbf{Ab}$.
- `TensorBimodLeft`, `tensorBimodLeftOp`, `IsMRBBimodule.isLeftMRBModule_tensorBimodLeft`,
  `TensorBimodRight`, `tensorBimodRightOp`, `IsMRBBimodule.isRightMRBModule_tensorBimodRight`,
  `TensorBimodRight.mapDomain`, `tensorBimodRightFunctor`: bimodule-induced left and right
  $(R', P'_\Omega)$-module structures and covariant additive functor $- \otimes_{(R, P_\Omega)} S$.
- `mrbTensorHomLinearEquiv`, `mrbTensorHomAdjunction`: $k$-linear tensor–$\mathrm{Hom}$ isomorphism
  $\mathrm{Hom}_{(R', P'_\Omega)}(M \otimes_{(R, P_\Omega)} S, T) \simeq_k
  \mathrm{Hom}_{(R, P_\Omega)}(M, \mathrm{Hom}_{(R', P'_\Omega)}(S, T))$ and categorical adjunction
  $(- \otimes_{(R, P_\Omega)} S) \dashv \mathrm{Hom}_{(R', P'_\Omega)}(S, -)$, accompanied by
  non-commutative multi-operator benchmark realizations.

## Source correspondence

- `main.tex` (`arXiv:2504.16643v1`, Section 4.1, lines 1347–1519):
  - Definition 4.1(a, b) (lines 1350–1375): `IsMRBBilinear`, `IsMRBTensorProduct`,
    `IsMRBTensorProduct.uniqueAddEquiv`.
  - Theorem 4.2 (lines 1379–1406): `mrbTensorRelSet`, `mrbTensorRelSubgroup`, `MRBTensor`,
    `MRBTensor.zeta`, `MRBTensor.tmul`, `MRBTensor.isMRBBilinear_zeta`, `MRBTensor.lift`,
    `MRBTensor.isMRBTensorProduct_mrbTensor`, `mrbTensorEquivOperatorTensor`,
    `mrbTensorOperatorRingRightAddEquiv`.
  - Proposition 4.3(a, b) (lines 1408–1449): `MRBTensor.map`, `leftTensorMRBFunctor`,
    `instAdditive_leftTensorMRBFunctor`, `rightTensorMRBFunctor`,
    `instAdditive_rightTensorMRBFunctor`.
  - Proposition 4.4(a, b) (`\label{I}`, lines 1451–1491): `TensorBimodLeft`, `tensorBimodLeftOp`,
    `IsMRBBimodule.isLeftMRBModule_tensorBimodLeft`, `TensorBimodRight`, `tensorBimodRightOp`,
    `IsMRBBimodule.isRightMRBModule_tensorBimodRight`, `tensorBimodRightFunctor`.
  - Theorem 4.5 & adjunction remark (lines 1493–1518): `mrbTensorHomLinearEquiv`,
    `mrbTensorHomAdjunction`.

-/

@[expose] public section

namespace Papers.arxiv_2504_16643

open CategoryTheory

/-! ### $(R, P_\Omega)$-bilinear maps and universal property of tensor products -/

section BilinearAndUniversal

section Bilinear
variable (R : Type*) [Ring R] {k Ω M N G : Type*} [CommRing k]
  [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module R N] [AddCommGroup G]
/-- A map $\varphi : M \times N \to G$ from the product of a right $\Omega$-operated $R$-module
$(M, m_{\mathrm{op}})$ and a left $\Omega$-operated $R$-module $(N, n_{\mathrm{op}})$ into an
abelian group $G$ is $(R, P_\Omega)$-bilinear if it is additive in each argument, $R$-balanced
($\varphi(m r, n) = \varphi(m, r n)$), and operator-balanced ($\varphi(m_{\mathrm{op},\omega}(m),
n) = \varphi(m, n_{\mathrm{op},\omega}(n))$). -/
def IsMRBBilinear (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) (φ : M × N → G) : Prop :=
  (∀ (m₁ m₂ : M) (n : N), φ (m₁ + m₂, n) = φ (m₁, n) + φ (m₂, n)) ∧
  (∀ (m : M) (n₁ n₂ : N), φ (m, n₁ + n₂) = φ (m, n₁) + φ (m, n₂)) ∧
  (∀ (m : M) (n : N) (r : R), φ (MulOpposite.op r • m, n) = φ (m, r • n)) ∧
  (∀ (ω : Ω) (m : M) (n : N), φ (mOp ω m, n) = φ (m, nOp ω n))
lemma isMRBBilinear_def (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) (φ : M × N → G) :
    IsMRBBilinear R mOp nOp φ =
      ((∀ (m₁ m₂ : M) (n : N), φ (m₁ + m₂, n) = φ (m₁, n) + φ (m₂, n)) ∧
      (∀ (m : M) (n₁ n₂ : N), φ (m, n₁ + n₂) = φ (m, n₁) + φ (m, n₂)) ∧
      (∀ (m : M) (n : N) (r : R), φ (MulOpposite.op r • m, n) = φ (m, r • n)) ∧
      (∀ (ω : Ω) (m : M) (n : N), φ (mOp ω m, n) = φ (m, nOp ω n))) := rfl
@[simp, grind =] lemma isMRBBilinear_iff (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N)
    (φ : M × N → G) : IsMRBBilinear R mOp nOp φ ↔
      (∀ (m₁ m₂ : M) (n : N), φ (m₁ + m₂, n) = φ (m₁, n) + φ (m₂, n)) ∧
      (∀ (m : M) (n₁ n₂ : N), φ (m, n₁ + n₂) = φ (m, n₁) + φ (m, n₂)) ∧
      (∀ (m : M) (n : N) (r : R), φ (MulOpposite.op r • m, n) = φ (m, r • n)) ∧
      (∀ (ω : Ω) (m : M) (n : N), φ (mOp ω m, n) = φ (m, nOp ω n)) := Iff.rfl
end Bilinear

namespace IsMRBBilinear
variable {R k Ω M N G H : Type*} [Ring R] [CommRing k]
  [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module k N] [Module R N]
  [AddCommGroup G] [AddCommGroup H] {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N} {φ : M × N → G}
lemma map_add_left (hφ : IsMRBBilinear R mOp nOp φ) (m₁ m₂ : M) (n : N) :
    φ (m₁ + m₂, n) = φ (m₁, n) + φ (m₂, n) := hφ.1 m₁ m₂ n
lemma map_add_right (hφ : IsMRBBilinear R mOp nOp φ) (m : M) (n₁ n₂ : N) :
    φ (m, n₁ + n₂) = φ (m, n₁) + φ (m, n₂) := hφ.2.1 m n₁ n₂
lemma map_smul (hφ : IsMRBBilinear R mOp nOp φ) (m : M) (n : N) (r : R) :
    φ (MulOpposite.op r • m, n) = φ (m, r • n) := hφ.2.2.1 m n r
lemma map_op (hφ : IsMRBBilinear R mOp nOp φ) (ω : Ω) (m : M) (n : N) :
    φ (mOp ω m, n) = φ (m, nOp ω n) := hφ.2.2.2 ω m n
lemma map_zero_left (hφ : IsMRBBilinear R mOp nOp φ) (n : N) : φ (0, n) = 0 := by
  simpa using (hφ.map_add_left 0 0 n).symm
lemma map_zero_right (hφ : IsMRBBilinear R mOp nOp φ) (m : M) : φ (m, 0) = 0 := by
  simpa using (hφ.map_add_right m 0 0).symm
lemma map_neg_left (hφ : IsMRBBilinear R mOp nOp φ) (m : M) (n : N) : φ (-m, n) = -φ (m, n) :=
  eq_neg_of_add_eq_zero_left (by rw [← hφ.map_add_left, neg_add_cancel, hφ.map_zero_left])
lemma map_neg_right (hφ : IsMRBBilinear R mOp nOp φ) (m : M) (n : N) : φ (m, -n) = -φ (m, n) :=
  eq_neg_of_add_eq_zero_left (by rw [← hφ.map_add_right, neg_add_cancel, hφ.map_zero_right])
lemma map_sub_left (hφ : IsMRBBilinear R mOp nOp φ) (m₁ m₂ : M) (n : N) :
    φ (m₁ - m₂, n) = φ (m₁, n) - φ (m₂, n) := by
  rw [sub_eq_add_neg, hφ.map_add_left, hφ.map_neg_left, sub_eq_add_neg]
lemma map_sub_right (hφ : IsMRBBilinear R mOp nOp φ) (m : M) (n₁ n₂ : N) :
    φ (m, n₁ - n₂) = φ (m, n₁) - φ (m, n₂) := by
  rw [sub_eq_add_neg, hφ.map_add_right, hφ.map_neg_right, sub_eq_add_neg]
/-- Additive homomorphism $M \to+ G$ obtained by fixing the right argument $n \in N$. -/
def toLeftAddMonoidHom (hφ : IsMRBBilinear R mOp nOp φ) (n : N) : M →+ G :=
  { toFun := fun m ↦ φ (m, n), map_zero' := by exact hφ.map_zero_left n,
    map_add' := fun m₁ m₂ ↦ by exact hφ.map_add_left m₁ m₂ n }
/-- Additive homomorphism $N \to+ G$ obtained by fixing the left argument $m \in M$. -/
def toRightAddMonoidHom (hφ : IsMRBBilinear R mOp nOp φ) (m : M) : N →+ G :=
  { toFun := fun n ↦ φ (m, n), map_zero' := by exact hφ.map_zero_right m,
    map_add' := fun n₁ n₂ ↦ by exact hφ.map_add_right m n₁ n₂ }
lemma map_nsmul_left (hφ : IsMRBBilinear R mOp nOp φ) (c : ℕ) (m : M) (n : N) :
    φ (c • m, n) = c • φ (m, n) := map_nsmul (hφ.toLeftAddMonoidHom n) c m
lemma map_nsmul_right (hφ : IsMRBBilinear R mOp nOp φ) (c : ℕ) (m : M) (n : N) :
    φ (m, c • n) = c • φ (m, n) := map_nsmul (hφ.toRightAddMonoidHom m) c n
lemma map_zsmul_left (hφ : IsMRBBilinear R mOp nOp φ) (z : ℤ) (m : M) (n : N) :
    φ (z • m, n) = z • φ (m, n) := map_zsmul (hφ.toLeftAddMonoidHom n) z m
lemma map_zsmul_right (hφ : IsMRBBilinear R mOp nOp φ) (z : ℤ) (m : M) (n : N) :
    φ (m, z • n) = z • φ (m, n) := map_zsmul (hφ.toRightAddMonoidHom m) z n
theorem comp (hφ : IsMRBBilinear R mOp nOp φ) (ψ : G →+ H) : IsMRBBilinear R mOp nOp (ψ ∘ φ) :=
  ⟨fun m₁ m₂ n ↦ by simp only [Function.comp_apply, hφ.map_add_left, map_add],
   fun m n₁ n₂ ↦ by simp only [Function.comp_apply, hφ.map_add_right, map_add],
   fun m n r ↦ by simp only [Function.comp_apply, hφ.map_smul],
   fun ω m n ↦ by simp only [Function.comp_apply, hφ.map_op]⟩
end IsMRBBilinear
/-- Universal property characterizing a tensor product $(T, \zeta)$ of a right $(R, P_\Omega)$-
module $(M, m_{\mathrm{op}})$ and a left $(R, P_\Omega)$-module $(N, n_{\mathrm{op}})$ with
respect to target abelian groups in universe `w`. -/
def IsMRBTensorProduct.{w} (R : Type*) [Ring R] {k Ω M N : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module k N] [Module R N]
    (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) (T : Type*) [AddCommGroup T] (ζ : M × N → T) :
    Prop :=
  IsMRBBilinear R mOp nOp ζ ∧
    ∀ {G : Type w} [AddCommGroup G] (φ : M × N → G),
      IsMRBBilinear R mOp nOp φ → ∃! ψ : T →+ G, ⇑ψ ∘ ζ = φ
lemma isMRBTensorProduct_def.{w} (R : Type*) [Ring R] {k Ω M N : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module k N] [Module R N]
    (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) (T : Type*) [AddCommGroup T] (ζ : M × N → T) :
    IsMRBTensorProduct.{w} R mOp nOp T ζ =
      (IsMRBBilinear R mOp nOp ζ ∧
        ∀ {G : Type w} [AddCommGroup G] (φ : M × N → G),
          IsMRBBilinear R mOp nOp φ → ∃! ψ : T →+ G, ⇑ψ ∘ ζ = φ) := rfl
@[simp, grind =] lemma isMRBTensorProduct_iff.{w} (R : Type*) [Ring R] {k Ω M N : Type*}
    [CommRing k] [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M]
    [AddCommGroup N] [Module k N] [Module R N] (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N)
    (T : Type*) [AddCommGroup T] (ζ : M × N → T) : IsMRBTensorProduct.{w} R mOp nOp T ζ ↔
      IsMRBBilinear R mOp nOp ζ ∧
        ∀ {G : Type w} [AddCommGroup G] (φ : M × N → G),
          IsMRBBilinear R mOp nOp φ → ∃! ψ : T →+ G, ⇑ψ ∘ ζ = φ := Iff.rfl
/-- Any two realizations $(T_1, \zeta_1)$ and $(T_2, \zeta_2)$ satisfying `IsMRBTensorProduct.{w}`
in the same universe `w` are canonically isomorphic as additive abelian groups. -/
noncomputable def IsMRBTensorProduct.uniqueAddEquiv.{w} {R k Ω M N : Type*} [Ring R] [CommRing k]
    [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module k N] [Module R N]
    {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N}
    {T₁ T₂ : Type w} [AddCommGroup T₁] [AddCommGroup T₂] {ζ₁ : M × N → T₁} {ζ₂ : M × N → T₂}
    (h₁ : IsMRBTensorProduct.{w} R mOp nOp T₁ ζ₁) (h₂ : IsMRBTensorProduct.{w} R mOp nOp T₂ ζ₂) :
    T₁ ≃+ T₂ where
  toFun := (h₁.2 ζ₂ h₂.1).choose
  invFun := (h₂.2 ζ₁ h₁.1).choose
  left_inv x := by
    have hcomp : (h₂.2 ζ₁ h₁.1).choose.comp (h₁.2 ζ₂ h₂.1).choose = AddMonoidHom.id T₁ := by
      apply (h₁.2 ζ₁ h₁.1).unique
      · change (⇑(h₂.2 ζ₁ h₁.1).choose ∘ ⇑(h₁.2 ζ₂ h₂.1).choose) ∘ ζ₁ = ζ₁
        rw [Function.comp_assoc, (h₁.2 ζ₂ h₂.1).choose_spec.1, (h₂.2 ζ₁ h₁.1).choose_spec.1]
      · rfl
    exact DFunLike.congr_fun hcomp x
  right_inv y := by
    have hcomp : (h₁.2 ζ₂ h₂.1).choose.comp (h₂.2 ζ₁ h₁.1).choose = AddMonoidHom.id T₂ := by
      apply (h₂.2 ζ₂ h₂.1).unique
      · change (⇑(h₁.2 ζ₂ h₂.1).choose ∘ ⇑(h₂.2 ζ₁ h₁.1).choose) ∘ ζ₂ = ζ₂
        rw [Function.comp_assoc, (h₂.2 ζ₁ h₁.1).choose_spec.1, (h₁.2 ζ₂ h₂.1).choose_spec.1]
      · rfl
    exact DFunLike.congr_fun hcomp y
  map_add' := by exact map_add (h₁.2 ζ₂ h₂.1).choose
theorem IsMRBTensorProduct.uniqueAddEquiv_zeta.{w} {R k Ω M N : Type*} [Ring R] [CommRing k]
    [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module k N] [Module R N]
    {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N}
    {T₁ T₂ : Type w} [AddCommGroup T₁] [AddCommGroup T₂] {ζ₁ : M × N → T₁} {ζ₂ : M × N → T₂}
    (h₁ : IsMRBTensorProduct.{w} R mOp nOp T₁ ζ₁) (h₂ : IsMRBTensorProduct.{w} R mOp nOp T₂ ζ₂)
    (p : M × N) : h₁.uniqueAddEquiv h₂ (ζ₁ p) = ζ₂ p := congr_fun (h₁.2 ζ₂ h₂.1).choose_spec.1 p
end BilinearAndUniversal

/-! ### Quotient group construction $G / I$ (`MRBTensor`) and operator-ring bridge -/

section MRBTensorConstruction

section QuotientDefs
variable (R : Type*) [Ring R] {k Ω M N : Type*} [CommRing k]
  [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module k N] [Module R N]
  (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N)
/-- Generating set in `FreeAbelianGroup (M × N)` for the relation subgroup $I$ defining $M
\otimes_{(R, P_\Omega)} N$. -/
def mrbTensorRelSet : Set (FreeAbelianGroup (M × N)) :=
  {x | ∃ (m₁ m₂ : M) (n : N),
      x = FreeAbelianGroup.of (m₁ + m₂, n) - FreeAbelianGroup.of (m₁, n) -
        FreeAbelianGroup.of (m₂, n)} ∪
  {x | ∃ (m : M) (n₁ n₂ : N),
      x = FreeAbelianGroup.of (m, n₁ + n₂) - FreeAbelianGroup.of (m, n₁) -
        FreeAbelianGroup.of (m, n₂)} ∪
  {x | ∃ (m : M) (n : N) (r : R),
      x = FreeAbelianGroup.of (MulOpposite.op r • m, n) - FreeAbelianGroup.of (m, r • n)} ∪
  {x | ∃ (ω : Ω) (m : M) (n : N),
      x = FreeAbelianGroup.of (mOp ω m, n) - FreeAbelianGroup.of (m, nOp ω n)}
/-- Relation subgroup $I \le \mathrm{FreeAbelianGroup}(M \times N)$ generated by `mrbTensorRelSet
R mOp nOp`. -/
def mrbTensorRelSubgroup : AddSubgroup (FreeAbelianGroup (M × N)) :=
  AddSubgroup.closure (mrbTensorRelSet R mOp nOp)
/-- The multiple Rota–Baxter tensor product $M \otimes_{(R, P_\Omega)} N$, constructed as the
quotient abelian group $\mathrm{FreeAbelianGroup}(M \times N) / I$. -/
def MRBTensor : Type _ := FreeAbelianGroup (M × N) ⧸ mrbTensorRelSubgroup R mOp nOp
end QuotientDefs

namespace MRBTensor

section Basic
variable (R : Type*) [Ring R] {k Ω M N : Type*} [CommRing k]
  [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module k N] [Module R N]
  (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N)
instance instAddCommGroup : AddCommGroup (MRBTensor R mOp nOp) :=
  inferInstanceAs (AddCommGroup (FreeAbelianGroup (M × N) ⧸ mrbTensorRelSubgroup R mOp nOp))
instance instInhabited : Inhabited (MRBTensor R mOp nOp) := ⟨0⟩
/-- Canonical quotient homomorphism $\mathrm{FreeAbelianGroup}(M \times N) \to+ M \otimes_{(R,
P_\Omega)} N$. -/
def mkHom : FreeAbelianGroup (M × N) →+ MRBTensor R mOp nOp :=
  QuotientAddGroup.mk' (mrbTensorRelSubgroup R mOp nOp)
/-- Canonical $(R, P_\Omega)$-bilinear map $\zeta : M \times N \to M \otimes_{(R, P_\Omega)} N$.
-/
def zeta (p : M × N) : MRBTensor R mOp nOp := mkHom R mOp nOp (FreeAbelianGroup.of p)
/-- Pure tensor $m \otimes_{(R, P_\Omega)} n := \zeta(m, n)$ in `MRBTensor R mOp nOp`. -/
def tmul (m : M) (n : N) : MRBTensor R mOp nOp := zeta R mOp nOp (m, n)
lemma tmul_def (m : M) (n : N) : tmul R mOp nOp m n = zeta R mOp nOp (m, n) := rfl
/-- The canonical map `MRBTensor.zeta R mOp nOp` is $(R, P_\Omega)$-bilinear. -/
theorem isMRBBilinear_zeta : IsMRBBilinear R mOp nOp (zeta R mOp nOp) := by
  have hrel : ∀ {x : FreeAbelianGroup (M × N)},
      x ∈ mrbTensorRelSet R mOp nOp → mkHom R mOp nOp x = 0 :=
    fun hx ↦ (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure hx)
  refine ⟨fun m₁ m₂ n ↦ sub_eq_zero.mp ?_, fun m n₁ n₂ ↦ sub_eq_zero.mp ?_,
    fun m n r ↦ sub_eq_zero.mp ?_, fun ω m n ↦ sub_eq_zero.mp ?_⟩
  · change mkHom R mOp nOp _ - (mkHom R mOp nOp _ + mkHom R mOp nOp _) = 0
    rw [← sub_sub, ← map_sub, ← map_sub]; exact hrel (Or.inl (Or.inl (Or.inl ⟨m₁, m₂, n, rfl⟩)))
  · change mkHom R mOp nOp _ - (mkHom R mOp nOp _ + mkHom R mOp nOp _) = 0
    rw [← sub_sub, ← map_sub, ← map_sub]; exact hrel (Or.inl (Or.inl (Or.inr ⟨m, n₁, n₂, rfl⟩)))
  · change mkHom R mOp nOp _ - mkHom R mOp nOp _ = 0
    rw [← map_sub]; exact hrel (Or.inl (Or.inr ⟨m, n, r, rfl⟩))
  · change mkHom R mOp nOp _ - mkHom R mOp nOp _ = 0
    rw [← map_sub]; exact hrel (Or.inr ⟨ω, m, n, rfl⟩)
variable {R mOp nOp}
@[simp, grind =] theorem add_tmul (m₁ m₂ : M) (n : N) :
    tmul R mOp nOp (m₁ + m₂) n = tmul R mOp nOp m₁ n + tmul R mOp nOp m₂ n :=
  (isMRBBilinear_zeta R mOp nOp).map_add_left m₁ m₂ n
@[simp, grind =] theorem tmul_add (m : M) (n₁ n₂ : N) :
    tmul R mOp nOp m (n₁ + n₂) = tmul R mOp nOp m n₁ + tmul R mOp nOp m n₂ :=
  (isMRBBilinear_zeta R mOp nOp).map_add_right m n₁ n₂
@[simp, grind =] theorem zero_tmul (n : N) : tmul R mOp nOp 0 n = 0 :=
  (isMRBBilinear_zeta R mOp nOp).map_zero_left n
@[simp, grind =] theorem tmul_zero (m : M) : tmul R mOp nOp m 0 = 0 :=
  (isMRBBilinear_zeta R mOp nOp).map_zero_right m
@[simp, grind =] theorem neg_tmul (m : M) (n : N) :
    tmul R mOp nOp (-m) n = -tmul R mOp nOp m n := (isMRBBilinear_zeta R mOp nOp).map_neg_left m n
@[simp, grind =] theorem tmul_neg (m : M) (n : N) :
    tmul R mOp nOp m (-n) = -tmul R mOp nOp m n := (isMRBBilinear_zeta R mOp nOp).map_neg_right m n
@[simp, grind =] theorem sub_tmul (m₁ m₂ : M) (n : N) :
    tmul R mOp nOp (m₁ - m₂) n = tmul R mOp nOp m₁ n - tmul R mOp nOp m₂ n :=
  (isMRBBilinear_zeta R mOp nOp).map_sub_left m₁ m₂ n
@[simp, grind =] theorem tmul_sub (m : M) (n₁ n₂ : N) :
    tmul R mOp nOp m (n₁ - n₂) = tmul R mOp nOp m n₁ - tmul R mOp nOp m n₂ :=
  (isMRBBilinear_zeta R mOp nOp).map_sub_right m n₁ n₂
@[simp, grind =] theorem nsmul_tmul (c : ℕ) (m : M) (n : N) :
    tmul R mOp nOp (c • m) n = c • tmul R mOp nOp m n :=
  (isMRBBilinear_zeta R mOp nOp).map_nsmul_left c m n
@[simp, grind =] theorem tmul_nsmul (c : ℕ) (m : M) (n : N) :
    tmul R mOp nOp m (c • n) = c • tmul R mOp nOp m n :=
  (isMRBBilinear_zeta R mOp nOp).map_nsmul_right c m n
@[simp, grind =] theorem zsmul_tmul (z : ℤ) (m : M) (n : N) :
    tmul R mOp nOp (z • m) n = z • tmul R mOp nOp m n :=
  (isMRBBilinear_zeta R mOp nOp).map_zsmul_left z m n
@[simp, grind =] theorem tmul_zsmul (z : ℤ) (m : M) (n : N) :
    tmul R mOp nOp m (z • n) = z • tmul R mOp nOp m n :=
  (isMRBBilinear_zeta R mOp nOp).map_zsmul_right z m n
theorem smul_tmul (r : R) (m : M) (n : N) :
    tmul R mOp nOp (MulOpposite.op r • m) n = tmul R mOp nOp m (r • n) :=
  (isMRBBilinear_zeta R mOp nOp).map_smul m n r
theorem op_tmul (ω : Ω) (m : M) (n : N) : tmul R mOp nOp (mOp ω m) n = tmul R mOp nOp m (nOp ω n) :=
  (isMRBBilinear_zeta R mOp nOp).map_op ω m n
theorem smul_tmul_of_tower [Algebra k R] [IsScalarTower k Rᵐᵒᵖ M] [IsScalarTower k R N]
    (c : k) (m : M) (n : N) : tmul R mOp nOp (c • m) n = tmul R mOp nOp m (c • n) := by
  have hc : algebraMap k Rᵐᵒᵖ c = MulOpposite.op (algebraMap k R c) := rfl
  rw [← IsScalarTower.algebraMap_smul Rᵐᵒᵖ c m, hc, smul_tmul, IsScalarTower.algebraMap_smul]
/-- Structural induction principle for `MRBTensor R mOp nOp` via zero, pure tensors, and sums. -/
theorem induction_on {motive : MRBTensor R mOp nOp → Prop} (x : MRBTensor R mOp nOp)
    (zero : motive 0) (tmul : ∀ (m : M) (n : N), motive (tmul R mOp nOp m n))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective (mrbTensorRelSubgroup R mOp nOp) x
  change motive (mkHom R mOp nOp z)
  induction z using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero]; exact zero
  | of p => exact tmul p.1 p.2
  | neg p _ => rw [map_neg]; exact neg_tmul (R := R) (mOp := mOp) (nOp := nOp) p.1 p.2 ▸ tmul _ _
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
@[ext] theorem hom_ext {G : Type*} [AddCommGroup G] {ψ₁ ψ₂ : MRBTensor R mOp nOp →+ G}
    (h : ∀ (m : M) (n : N), ψ₁ (tmul R mOp nOp m n) = ψ₂ (tmul R mOp nOp m n)) : ψ₁ = ψ₂ :=
  AddMonoidHom.ext fun x ↦ induction_on (motive := fun x ↦ ψ₁ x = ψ₂ x) x
    (by rw [map_zero, map_zero]) h (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
/-- Construct a ring map into `AddMonoid.End (MRBTensor R mOp nOp)` from pure-tensor laws. -/
def mkEndRingHom {A : Type*} [Semiring A] (f : A → MRBTensor R mOp nOp →+ MRBTensor R mOp nOp)
    (h1 : ∀ m n, f 1 (tmul R mOp nOp m n) = tmul R mOp nOp m n)
    (hm : ∀ a b m n, f (a * b) (tmul R mOp nOp m n) = f a (f b (tmul R mOp nOp m n)))
    (h0 : ∀ m n, f 0 (tmul R mOp nOp m n) = 0) (ha : ∀ a b m n, f (a + b) (tmul R mOp nOp m n) =
      f a (tmul R mOp nOp m n) + f b (tmul R mOp nOp m n)) :
    A →+* AddMonoid.End (MRBTensor R mOp nOp) :=
  { toFun := f, map_one' := by exact hom_ext h1, map_mul' := fun a b ↦ by exact hom_ext (hm a b),
    map_zero' := by exact hom_ext h0, map_add' := fun a b ↦ by exact hom_ext (ha a b) }
/-- Universal lift of an $(R, P_\Omega)$-bilinear map $\varphi : M \times N \to G$ to an additive
group homomorphism $M \otimes_{(R, P_\Omega)} N \to+ G$. -/
def lift {G : Type*} [AddCommGroup G] (φ : M × N → G)
    (hφ : IsMRBBilinear R mOp nOp φ) : MRBTensor R mOp nOp →+ G :=
  QuotientAddGroup.lift (mrbTensorRelSubgroup R mOp nOp) (FreeAbelianGroup.lift φ) (by
    rw [mrbTensorRelSubgroup, AddSubgroup.closure_le]
    rintro x (((⟨m₁, m₂, n, rfl⟩ | ⟨m, n₁, n₂, rfl⟩) | ⟨m, n, r, rfl⟩) | ⟨ω, m, n, rfl⟩)
    · simp [AddMonoidHom.mem_ker, hφ.map_add_left]
    · simp [AddMonoidHom.mem_ker, hφ.map_add_right]
    · simp [AddMonoidHom.mem_ker, hφ.map_smul]
    · simp [AddMonoidHom.mem_ker, hφ.map_op])
@[simp, grind =] theorem lift_tmul {G : Type*} [AddCommGroup G] (φ : M × N → G)
    (hφ : IsMRBBilinear R mOp nOp φ) (m : M) (n : N) :
    lift φ hφ (tmul R mOp nOp m n) = φ (m, n) := FreeAbelianGroup.lift_apply_of φ (m, n)
@[simp, grind =] theorem lift_zeta {G : Type*} [AddCommGroup G] (φ : M × N → G)
    (hφ : IsMRBBilinear R mOp nOp φ) (p : M × N) :
    lift φ hφ (zeta R mOp nOp p) = φ p := FreeAbelianGroup.lift_apply_of φ p
@[simp, grind =] theorem lift_comp_zeta {G : Type*} [AddCommGroup G] (φ : M × N → G)
    (hφ : IsMRBBilinear R mOp nOp φ) : ⇑(lift φ hφ) ∘ zeta R mOp nOp = φ := funext (lift_zeta φ hφ)
section LiftEquiv
variable (R mOp nOp)
/-- Equivalence identifying $(R, P_\Omega)$-bilinear maps $M \times N \to G$ with additive group
homomorphisms $M \otimes_{(R, P_\Omega)} N \to+ G$. -/
def liftEquiv {G : Type*} [AddCommGroup G] :
    {φ : M × N → G // IsMRBBilinear R mOp nOp φ} ≃ (MRBTensor R mOp nOp →+ G) where
  toFun φ := lift φ.1 φ.2
  invFun ψ := ⟨⇑ψ ∘ zeta R mOp nOp, (isMRBBilinear_zeta R mOp nOp).comp ψ⟩
  left_inv φ := Subtype.ext (lift_comp_zeta φ.1 φ.2)
  right_inv ψ := hom_ext fun m n ↦ lift_tmul (⇑ψ ∘ zeta R mOp nOp) _ m n
end LiftEquiv
@[simp, grind =] lemma liftEquiv_apply {G : Type*} [AddCommGroup G]
    (φ : {φ : M × N → G // IsMRBBilinear R mOp nOp φ}) : liftEquiv R mOp nOp φ = lift φ.1 φ.2 := rfl
@[simp, grind =] lemma liftEquiv_symm_apply {G : Type*} [AddCommGroup G]
    (ψ : MRBTensor R mOp nOp →+ G) (p : M × N) :
    ((liftEquiv R mOp nOp).symm ψ).1 p = ψ (zeta R mOp nOp p) := rfl
end Basic
/-- The quotient group `MRBTensor R mOp nOp` equipped with `MRBTensor.zeta R mOp nOp` satisfies
the universal property `IsMRBTensorProduct.{w}` in every target universe `w`. -/
theorem isMRBTensorProduct_mrbTensor.{w} (R : Type*) [Ring R] {k Ω M N : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module k N] [Module R N]
    (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) :
    IsMRBTensorProduct.{w} R mOp nOp (MRBTensor R mOp nOp) (zeta R mOp nOp) :=
  ⟨isMRBBilinear_zeta R mOp nOp, fun φ hφ ↦
    ⟨lift φ hφ, lift_comp_zeta φ hφ, fun ψ hψ ↦
      hom_ext fun m n ↦ by rw [lift_tmul, ← hψ, Function.comp_apply, tmul_def]⟩⟩

section BaseModuleAndOperatorBridge
variable {k Ω M N : Type*} (R : Type*) [CommRing k] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [IsScalarTower k Rᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module R N]
/-- Endomorphism of `MRBTensor R mOp nOp` multiplying pure tensors by $c \in k$ on the left. -/
def baseSMulEnd (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) (c : k) :
    MRBTensor R mOp nOp →+ MRBTensor R mOp nOp :=
  lift (fun p ↦ tmul R mOp nOp (c • p.1) p.2)
    ⟨fun m₁ m₂ n ↦ by dsimp only; rw [smul_add, add_tmul],
     fun m n₁ n₂ ↦ by dsimp only; rw [tmul_add],
     fun m n r ↦ by
       dsimp only
       have hcomm : c • (MulOpposite.op r • m) = MulOpposite.op r • (c • m) := by
         rw [← IsScalarTower.algebraMap_smul Rᵐᵒᵖ c, ← mul_smul, Algebra.commutes, mul_smul,
           IsScalarTower.algebraMap_smul]
       rw [hcomm, smul_tmul],
     fun ω m n ↦ by dsimp only; rw [← map_smul (mOp ω), op_tmul]⟩
@[simp, grind =] lemma baseSMulEnd_tmul (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N)
    (c : k) (m : M) (n : N) :
    baseSMulEnd R mOp nOp c (tmul R mOp nOp m n) = tmul R mOp nOp (c • m) n := lift_tmul _ _ m n
/-- Ring homomorphism $k \to \mathrm{End}_{\mathbb{Z}}(M \otimes_{(R, P_\Omega)} N)$. -/
def baseSMulRingHom (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) :
    k →+* AddMonoid.End (MRBTensor R mOp nOp) :=
  mkEndRingHom (baseSMulEnd R mOp nOp) (fun _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp [mul_smul]) (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp [add_smul])
/-- Explicit $k$-module structure on `MRBTensor R mOp nOp` induced by a scalar tower over $k$. -/
@[instance_reducible]
def moduleK (mOp : Ω → M →ₗ[k] M) (nOp : Ω → N →ₗ[k] N) : Module k (MRBTensor R mOp nOp) :=
  Module.compHom (MRBTensor R mOp nOp) (baseSMulRingHom R mOp nOp)
variable {R}
/-- In `MRBTensor R mOp (MRBOperatorRing.barOp wt P)`, right action of any operator-ring element
$a \in R_{\mathrm{MRB}}\langle Q_\Omega\rangle$ on $M$ balances across pure tensors to left
multiplication by $a$. -/
theorem op_smul_tmul_barOp {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hM : IsRightMRBModule wt P mOp) (a x : MRBOperatorRing wt P) (m : M) :
    tmul R mOp (MRBOperatorRing.barOp wt P)
        (@SMul.smul _ _ hM.toOperatorRingOpModule.toSMul (MulOpposite.op a) m) x =
      tmul R mOp (MRBOperatorRing.barOp wt P) m (a * x) := by
  let _ : Module (MRBOperatorRing wt P)ᵐᵒᵖ M := hM.toOperatorRingOpModule
  change tmul R mOp (MRBOperatorRing.barOp wt P) (MulOpposite.op a • m) x =
    tmul R mOp (MRBOperatorRing.barOp wt P) m (a * x)
  induction a using MRBOperatorRing.induction_on generalizing m x with
  | ofRing r =>
    rw [IsRightMRBModule.toOperatorRingOpModule_ofRing_smul hM, smul_tmul,
      MRBOperatorRing.ring_smul_def]
  | qVar ω =>
    rw [IsRightMRBModule.toOperatorRingOpModule_qVar_smul hM, op_tmul, MRBOperatorRing.barOp_apply]
  | add a₁ a₂ ha₁ ha₂ =>
    rw [MulOpposite.op_add, add_smul, add_tmul, ha₁, ha₂, ← tmul_add, add_mul]
  | mul a₁ a₂ ha₁ ha₂ => rw [MulOpposite.op_mul, mul_smul, ha₂, ha₁, mul_assoc]
theorem op_smul_tmul_barOp_one {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M}
    (hM : IsRightMRBModule wt P mOp) (a : MRBOperatorRing wt P) (m : M) :
    tmul R mOp (MRBOperatorRing.barOp wt P)
        (@SMul.smul _ _ hM.toOperatorRingOpModule.toSMul (MulOpposite.op a) m) 1 =
      tmul R mOp (MRBOperatorRing.barOp wt P) m a := by
  rw [op_smul_tmul_barOp hM a 1 m, mul_one]
/-- In `MRBTensor R mOp nOp`, the induced right and left actions of any $a \in
R_{\mathrm{MRB}}\langle Q_\Omega\rangle$ balance across pure tensors. -/
theorem operatorRing_smul_tmul [IsScalarTower k R N] {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N}
    (hM : IsRightMRBModule wt P mOp) (hN : IsLeftMRBModule wt P nOp)
    (a : MRBOperatorRing wt P) (m : M) (n : N) :
    tmul R mOp nOp (@SMul.smul _ _ hM.toOperatorRingOpModule.toSMul (MulOpposite.op a) m) n =
      tmul R mOp nOp m (@SMul.smul _ _ hN.toOperatorRingModule.toSMul a n) := by
  let _ : Module (MRBOperatorRing wt P)ᵐᵒᵖ M := hM.toOperatorRingOpModule
  let _ : Module (MRBOperatorRing wt P) N := hN.toOperatorRingModule
  change tmul R mOp nOp (MulOpposite.op a • m) n = tmul R mOp nOp m (a • n)
  induction a using MRBOperatorRing.induction_on generalizing m n with
  | ofRing r =>
    rw [IsRightMRBModule.toOperatorRingOpModule_ofRing_smul hM,
      IsLeftMRBModule.toOperatorRingModule_ofRing_smul hN, smul_tmul]
  | qVar ω =>
    rw [IsRightMRBModule.toOperatorRingOpModule_qVar_smul hM,
      IsLeftMRBModule.toOperatorRingModule_qVar_smul hN, op_tmul]
  | add a₁ a₂ ha₁ ha₂ =>
    rw [MulOpposite.op_add, add_smul, add_tmul, ha₁, ha₂, ← tmul_add, add_smul]
  | mul a₁ a₂ ha₁ ha₂ => rw [MulOpposite.op_mul, mul_smul, ha₂, ha₁, mul_smul]
end BaseModuleAndOperatorBridge
end MRBTensor

section OperatorTensorBridge
variable {k Ω R M N : Type*} [CommRing k] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [IsScalarTower k Rᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
  {wt : Ω → k} {P : Ω → R →ₗ[k] R} {mOp : Ω → M →ₗ[k] M} {nOp : Ω → N →ₗ[k] N}
/-- Forward additive map from `MRBTensor` to the operator-ring balanced tensor product. -/
def mrbTensorToOperatorTensor (hM : IsRightMRBModule wt P mOp) (hN : IsLeftMRBModule wt P nOp) :
    MRBTensor R mOp nOp →+
      @TauCeti.BalancedTensorProduct k (MRBOperatorRing wt P) M N _ _ _ _
        hM.toOperatorRingOpModule _ _ hN.toOperatorRingModule :=
  MRBTensor.lift
    (fun p ↦ @TauCeti.BalancedTensorProduct.tmul k (MRBOperatorRing wt P) M N _ _ _ _
      hM.toOperatorRingOpModule _ _ hN.toOperatorRingModule p.1 p.2)
    (by
      let _ : Module (MRBOperatorRing wt P)ᵐᵒᵖ M := hM.toOperatorRingOpModule
      let _ : Module (MRBOperatorRing wt P) N := hN.toOperatorRingModule
      refine ⟨fun m₁ m₂ n ↦ TauCeti.BalancedTensorProduct.add_tmul k (MRBOperatorRing wt P) m₁ m₂ n,
        fun m n₁ n₂ ↦ TauCeti.BalancedTensorProduct.tmul_add k (MRBOperatorRing wt P) m n₁ n₂,
        fun m n r ↦ ?_, fun ω m n ↦ ?_⟩
      · dsimp only
        rw [← IsRightMRBModule.toOperatorRingOpModule_ofRing_smul hM r m,
          ← IsLeftMRBModule.toOperatorRingModule_ofRing_smul hN r n]
        exact TauCeti.BalancedTensorProduct.balance k (MRBOperatorRing wt P)
          (MRBOperatorRing.ofRing r) m n
      · dsimp only
        rw [← IsRightMRBModule.toOperatorRingOpModule_qVar_smul hM ω m,
          ← IsLeftMRBModule.toOperatorRingModule_qVar_smul hN ω n]
        exact TauCeti.BalancedTensorProduct.balance k (MRBOperatorRing wt P)
          (MRBOperatorRing.qVar ω) m n)
@[simp] lemma mrbTensorToOperatorTensor_tmul (hM : IsRightMRBModule wt P mOp)
    (hN : IsLeftMRBModule wt P nOp) (m : M) (n : N) :
    mrbTensorToOperatorTensor hM hN (MRBTensor.tmul R mOp nOp m n) =
      @TauCeti.BalancedTensorProduct.tmul k (MRBOperatorRing wt P) M N _ _ _ _
        hM.toOperatorRingOpModule _ _ hN.toOperatorRingModule m n := MRBTensor.lift_tmul _ _ m n
/-- Backward additive map from the operator-ring balanced tensor product to `MRBTensor`. -/
def operatorTensorToMRBTensor (hM : IsRightMRBModule wt P mOp) (hN : IsLeftMRBModule wt P nOp) :
    @TauCeti.BalancedTensorProduct k (MRBOperatorRing wt P) M N _ _ _ _
        hM.toOperatorRingOpModule _ _ hN.toOperatorRingModule →+ MRBTensor R mOp nOp :=
  let _ : Module (MRBOperatorRing wt P)ᵐᵒᵖ M := hM.toOperatorRingOpModule
  let _ : Module (MRBOperatorRing wt P) N := hN.toOperatorRingModule
  let _ : Module k (MRBTensor R mOp nOp) := MRBTensor.moduleK R mOp nOp
  let bwdBilin : M →ₗ[k] N →ₗ[k] MRBTensor R mOp nOp :=
    { toFun := fun m ↦
        { toFun := fun n ↦ MRBTensor.tmul R mOp nOp m n
          map_add' := fun n₁ n₂ ↦ by exact MRBTensor.tmul_add m n₁ n₂
          map_smul' := fun c n ↦ by
            simp only [RingHom.id_apply, ← MRBTensor.smul_tmul_of_tower (R := R) c m n]
            exact (MRBTensor.baseSMulEnd_tmul R mOp nOp c m n).symm }
      map_add' := fun m₁ m₂ ↦ by exact LinearMap.ext fun n ↦ MRBTensor.add_tmul m₁ m₂ n
      map_smul' := fun c m ↦ by
        exact LinearMap.ext fun n ↦ (MRBTensor.baseSMulEnd_tmul R mOp nOp c m n).symm }
  (TauCeti.BalancedTensorProduct.lift bwdBilin
    (fun a m n ↦ by exact MRBTensor.operatorRing_smul_tmul hM hN a m n)).toAddMonoidHom
@[simp] lemma operatorTensorToMRBTensor_tmul (hM : IsRightMRBModule wt P mOp)
    (hN : IsLeftMRBModule wt P nOp) (m : M) (n : N) : operatorTensorToMRBTensor hM hN
        (@TauCeti.BalancedTensorProduct.tmul k (MRBOperatorRing wt P) M N _ _ _ _
          hM.toOperatorRingOpModule _ _ hN.toOperatorRingModule m n) =
      MRBTensor.tmul R mOp nOp m n := by
  let _ : Module (MRBOperatorRing wt P)ᵐᵒᵖ M := hM.toOperatorRingOpModule
  let _ : Module (MRBOperatorRing wt P) N := hN.toOperatorRingModule
  let _ : Module k (MRBTensor R mOp nOp) := MRBTensor.moduleK R mOp nOp
  exact TauCeti.BalancedTensorProduct.lift_tmul _ _ m n
/-- Canonical additive isomorphism identifying the multiple Rota–Baxter tensor product $M
\otimes_{(R, P_\Omega)} N$ with the balanced tensor product $M \otimes_{R_{\mathrm{MRB}}\langle
Q_\Omega\rangle} N$ over the operator ring. -/
def mrbTensorEquivOperatorTensor (hM : IsRightMRBModule wt P mOp) (hN : IsLeftMRBModule wt P nOp) :
    MRBTensor R mOp nOp ≃+
      @TauCeti.BalancedTensorProduct k (MRBOperatorRing wt P) M N _ _ _ _
        hM.toOperatorRingOpModule _ _ hN.toOperatorRingModule where
  toFun := mrbTensorToOperatorTensor hM hN
  invFun := operatorTensorToMRBTensor hM hN
  left_inv x := by
    exact DFunLike.congr_fun
      (MRBTensor.hom_ext (ψ₁ := (operatorTensorToMRBTensor hM hN).comp
          (mrbTensorToOperatorTensor hM hN)) (ψ₂ := AddMonoidHom.id _) fun m n ↦ by simp) x
  right_inv z := by
    let _ : Module (MRBOperatorRing wt P)ᵐᵒᵖ M := hM.toOperatorRingOpModule
    let _ : Module (MRBOperatorRing wt P) N := hN.toOperatorRingModule
    induction z using TauCeti.BalancedTensorProduct.induction_on with
    | ht m n =>
      rw [operatorTensorToMRBTensor_tmul hM hN m n, mrbTensorToOperatorTensor_tmul hM hN m n]
    | ha x y hx hy => rw [map_add, map_add, hx, hy]
  map_add' := by exact map_add (mrbTensorToOperatorTensor hM hN)
@[simp, grind =] theorem mrbTensorEquivOperatorTensor_tmul
    (hM : IsRightMRBModule wt P mOp) (hN : IsLeftMRBModule wt P nOp) (m : M) (n : N) :
    mrbTensorEquivOperatorTensor hM hN (MRBTensor.tmul R mOp nOp m n) =
      @TauCeti.BalancedTensorProduct.tmul k (MRBOperatorRing wt P) M N _ _ _ _
        hM.toOperatorRingOpModule _ _ hN.toOperatorRingModule m n :=
  mrbTensorToOperatorTensor_tmul hM hN m n
@[simp, grind =] theorem mrbTensorEquivOperatorTensor_symm_tmul
    (hM : IsRightMRBModule wt P mOp) (hN : IsLeftMRBModule wt P nOp) (m : M) (n : N) :
    (mrbTensorEquivOperatorTensor hM hN).symm
        (@TauCeti.BalancedTensorProduct.tmul k (MRBOperatorRing wt P) M N _ _ _ _
          hM.toOperatorRingOpModule _ _ hN.toOperatorRingModule m n) =
      MRBTensor.tmul R mOp nOp m n := operatorTensorToMRBTensor_tmul hM hN m n
/-- Additive homomorphism $M \otimes_{(R, P_\Omega)} R_{\mathrm{MRB}}\langle Q_\Omega\rangle \to+ M$
sending $m \otimes a \mapsto m \cdot a$. -/
def mrbTensorOperatorRingRightHom (hM : IsRightMRBModule wt P mOp) :
    MRBTensor R mOp (MRBOperatorRing.barOp wt P) →+ M :=
  MRBTensor.lift
    (fun p : M × MRBOperatorRing wt P ↦
      @SMul.smul _ _ hM.toOperatorRingOpModule.toSMul (MulOpposite.op p.2) p.1)
    (by
      let _ : Module (MRBOperatorRing wt P)ᵐᵒᵖ M := hM.toOperatorRingOpModule
      refine ⟨fun m₁ m₂ a ↦ smul_add (MulOpposite.op a) m₁ m₂, fun m a₁ a₂ ↦ ?_,
        fun m a r ↦ ?_, fun ω m a ↦ ?_⟩
      · change MulOpposite.op (a₁ + a₂) • m = MulOpposite.op a₁ • m + MulOpposite.op a₂ • m
        rw [MulOpposite.op_add, add_smul]
      · change MulOpposite.op a • (MulOpposite.op r • m) = MulOpposite.op (r • a) • m
        rw [MRBOperatorRing.ring_smul_def, MulOpposite.op_mul, mul_smul,
          IsRightMRBModule.toOperatorRingOpModule_ofRing_smul hM]
      · change MulOpposite.op a • mOp ω m = MulOpposite.op (MRBOperatorRing.barOp wt P ω a) • m
        rw [MRBOperatorRing.barOp_apply, MulOpposite.op_mul, mul_smul,
          IsRightMRBModule.toOperatorRingOpModule_qVar_smul hM])
@[simp] lemma mrbTensorOperatorRingRightHom_tmul (hM : IsRightMRBModule wt P mOp)
    (m : M) (a : MRBOperatorRing wt P) :
    mrbTensorOperatorRingRightHom hM (MRBTensor.tmul R mOp (MRBOperatorRing.barOp wt P) m a) =
      @SMul.smul _ _ hM.toOperatorRingOpModule.toSMul (MulOpposite.op a) m :=
  MRBTensor.lift_tmul _ _ m a
/-- Canonical right-unit additive isomorphism $M \otimes_{(R, P_\Omega)} R_{\mathrm{MRB}}\langle
Q_\Omega\rangle \simeq+ M$ sending $m \otimes a \mapsto m \cdot a$ and $m \mapsto m \otimes 1$. -/
def mrbTensorOperatorRingRightAddEquiv (hM : IsRightMRBModule wt P mOp) :
    MRBTensor R mOp (MRBOperatorRing.barOp wt P) ≃+ M where
  toFun := mrbTensorOperatorRingRightHom hM
  invFun m := MRBTensor.tmul R mOp (MRBOperatorRing.barOp wt P) m 1
  left_inv x := by
    induction x using MRBTensor.induction_on with
    | zero => dsimp only; rw [map_zero, MRBTensor.zero_tmul]
    | tmul m a =>
      dsimp only; rw [mrbTensorOperatorRingRightHom_tmul]
      exact MRBTensor.op_smul_tmul_barOp_one hM a m
    | add x y hx hy => dsimp only at hx hy ⊢; rw [map_add, MRBTensor.add_tmul, hx, hy]
  right_inv m := by
    let _ : Module (MRBOperatorRing wt P)ᵐᵒᵖ M := hM.toOperatorRingOpModule
    dsimp only; rw [mrbTensorOperatorRingRightHom_tmul]
    change MulOpposite.op (1 : MRBOperatorRing wt P) • m = m; rw [MulOpposite.op_one, one_smul]
  map_add' := by exact map_add (mrbTensorOperatorRingRightHom hM)
@[simp, grind =] theorem mrbTensorOperatorRingRightAddEquiv_tmul (hM : IsRightMRBModule wt P mOp)
    (m : M) (a : MRBOperatorRing wt P) : mrbTensorOperatorRingRightAddEquiv hM
        (MRBTensor.tmul R mOp (MRBOperatorRing.barOp wt P) m a) =
      @SMul.smul _ _ hM.toOperatorRingOpModule.toSMul (MulOpposite.op a) m :=
  mrbTensorOperatorRingRightHom_tmul hM m a
@[simp, grind =] theorem mrbTensorOperatorRingRightAddEquiv_symm_apply
    (hM : IsRightMRBModule wt P mOp) (m : M) : (mrbTensorOperatorRingRightAddEquiv hM).symm m =
      MRBTensor.tmul R mOp (MRBOperatorRing.barOp wt P) m 1 := rfl
end OperatorTensorBridge
end MRBTensorConstruction

/-! ### Bifunctoriality `MRBTensor.map` and additive tensor functors into $\mathbf{Ab}$ -/

section TensorMapAndFunctors

namespace MRBTensor
variable {k Ω R M M' M'' N N' N'' : Type*} [CommRing k] [Ring R]
  [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [AddCommGroup M'] [Module k M'] [Module Rᵐᵒᵖ M']
  [AddCommGroup M''] [Module k M''] [Module Rᵐᵒᵖ M''] [AddCommGroup N] [Module k N] [Module R N]
  [AddCommGroup N'] [Module k N'] [Module R N'] [AddCommGroup N''] [Module k N''] [Module R N'']
  {mOp : Ω → M →ₗ[k] M} {m'Op : Ω → M' →ₗ[k] M'} {m''Op : Ω → M'' →ₗ[k] M''}
  {nOp : Ω → N →ₗ[k] N} {n'Op : Ω → N' →ₗ[k] N'} {n''Op : Ω → N'' →ₗ[k] N''}
/-- Induced additive group homomorphism $f \otimes_{(R, P_\Omega)} g : M \otimes_{(R, P_\Omega)} N
\to+ M' \otimes_{(R, P_\Omega)} N'$ of a `RightMRBHom` $f$ and a `LeftMRBHom` $g$. -/
def map (f : RightMRBHom R mOp m'Op) (g : LeftMRBHom R nOp n'Op) :
    MRBTensor R mOp nOp →+ MRBTensor R m'Op n'Op :=
  lift (fun p ↦ tmul R m'Op n'Op (f p.1) (g p.2))
    ⟨fun m₁ m₂ n ↦ by dsimp only; rw [map_add, add_tmul],
     fun m n₁ n₂ ↦ by dsimp only; rw [map_add, tmul_add],
     fun m n r ↦ by dsimp only; rw [map_smul, smul_tmul, ← map_smul],
     fun ω m n ↦ by dsimp only; rw [f.map_op, op_tmul, ← g.map_op]⟩
@[simp, grind =] theorem map_tmul (f : RightMRBHom R mOp m'Op) (g : LeftMRBHom R nOp n'Op)
    (m : M) (n : N) : map f g (tmul R mOp nOp m n) = tmul R m'Op n'Op (f m) (g n) :=
  lift_tmul _ _ m n
@[simp, grind =] theorem map_id :
    map (RightMRBHom.id R mOp) (LeftMRBHom.id R nOp) = AddMonoidHom.id (MRBTensor R mOp nOp) :=
  hom_ext fun m n ↦ map_tmul _ _ m n
@[simp, grind =] theorem map_comp (f₂ : RightMRBHom R m'Op m''Op) (f₁ : RightMRBHom R mOp m'Op)
    (g₂ : LeftMRBHom R n'Op n''Op) (g₁ : LeftMRBHom R nOp n'Op) :
    map (f₂.comp f₁) (g₂.comp g₁) = (map f₂ g₂).comp (map f₁ g₁) := hom_ext fun _ _ ↦ by simp
@[simp, grind =] theorem map_add_left (f₁ f₂ : RightMRBHom R mOp m'Op) (g : LeftMRBHom R nOp n'Op) :
    map (f₁ + f₂) g = map f₁ g + map f₂ g := hom_ext fun _ _ ↦ by simp
@[simp, grind =] theorem map_add_right (f : RightMRBHom R mOp m'Op)
    (g₁ g₂ : LeftMRBHom R nOp n'Op) : map f (g₁ + g₂) = map f g₁ + map f g₂ :=
  hom_ext fun _ _ ↦ by simp
@[simp, grind =] theorem map_zero_left (g : LeftMRBHom R nOp n'Op) :
    map (0 : RightMRBHom R mOp m'Op) g = 0 := hom_ext fun _ _ ↦ by simp
@[simp, grind =] theorem map_zero_right (f : RightMRBHom R mOp m'Op) :
    map f (0 : LeftMRBHom R nOp n'Op) = 0 := hom_ext fun _ _ ↦ by simp
/-- Additive isomorphism of tensor products induced by a `RightMRBEquiv` and a `LeftMRBEquiv`. -/
def congr (e₁ : RightMRBEquiv R mOp m'Op) (e₂ : LeftMRBEquiv R nOp n'Op) :
    MRBTensor R mOp nOp ≃+ MRBTensor R m'Op n'Op where
  toFun := map e₁.toRightMRBHom e₂.toLeftMRBHom
  invFun := map e₁.symm.toRightMRBHom e₂.symm.toLeftMRBHom
  left_inv x := by
    exact DFunLike.congr_fun (hom_ext (ψ₁ := (map e₁.symm.toRightMRBHom e₂.symm.toLeftMRBHom).comp
      (map e₁.toRightMRBHom e₂.toLeftMRBHom)) (ψ₂ := AddMonoidHom.id _) fun m n ↦ by simp) x
  right_inv y := by
    exact DFunLike.congr_fun (hom_ext (ψ₁ := (map e₁.toRightMRBHom e₂.toLeftMRBHom).comp
      (map e₁.symm.toRightMRBHom e₂.symm.toLeftMRBHom)) (ψ₂ := AddMonoidHom.id _)
      fun m' n' ↦ by simp) y
  map_add' := by exact map_add (map e₁.toRightMRBHom e₂.toLeftMRBHom)
@[simp, grind =] lemma congr_tmul (e₁ : RightMRBEquiv R mOp m'Op) (e₂ : LeftMRBEquiv R nOp n'Op)
    (m : M) (n : N) : congr e₁ e₂ (tmul R mOp nOp m n) = tmul R m'Op n'Op (e₁ m) (e₂ n) :=
  map_tmul e₁.toRightMRBHom e₂.toLeftMRBHom m n
@[simp, grind =] lemma congr_symm_tmul (e₁ : RightMRBEquiv R mOp m'Op)
    (e₂ : LeftMRBEquiv R nOp n'Op) (m' : M') (n' : N') :
    (congr e₁ e₂).symm (tmul R m'Op n'Op m' n') = tmul R mOp nOp (e₁.symm m') (e₂.symm n') :=
  map_tmul e₁.symm.toRightMRBHom e₂.symm.toLeftMRBHom m' n'
/-- Compatibility of `MRBTensor.map` with `mrbTensorEquivOperatorTensor` and
`TauCeti.BalancedTensorProduct.map`. -/
theorem mrbTensorEquivOperatorTensor_map [Algebra k R]
    [IsScalarTower k Rᵐᵒᵖ M] [IsScalarTower k Rᵐᵒᵖ M']
    [IsScalarTower k R N] [IsScalarTower k R N'] {wt : Ω → k} {P : Ω → R →ₗ[k] R}
    (hM : IsRightMRBModule wt P mOp) (hM' : IsRightMRBModule wt P m'Op)
    (hN : IsLeftMRBModule wt P nOp) (hN' : IsLeftMRBModule wt P n'Op)
    (f : RightMRBHom R mOp m'Op) (g : LeftMRBHom R nOp n'Op) (x : MRBTensor R mOp nOp) :
    mrbTensorEquivOperatorTensor hM' hN' (map f g x) =
      (let _ := hM.toOperatorRingOpModule
       let _ := hM'.toOperatorRingOpModule
       let _ := hN.toOperatorRingModule
       let _ := hN'.toOperatorRingModule
       TauCeti.BalancedTensorProduct.map
         (f.toLinearMap.restrictScalars k) (g.toLinearMap.restrictScalars k)
         (by intro a m; exact (hM.toOperatorOpLinearMap hM' f).map_smul (MulOpposite.op a) m)
         (by intro a n; exact (hN.toOperatorLinearMap hN' g).map_smul a n)
         (mrbTensorEquivOperatorTensor hM hN x)) := by
  let _ := hM.toOperatorRingOpModule
  let _ := hM'.toOperatorRingOpModule
  let _ := hN.toOperatorRingModule
  let _ := hN'.toOperatorRingModule
  dsimp only
  induction x using induction_on with
  | zero => simp
  | tmul m n =>
    rw [map_tmul, mrbTensorEquivOperatorTensor_tmul, mrbTensorEquivOperatorTensor_tmul,
      TauCeti.BalancedTensorProduct.map_tmul]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]
end MRBTensor

section AdditiveTensorFunctors
universe v u₁ u₂ u₃ u₄
variable {k : Type u₁} [CommRing k] {Ω : Type u₂} {R : Type u₃} [Ring R] [Algebra k R]
  {wt : Ω → k} {P : Ω → R →ₗ[k] R}
/-- Covariant additive functor $F_M = M \otimes_{(R, P_\Omega)} - : {}_{(R, P_\Omega)}\mathbf{Mod}
\to \mathbf{Ab}$ induced by a right $(R, P_\Omega)$-module $(M, m_{\mathrm{op}})$. -/
def leftTensorMRBFunctor {M : Type u₄} [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M]
    (mOp : Ω → M →ₗ[k] M) : LeftMRBModCat.{v} k wt P ⥤ AddCommGrpCat.{max u₄ v} where
  obj S := AddCommGrpCat.of (MRBTensor R mOp S.op)
  map θ := AddCommGrpCat.ofHom (MRBTensor.map (RightMRBHom.id R mOp) θ)
  map_id S := by
    change AddCommGrpCat.ofHom (MRBTensor.map (RightMRBHom.id R mOp) (LeftMRBHom.id R S.op)) = _
    rw [MRBTensor.map_id, AddCommGrpCat.ofHom_id]
  map_comp f g := by
    change AddCommGrpCat.ofHom (MRBTensor.map (RightMRBHom.id R mOp) (g.comp f)) = _
    nth_rw 1 [← RightMRBHom.id_comp (RightMRBHom.id R mOp)]
    rw [MRBTensor.map_comp, AddCommGrpCat.ofHom_comp]
instance instAdditive_leftTensorMRBFunctor {M : Type u₄}
    [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] (mOp : Ω → M →ₗ[k] M) :
    (leftTensorMRBFunctor.{v} (wt := wt) (P := P) mOp).Additive where
  map_add := by
    intro _ _ f g; apply AddCommGrpCat.hom_ext
    exact MRBTensor.map_add_right (RightMRBHom.id R mOp) f g
/-- Same-universe specialization $F_M : {}_{(R, P_\Omega)}\mathbf{Mod} \to \mathbf{Ab}$. -/
abbrev leftTensorMRBCatFunctor (M : RightMRBModCat.{v} k wt P) :
    LeftMRBModCat.{v} k wt P ⥤ AddCommGrpCat.{v} := leftTensorMRBFunctor.{v} M.op
/-- Covariant additive functor $G_M = - \otimes_{(R, P_\Omega)} M : \mathbf{Mod}_{(R, P_\Omega)}
\to \mathbf{Ab}$ induced by a left $(R, P_\Omega)$-module $(M, m_{\mathrm{op}})$. -/
def rightTensorMRBFunctor {M : Type u₄} [AddCommGroup M] [Module k M] [Module R M]
    (mOp : Ω → M →ₗ[k] M) : RightMRBModCat.{v} k wt P ⥤ AddCommGrpCat.{max v u₄} where
  obj S := AddCommGrpCat.of (MRBTensor R S.op mOp)
  map θ := AddCommGrpCat.ofHom (MRBTensor.map θ (LeftMRBHom.id R mOp))
  map_id S := by
    change AddCommGrpCat.ofHom (MRBTensor.map (RightMRBHom.id R S.op) (LeftMRBHom.id R mOp)) = _
    rw [MRBTensor.map_id, AddCommGrpCat.ofHom_id]
  map_comp f g := by
    change AddCommGrpCat.ofHom (MRBTensor.map (g.comp f) (LeftMRBHom.id R mOp)) = _
    nth_rw 1 [← LeftMRBHom.id_comp (LeftMRBHom.id R mOp)]
    rw [MRBTensor.map_comp, AddCommGrpCat.ofHom_comp]
instance instAdditive_rightTensorMRBFunctor {M : Type u₄}
    [AddCommGroup M] [Module k M] [Module R M] (mOp : Ω → M →ₗ[k] M) :
    (rightTensorMRBFunctor.{v} (wt := wt) (P := P) mOp).Additive where
  map_add := by
    intro _ _ f g; apply AddCommGrpCat.hom_ext
    exact MRBTensor.map_add_left f g (LeftMRBHom.id R mOp)
/-- Same-universe specialization $G_M : \mathbf{Mod}_{(R, P_\Omega)} \to \mathbf{Ab}$. -/
abbrev rightTensorMRBCatFunctor (M : LeftMRBModCat.{v} k wt P) :
    RightMRBModCat.{v} k wt P ⥤ AddCommGrpCat.{v} := rightTensorMRBFunctor.{v} M.op
end AdditiveTensorFunctors
end TensorMapAndFunctors

/-! ### Bimodule-induced module structures on $M \otimes_{(R, P_\Omega)} S$ -/

section TensorBimodLeftSection
/-- Type wrapper equipping `MRBTensor R mR sL` with the left $(R', P'_\Omega)$-module structure
induced by an $(R', P'_\Omega)$-$(R, P_\Omega)$-bimodule $(M, m_L, m_R)$ and a left $(R,
P_\Omega)$-module $(S, s_L)$ via $r' \cdot (m \otimes s) = (r' m) \otimes s$. -/
@[ext] structure TensorBimodLeft {k Ω M S : Type*} (R' R : Type*)
    [CommRing k] [Ring R'] [Algebra k R'] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R' M] [Module Rᵐᵒᵖ M]
    [IsScalarTower k R' M] [IsScalarTower k Rᵐᵒᵖ M] [SMulCommClass R' Rᵐᵒᵖ M]
    [AddCommGroup S] [Module k S] [Module R S]
    {wt : Ω → k} {P' : Ω → R' →ₗ[k] R'} {P : Ω → R →ₗ[k] R}
    (mL mR : Ω → M →ₗ[k] M) (sL : Ω → S →ₗ[k] S) (hM : IsMRBBimodule wt P' P mL mR) where
  /-- Underlying element of $M \otimes_{(R, P_\Omega)} S$. -/
  toMRBTensor : MRBTensor R mR sL
variable {k Ω R' R M S : Type*}
  [CommRing k] [Ring R'] [Algebra k R'] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module R' M] [Module Rᵐᵒᵖ M]
  [IsScalarTower k R' M] [IsScalarTower k Rᵐᵒᵖ M] [SMulCommClass R' Rᵐᵒᵖ M]
  [AddCommGroup S] [Module k S] [Module R S]
  {wt : Ω → k} {P' : Ω → R' →ₗ[k] R'} {P : Ω → R →ₗ[k] R}

namespace TensorBimodLeft
variable {mL mR : Ω → M →ₗ[k] M} {sL : Ω → S →ₗ[k] S} {hM : IsMRBBimodule wt P' P mL mR}
lemma toMRBTensor_injective :
    Function.Injective (toMRBTensor : TensorBimodLeft R' R mL mR sL hM → _)
  | ⟨_⟩, ⟨_⟩, rfl => rfl
instance instZero : Zero (TensorBimodLeft R' R mL mR sL hM) := ⟨⟨0⟩⟩
instance instAdd : Add (TensorBimodLeft R' R mL mR sL hM) :=
  ⟨fun x y ↦ ⟨x.toMRBTensor + y.toMRBTensor⟩⟩
instance instNeg : Neg (TensorBimodLeft R' R mL mR sL hM) := ⟨fun x ↦ ⟨-x.toMRBTensor⟩⟩
instance instSub : Sub (TensorBimodLeft R' R mL mR sL hM) :=
  ⟨fun x y ↦ ⟨x.toMRBTensor - y.toMRBTensor⟩⟩
instance instSMulNat : SMul ℕ (TensorBimodLeft R' R mL mR sL hM) :=
  ⟨fun c x ↦ ⟨c • x.toMRBTensor⟩⟩
instance instSMulInt : SMul ℤ (TensorBimodLeft R' R mL mR sL hM) :=
  ⟨fun z x ↦ ⟨z • x.toMRBTensor⟩⟩
instance instAddCommGroup : AddCommGroup (TensorBimodLeft R' R mL mR sL hM) :=
  toMRBTensor_injective.addCommGroup toMRBTensor
    (by rfl) (by intro _ _; rfl) (by intro _; rfl)
    (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl)
/-- Canonical additive equivalence between `TensorBimodLeft` and `MRBTensor R mR sL`. -/
def toMRBTensorAddEquiv : TensorBimodLeft R' R mL mR sL hM ≃+ MRBTensor R mR sL :=
  { toFun := toMRBTensor, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl }
@[simp, grind =] lemma toMRBTensorAddEquiv_apply (x : TensorBimodLeft R' R mL mR sL hM) :
    toMRBTensorAddEquiv x = x.toMRBTensor := rfl
@[simp, grind =] lemma toMRBTensorAddEquiv_symm_apply (t : MRBTensor R mR sL) :
    (toMRBTensorAddEquiv (R' := R') (hM := hM)).symm t = ⟨t⟩ := rfl
/-- Lift an additive endomorphism of `MRBTensor R mR sL` to `TensorBimodLeft`. -/
def liftEnd : AddMonoid.End (MRBTensor R mR sL) →+*
    AddMonoid.End (TensorBimodLeft R' R mL mR sL hM) :=
  { toFun := fun e ↦
      { toFun := fun x ↦ ⟨e x.toMRBTensor⟩, map_zero' := by exact TensorBimodLeft.ext (map_zero e),
        map_add' := fun x y ↦ by exact TensorBimodLeft.ext (map_add e x.toMRBTensor y.toMRBTensor) }
    map_one' := by rfl, map_mul' := fun _ _ ↦ by rfl,
    map_zero' := by rfl, map_add' := fun _ _ ↦ by rfl }
/-- Pure tensor $m \otimes_{(R, P_\Omega)} s$ in `TensorBimodLeft`. -/
def tmul (m : M) (s : S) : TensorBimodLeft R' R mL mR sL hM := ⟨MRBTensor.tmul R mR sL m s⟩
@[simp, grind =] lemma toMRBTensor_tmul (m : M) (s : S) :
    (tmul (R' := R') (sL := sL) (hM := hM) m s).toMRBTensor = MRBTensor.tmul R mR sL m s := rfl
@[simp, grind =] theorem add_tmul (m₁ m₂ : M) (s : S) :
    tmul (R' := R') (sL := sL) (hM := hM) (m₁ + m₂) s = tmul m₁ s + tmul m₂ s :=
  TensorBimodLeft.ext (MRBTensor.add_tmul m₁ m₂ s)
@[simp, grind =] theorem tmul_add (m : M) (s₁ s₂ : S) :
    tmul (R' := R') (sL := sL) (hM := hM) m (s₁ + s₂) = tmul m s₁ + tmul m s₂ :=
  TensorBimodLeft.ext (MRBTensor.tmul_add m s₁ s₂)
@[simp, grind =] theorem zero_tmul (s : S) : tmul (R' := R') (sL := sL) (hM := hM) (0 : M) s = 0 :=
  TensorBimodLeft.ext (MRBTensor.zero_tmul s)
@[simp, grind =] theorem tmul_zero (m : M) : tmul (R' := R') (sL := sL) (hM := hM) m (0 : S) = 0 :=
  TensorBimodLeft.ext (MRBTensor.tmul_zero m)
@[simp, grind =] theorem neg_tmul (m : M) (s : S) :
    tmul (R' := R') (sL := sL) (hM := hM) (-m) s = -tmul m s :=
  TensorBimodLeft.ext (MRBTensor.neg_tmul m s)
@[simp, grind =] theorem tmul_neg (m : M) (s : S) :
    tmul (R' := R') (sL := sL) (hM := hM) m (-s) = -tmul m s :=
  TensorBimodLeft.ext (MRBTensor.tmul_neg m s)
/-- Structural induction principle for `TensorBimodLeft`. -/
theorem induction_on {motive : TensorBimodLeft R' R mL mR sL hM → Prop}
    (x : TensorBimodLeft R' R mL mR sL hM) (zero : motive 0)
    (tmul : ∀ (m : M) (s : S), motive (tmul m s))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  rcases x with ⟨t⟩
  exact MRBTensor.induction_on (motive := fun t ↦ motive ⟨t⟩) t zero tmul
    fun a b ha hb ↦ add ⟨a⟩ ⟨b⟩ ha hb
/-- Endomorphism of `MRBTensor R mR sL` implementing left $R'$-scalar multiplication. -/
def smulEnd (r' : R') : MRBTensor R mR sL →+ MRBTensor R mR sL :=
  MRBTensor.lift (fun p ↦ MRBTensor.tmul R mR sL (r' • p.1) p.2)
    ⟨fun m₁ m₂ s ↦ by dsimp only; rw [smul_add, MRBTensor.add_tmul],
     fun m s₁ s₂ ↦ by dsimp only; rw [MRBTensor.tmul_add],
     fun m s r ↦ by dsimp only; rw [smul_comm r' (MulOpposite.op r) m, MRBTensor.smul_tmul],
     fun ω m s ↦ by dsimp only; rw [← hM.rightOp_smul_left ω r' m, MRBTensor.op_tmul]⟩
@[simp] lemma smulEnd_tmul (r' : R') (m : M) (s : S) :
    smulEnd (sL := sL) (hM := hM) r' (MRBTensor.tmul R mR sL m s) =
      MRBTensor.tmul R mR sL (r' • m) s := MRBTensor.lift_tmul _ _ m s
/-- Ring map $R' \to \mathrm{End}_{\mathbb{Z}}(M \otimes_{(R, P_\Omega)} S)$ on `MRBTensor`. -/
def smulTensorRingHom : R' →+* AddMonoid.End (MRBTensor R mR sL) :=
  MRBTensor.mkEndRingHom (smulEnd (sL := sL) (hM := hM)) (fun _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp [mul_smul]) (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp [add_smul])
/-- Left $R'$-module structure on `TensorBimodLeft` via $r' \cdot (m \otimes s) = (r' m) \otimes
s$. -/
instance instModule : Module R' (TensorBimodLeft R' R mL mR sL hM) :=
  Module.compHom (TensorBimodLeft R' R mL mR sL hM)
    ((liftEnd (R' := R') (hM := hM)).comp (smulTensorRingHom (sL := sL) (hM := hM)))
@[simp, grind =] theorem smul_tmul (r' : R') (m : M) (s : S) :
    r' • tmul (R' := R') (sL := sL) (hM := hM) m s = tmul (r' • m) s :=
  TensorBimodLeft.ext (smulEnd_tmul (sL := sL) (hM := hM) r' m s)
/-- Base $k$-module structure on `TensorBimodLeft` restricted along `algebraMap k R'`. -/
instance (priority := 1200) instModuleK : Module k (TensorBimodLeft R' R mL mR sL hM) :=
  Module.compHom (TensorBimodLeft R' R mL mR sL hM) (algebraMap k R')
instance instIsScalarTower : IsScalarTower k R' (TensorBimodLeft R' R mL mR sL hM) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
@[grind =] theorem smul_k_tmul (c : k) (m : M) (s : S) :
    c • tmul (R' := R') (sL := sL) (hM := hM) m s = tmul (c • m) s := by
  change algebraMap k R' c • tmul (R' := R') (sL := sL) (hM := hM) m s = _
  rw [smul_tmul, IsScalarTower.algebraMap_smul]
end TensorBimodLeft
/-- Endomorphism of `MRBTensor R mR sL` sending $m \otimes s \mapsto m_L(\omega, m) \otimes s$. -/
def tensorBimodLeftOpEnd {mL mR : Ω → M →ₗ[k] M} (hM : IsMRBBimodule wt P' P mL mR)
    (sL : Ω → S →ₗ[k] S) (ω : Ω) : MRBTensor R mR sL →+ MRBTensor R mR sL :=
  MRBTensor.lift (fun p ↦ MRBTensor.tmul R mR sL (mL ω p.1) p.2)
    ⟨fun m₁ m₂ s ↦ by dsimp only; rw [map_add, MRBTensor.add_tmul],
     fun m s₁ s₂ ↦ by dsimp only; rw [MRBTensor.tmul_add],
     fun m s r ↦ by dsimp only; rw [hM.leftOp_smul_right ω r m, MRBTensor.smul_tmul],
     fun ω' m s ↦ by dsimp only; rw [← hM.op_comm ω ω' m, MRBTensor.op_tmul]⟩
@[simp] lemma tensorBimodLeftOpEnd_tmul {mL mR : Ω → M →ₗ[k] M} (hM : IsMRBBimodule wt P' P mL mR)
    (sL : Ω → S →ₗ[k] S) (ω : Ω) (m : M) (s : S) :
    tensorBimodLeftOpEnd hM sL ω (MRBTensor.tmul R mR sL m s) =
      MRBTensor.tmul R mR sL (mL ω m) s := MRBTensor.lift_tmul _ _ m s
/-- Induced $k$-linear operator family $\mathfrak{q}_\omega(m \otimes s) = m_L(\omega, m) \otimes
s$ on `TensorBimodLeft`. -/
def tensorBimodLeftOp {mL mR : Ω → M →ₗ[k] M} (hM : IsMRBBimodule wt P' P mL mR)
    (sL : Ω → S →ₗ[k] S) (ω : Ω) :
    TensorBimodLeft R' R mL mR sL hM →ₗ[k] TensorBimodLeft R' R mL mR sL hM where
  toFun x := ⟨tensorBimodLeftOpEnd hM sL ω x.toMRBTensor⟩
  map_add' x y := by exact TensorBimodLeft.ext (map_add _ x.toMRBTensor y.toMRBTensor)
  map_smul' c x := by
    exact TensorBimodLeft.ext (DFunLike.congr_fun
      (MRBTensor.hom_ext (ψ₁ := (tensorBimodLeftOpEnd hM sL ω).comp
          (TensorBimodLeft.smulEnd (sL := sL) (hM := hM) (algebraMap k R' c)))
        (ψ₂ := (TensorBimodLeft.smulEnd (sL := sL) (hM := hM) (algebraMap k R' c)).comp
          (tensorBimodLeftOpEnd hM sL ω)) fun m s ↦ by simp) x.toMRBTensor)
@[simp, grind =] theorem tensorBimodLeftOp_tmul {mL mR : Ω → M →ₗ[k] M}
    (hM : IsMRBBimodule wt P' P mL mR) (sL : Ω → S →ₗ[k] S) (ω : Ω) (m : M) (s : S) :
    tensorBimodLeftOp hM sL ω (TensorBimodLeft.tmul m s) = TensorBimodLeft.tmul (mL ω m) s :=
  TensorBimodLeft.ext (tensorBimodLeftOpEnd_tmul hM sL ω m s)
/-- If $M$ is an $(R', P'_\Omega)$-$(R, P_\Omega)$-bimodule and $S$ is a left $\Omega$-operated
$R$-module, then $M \otimes_{(R, P_\Omega)} S$ equipped with `tensorBimodLeftOp` is a left $(R',
P'_\Omega)$-module. -/
theorem IsMRBBimodule.isLeftMRBModule_tensorBimodLeft {mL mR : Ω → M →ₗ[k] M}
    (hM : IsMRBBimodule wt P' P mL mR) (sL : Ω → S →ₗ[k] S) :
    IsLeftMRBModule wt P' (tensorBimodLeftOp hM sL) := by
  rw [isLeftMRBModule_iff]; intro α β r' x
  induction x using TensorBimodLeft.induction_on with
  | zero => simp
  | tmul m s =>
    simp only [tensorBimodLeftOp_tmul, TensorBimodLeft.smul_tmul, TensorBimodLeft.smul_k_tmul,
      ← TensorBimodLeft.add_tmul]
    exact congr_arg (fun u ↦ TensorBimodLeft.tmul u s) (hM.left α β r' m)
  | add a b ha hb => simp only [map_add, smul_add, ha, hb]; abel
end TensorBimodLeftSection

section TensorBimodRightSection
/-- Type wrapper equipping `MRBTensor R mR sL` with the right $(R', P'_\Omega)$-module structure
induced by a right $(R, P_\Omega)$-module $(M, m_R)$ and an $(R, P_\Omega)$-$(R', P'_\Omega)$-
bimodule $(S, s_L, s_R)$ via $(m \otimes s) \cdot r' = m \otimes (s r')$. -/
@[ext] structure TensorBimodRight {k Ω M S : Type*} (R' R : Type*)
    [CommRing k] [Ring R'] [Algebra k R'] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M]
    [AddCommGroup S] [Module k S] [Module R S] [Module R'ᵐᵒᵖ S]
    [IsScalarTower k R S] [IsScalarTower k R'ᵐᵒᵖ S] [SMulCommClass R R'ᵐᵒᵖ S]
    {wt : Ω → k} {P : Ω → R →ₗ[k] R} {P' : Ω → R' →ₗ[k] R'}
    (mR : Ω → M →ₗ[k] M) (sL sR : Ω → S →ₗ[k] S) (hS : IsMRBBimodule wt P P' sL sR) where
  /-- Underlying element of $M \otimes_{(R, P_\Omega)} S$. -/
  toMRBTensor : MRBTensor R mR sL
variable {k Ω R' R M M' M'' S : Type*}
  [CommRing k] [Ring R'] [Algebra k R'] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [AddCommGroup M'] [Module k M'] [Module Rᵐᵒᵖ M']
  [AddCommGroup M''] [Module k M''] [Module Rᵐᵒᵖ M'']
  [AddCommGroup S] [Module k S] [Module R S] [Module R'ᵐᵒᵖ S]
  [IsScalarTower k R S] [IsScalarTower k R'ᵐᵒᵖ S] [SMulCommClass R R'ᵐᵒᵖ S]
  {wt : Ω → k} {P : Ω → R →ₗ[k] R} {P' : Ω → R' →ₗ[k] R'}

namespace TensorBimodRight
variable {mR : Ω → M →ₗ[k] M} {sL sR : Ω → S →ₗ[k] S} {hS : IsMRBBimodule wt P P' sL sR}
lemma toMRBTensor_injective :
    Function.Injective (toMRBTensor : TensorBimodRight R' R mR sL sR hS → _)
  | ⟨_⟩, ⟨_⟩, rfl => rfl
instance instZero : Zero (TensorBimodRight R' R mR sL sR hS) := ⟨⟨0⟩⟩
instance instAdd : Add (TensorBimodRight R' R mR sL sR hS) :=
  ⟨fun x y ↦ ⟨x.toMRBTensor + y.toMRBTensor⟩⟩
instance instNeg : Neg (TensorBimodRight R' R mR sL sR hS) := ⟨fun x ↦ ⟨-x.toMRBTensor⟩⟩
instance instSub : Sub (TensorBimodRight R' R mR sL sR hS) :=
  ⟨fun x y ↦ ⟨x.toMRBTensor - y.toMRBTensor⟩⟩
instance instSMulNat : SMul ℕ (TensorBimodRight R' R mR sL sR hS) :=
  ⟨fun c x ↦ ⟨c • x.toMRBTensor⟩⟩
instance instSMulInt : SMul ℤ (TensorBimodRight R' R mR sL sR hS) :=
  ⟨fun z x ↦ ⟨z • x.toMRBTensor⟩⟩
instance instAddCommGroup : AddCommGroup (TensorBimodRight R' R mR sL sR hS) :=
  toMRBTensor_injective.addCommGroup toMRBTensor
    (by rfl) (by intro _ _; rfl) (by intro _; rfl)
    (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl)
/-- Canonical additive equivalence between `TensorBimodRight` and `MRBTensor R mR sL`. -/
def toMRBTensorAddEquiv : TensorBimodRight R' R mR sL sR hS ≃+ MRBTensor R mR sL :=
  { toFun := toMRBTensor, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl }
@[simp, grind =] lemma toMRBTensorAddEquiv_apply (x : TensorBimodRight R' R mR sL sR hS) :
    toMRBTensorAddEquiv x = x.toMRBTensor := rfl
@[simp, grind =] lemma toMRBTensorAddEquiv_symm_apply (t : MRBTensor R mR sL) :
    (toMRBTensorAddEquiv (R' := R') (hS := hS)).symm t = ⟨t⟩ := rfl
/-- Lift an additive endomorphism of `MRBTensor R mR sL` to `TensorBimodRight`. -/
def liftEnd : AddMonoid.End (MRBTensor R mR sL) →+*
    AddMonoid.End (TensorBimodRight R' R mR sL sR hS) :=
  { toFun := fun e ↦
      { toFun := fun x ↦ ⟨e x.toMRBTensor⟩
        map_zero' := by exact TensorBimodRight.ext (map_zero e)
        map_add' := fun x y ↦ by
          exact TensorBimodRight.ext (map_add e x.toMRBTensor y.toMRBTensor) }
    map_one' := by rfl, map_mul' := fun _ _ ↦ by rfl,
    map_zero' := by rfl, map_add' := fun _ _ ↦ by rfl }
/-- Pure tensor $m \otimes_{(R, P_\Omega)} s$ in `TensorBimodRight`. -/
def tmul (m : M) (s : S) : TensorBimodRight R' R mR sL sR hS := ⟨MRBTensor.tmul R mR sL m s⟩
@[simp, grind =] lemma toMRBTensor_tmul (m : M) (s : S) :
    (tmul (R' := R') (mR := mR) (hS := hS) m s).toMRBTensor = MRBTensor.tmul R mR sL m s := rfl
@[simp, grind =] theorem add_tmul (m₁ m₂ : M) (s : S) :
    tmul (R' := R') (mR := mR) (hS := hS) (m₁ + m₂) s = tmul m₁ s + tmul m₂ s :=
  TensorBimodRight.ext (MRBTensor.add_tmul m₁ m₂ s)
@[simp, grind =] theorem tmul_add (m : M) (s₁ s₂ : S) :
    tmul (R' := R') (mR := mR) (hS := hS) m (s₁ + s₂) = tmul m s₁ + tmul m s₂ :=
  TensorBimodRight.ext (MRBTensor.tmul_add m s₁ s₂)
@[simp, grind =] theorem zero_tmul (s : S) : tmul (R' := R') (mR := mR) (hS := hS) (0 : M) s = 0 :=
  TensorBimodRight.ext (MRBTensor.zero_tmul s)
@[simp, grind =] theorem tmul_zero (m : M) : tmul (R' := R') (mR := mR) (hS := hS) m (0 : S) = 0 :=
  TensorBimodRight.ext (MRBTensor.tmul_zero m)
@[simp, grind =] theorem neg_tmul (m : M) (s : S) :
    tmul (R' := R') (mR := mR) (hS := hS) (-m) s = -tmul m s :=
  TensorBimodRight.ext (MRBTensor.neg_tmul m s)
@[simp, grind =] theorem tmul_neg (m : M) (s : S) :
    tmul (R' := R') (mR := mR) (hS := hS) m (-s) = -tmul m s :=
  TensorBimodRight.ext (MRBTensor.tmul_neg m s)
theorem smul_ring_tmul (r : R) (m : M) (s : S) :
    tmul (R' := R') (mR := mR) (hS := hS) (MulOpposite.op r • m) s = tmul m (r • s) :=
  TensorBimodRight.ext (MRBTensor.smul_tmul r m s)
theorem op_ring_tmul (ω : Ω) (m : M) (s : S) :
    tmul (R' := R') (mR := mR) (hS := hS) (mR ω m) s = tmul m (sL ω s) :=
  TensorBimodRight.ext (MRBTensor.op_tmul ω m s)
/-- Structural induction principle for `TensorBimodRight`. -/
theorem induction_on {motive : TensorBimodRight R' R mR sL sR hS → Prop}
    (x : TensorBimodRight R' R mR sL sR hS) (zero : motive 0)
    (tmul : ∀ (m : M) (s : S), motive (tmul m s))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  rcases x with ⟨t⟩
  exact MRBTensor.induction_on (motive := fun t ↦ motive ⟨t⟩) t zero tmul
    fun a b ha hb ↦ add ⟨a⟩ ⟨b⟩ ha hb
/-- Endomorphism of `MRBTensor R mR sL` implementing right $R'$-scalar multiplication. -/
def smulEnd (r' : R'ᵐᵒᵖ) : MRBTensor R mR sL →+ MRBTensor R mR sL :=
  MRBTensor.lift (fun p ↦ MRBTensor.tmul R mR sL p.1 (r' • p.2))
    ⟨fun m₁ m₂ s ↦ by dsimp only; rw [MRBTensor.add_tmul],
     fun m s₁ s₂ ↦ by dsimp only; rw [smul_add, MRBTensor.tmul_add],
     fun m s r ↦ by dsimp only; rw [MRBTensor.smul_tmul, smul_comm r r' s],
     fun ω m s ↦ by
       dsimp only
       rw [MRBTensor.op_tmul, ← MulOpposite.op_unop r', hS.leftOp_smul_right ω r'.unop s]⟩
@[simp] lemma smulEnd_tmul (r' : R'ᵐᵒᵖ) (m : M) (s : S) :
    smulEnd (mR := mR) (hS := hS) r' (MRBTensor.tmul R mR sL m s) =
      MRBTensor.tmul R mR sL m (r' • s) := MRBTensor.lift_tmul _ _ m s
/-- Ring map $R'^{\mathrm{op}} \to \mathrm{End}_{\mathbb{Z}}(M \otimes_{(R, P_\Omega)} S)$. -/
def smulTensorRingHom : R'ᵐᵒᵖ →+* AddMonoid.End (MRBTensor R mR sL) :=
  MRBTensor.mkEndRingHom (smulEnd (mR := mR) (hS := hS)) (fun _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp [mul_smul]) (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp [add_smul])
/-- Right $R'$-module structure (`Module R'ᵐᵒᵖ`) on `TensorBimodRight` via $(m \otimes s) \cdot r'
= m \otimes (s r')$. -/
instance instModule : Module R'ᵐᵒᵖ (TensorBimodRight R' R mR sL sR hS) :=
  Module.compHom (TensorBimodRight R' R mR sL sR hS)
    ((liftEnd (R' := R') (hS := hS)).comp (smulTensorRingHom (mR := mR) (hS := hS)))
@[simp, grind =] theorem smul_tmul (r' : R'ᵐᵒᵖ) (m : M) (s : S) :
    r' • tmul (R' := R') (mR := mR) (hS := hS) m s = tmul m (r' • s) :=
  TensorBimodRight.ext (smulEnd_tmul (mR := mR) (hS := hS) r' m s)
/-- Base $k$-module structure on `TensorBimodRight` restricted along `algebraMap k R'ᵐᵒᵖ`. -/
instance (priority := 1200) instModuleK : Module k (TensorBimodRight R' R mR sL sR hS) :=
  Module.compHom (TensorBimodRight R' R mR sL sR hS) (algebraMap k R'ᵐᵒᵖ)
instance instIsScalarTower : IsScalarTower k R'ᵐᵒᵖ (TensorBimodRight R' R mR sL sR hS) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
@[grind =] theorem smul_k_tmul (c : k) (m : M) (s : S) :
    c • tmul (R' := R') (mR := mR) (hS := hS) m s = tmul m (c • s) := by
  change algebraMap k R'ᵐᵒᵖ c • tmul (R' := R') (mR := mR) (hS := hS) m s = _
  rw [smul_tmul, IsScalarTower.algebraMap_smul]
end TensorBimodRight
/-- Endomorphism of `MRBTensor R mR sL` sending $m \otimes s \mapsto m \otimes s_R(\omega, s)$. -/
def tensorBimodRightOpEnd (mR : Ω → M →ₗ[k] M) {sL sR : Ω → S →ₗ[k] S}
    (hS : IsMRBBimodule wt P P' sL sR) (ω : Ω) : MRBTensor R mR sL →+ MRBTensor R mR sL :=
  MRBTensor.lift (fun p ↦ MRBTensor.tmul R mR sL p.1 (sR ω p.2))
    ⟨fun m₁ m₂ s ↦ by dsimp only; rw [MRBTensor.add_tmul],
     fun m s₁ s₂ ↦ by dsimp only; rw [map_add, MRBTensor.tmul_add],
     fun m s r ↦ by dsimp only; rw [MRBTensor.smul_tmul, ← hS.rightOp_smul_left ω r s],
     fun ω' m s ↦ by dsimp only; rw [MRBTensor.op_tmul, hS.op_comm ω' ω s]⟩
@[simp] lemma tensorBimodRightOpEnd_tmul (mR : Ω → M →ₗ[k] M) {sL sR : Ω → S →ₗ[k] S}
    (hS : IsMRBBimodule wt P P' sL sR) (ω : Ω) (m : M) (s : S) :
    tensorBimodRightOpEnd mR hS ω (MRBTensor.tmul R mR sL m s) =
      MRBTensor.tmul R mR sL m (sR ω s) := MRBTensor.lift_tmul _ _ m s
/-- Induced $k$-linear operator family $\mathfrak{q}_\omega(m \otimes s) = m \otimes s_R(\omega,
s)$ on `TensorBimodRight`. -/
def tensorBimodRightOp (mR : Ω → M →ₗ[k] M) {sL sR : Ω → S →ₗ[k] S}
    (hS : IsMRBBimodule wt P P' sL sR) (ω : Ω) :
    TensorBimodRight R' R mR sL sR hS →ₗ[k] TensorBimodRight R' R mR sL sR hS where
  toFun x := ⟨tensorBimodRightOpEnd mR hS ω x.toMRBTensor⟩
  map_add' x y := by exact TensorBimodRight.ext (map_add _ x.toMRBTensor y.toMRBTensor)
  map_smul' c x := by
    exact TensorBimodRight.ext (DFunLike.congr_fun
      (MRBTensor.hom_ext (ψ₁ := (tensorBimodRightOpEnd mR hS ω).comp
          (TensorBimodRight.smulEnd (mR := mR) (hS := hS) (algebraMap k R'ᵐᵒᵖ c)))
        (ψ₂ := (TensorBimodRight.smulEnd (mR := mR) (hS := hS) (algebraMap k R'ᵐᵒᵖ c)).comp
          (tensorBimodRightOpEnd mR hS ω))
        fun m s ↦ by
          simp only [AddMonoidHom.comp_apply, TensorBimodRight.smulEnd_tmul,
            tensorBimodRightOpEnd_tmul, IsScalarTower.algebraMap_smul, map_smul]) x.toMRBTensor)
@[simp, grind =] theorem tensorBimodRightOp_tmul (mR : Ω → M →ₗ[k] M) {sL sR : Ω → S →ₗ[k] S}
    (hS : IsMRBBimodule wt P P' sL sR) (ω : Ω) (m : M) (s : S) :
    tensorBimodRightOp mR hS ω (TensorBimodRight.tmul m s) = TensorBimodRight.tmul m (sR ω s) :=
  TensorBimodRight.ext (tensorBimodRightOpEnd_tmul mR hS ω m s)
/-- If $M$ is a right $\Omega$-operated $R$-module and $S$ is an $(R, P_\Omega)$-$(R',
P'_\Omega)$- bimodule, then $M \otimes_{(R, P_\Omega)} S$ equipped with `tensorBimodRightOp` is a
right $(R', P'_\Omega)$-module. -/
theorem IsMRBBimodule.isRightMRBModule_tensorBimodRight (mR : Ω → M →ₗ[k] M)
    {sL sR : Ω → S →ₗ[k] S} (hS : IsMRBBimodule wt P P' sL sR) :
    IsRightMRBModule wt P' (tensorBimodRightOp mR hS) := by
  rw [isRightMRBModule_iff]; intro α β r' x
  induction x using TensorBimodRight.induction_on with
  | zero => simp
  | tmul m s =>
    simp only [tensorBimodRightOp_tmul, TensorBimodRight.smul_tmul, TensorBimodRight.smul_k_tmul,
      ← TensorBimodRight.tmul_add]
    exact congr_arg (TensorBimodRight.tmul m) (hS.right α β r' s)
  | add a b ha hb => simp only [map_add, smul_add, ha, hb]; abel
/-- Covariant functoriality of `TensorBimodRight` in its left factor along `f : RightMRBHom`. -/
def TensorBimodRight.mapDomain {mR : Ω → M →ₗ[k] M} {m'R : Ω → M' →ₗ[k] M'}
    {sL sR : Ω → S →ₗ[k] S} (hS : IsMRBBimodule wt P P' sL sR) (f : RightMRBHom R mR m'R) :
    RightMRBHom R' (tensorBimodRightOp mR hS) (tensorBimodRightOp m'R hS) where
  toFun x := ⟨MRBTensor.map f (LeftMRBHom.id R sL) x.toMRBTensor⟩
  map_add' x y := by exact TensorBimodRight.ext (map_add _ x.toMRBTensor y.toMRBTensor)
  map_smul' r' x := by
    exact TensorBimodRight.ext (DFunLike.congr_fun
      (MRBTensor.hom_ext (ψ₁ := (MRBTensor.map f (LeftMRBHom.id R sL)).comp
          (TensorBimodRight.smulEnd (mR := mR) (hS := hS) r'))
        (ψ₂ := (TensorBimodRight.smulEnd (mR := m'R) (hS := hS) r').comp
          (MRBTensor.map f (LeftMRBHom.id R sL))) fun m s ↦ by simp) x.toMRBTensor)
  map_op' ω x := by
    exact TensorBimodRight.ext (DFunLike.congr_fun
      (MRBTensor.hom_ext (ψ₁ := (MRBTensor.map f (LeftMRBHom.id R sL)).comp
          (tensorBimodRightOpEnd mR hS ω))
        (ψ₂ := (tensorBimodRightOpEnd m'R hS ω).comp
          (MRBTensor.map f (LeftMRBHom.id R sL))) fun m s ↦ by simp) x.toMRBTensor)
@[simp, grind =] theorem TensorBimodRight.mapDomain_tmul {mR : Ω → M →ₗ[k] M}
    {m'R : Ω → M' →ₗ[k] M'} {sL sR : Ω → S →ₗ[k] S} (hS : IsMRBBimodule wt P P' sL sR)
    (f : RightMRBHom R mR m'R) (m : M) (s : S) :
    TensorBimodRight.mapDomain hS f (TensorBimodRight.tmul m s) = TensorBimodRight.tmul (f m) s :=
  TensorBimodRight.ext (MRBTensor.map_tmul _ _ m s)
@[simp, grind =] theorem TensorBimodRight.mapDomain_id {mR : Ω → M →ₗ[k] M}
    {sL sR : Ω → S →ₗ[k] S} (hS : IsMRBBimodule wt P P' sL sR) :
    TensorBimodRight.mapDomain hS (RightMRBHom.id R mR) =
      RightMRBHom.id R' (tensorBimodRightOp mR hS) :=
  RightMRBHom.ext fun x ↦ TensorBimodRight.ext <| by
    change MRBTensor.map (RightMRBHom.id R mR) (LeftMRBHom.id R sL) x.toMRBTensor = x.toMRBTensor
    rw [MRBTensor.map_id, AddMonoidHom.id_apply]
@[simp, grind =] theorem TensorBimodRight.mapDomain_comp {mR : Ω → M →ₗ[k] M}
    {m'R : Ω → M' →ₗ[k] M'} {m''R : Ω → M'' →ₗ[k] M''}
    {sL sR : Ω → S →ₗ[k] S} (hS : IsMRBBimodule wt P P' sL sR)
    (f₂ : RightMRBHom R m'R m''R) (f₁ : RightMRBHom R mR m'R) :
    TensorBimodRight.mapDomain hS (f₂.comp f₁) =
      (TensorBimodRight.mapDomain hS f₂).comp (TensorBimodRight.mapDomain hS f₁) :=
  RightMRBHom.ext fun x ↦ TensorBimodRight.ext <| by
    change MRBTensor.map (f₂.comp f₁) (LeftMRBHom.id R sL) x.toMRBTensor = _
    nth_rw 1 [← LeftMRBHom.id_comp (LeftMRBHom.id R sL)]; rw [MRBTensor.map_comp]; rfl
@[simp, grind =] theorem TensorBimodRight.mapDomain_add {mR : Ω → M →ₗ[k] M}
    {m'R : Ω → M' →ₗ[k] M'} {sL sR : Ω → S →ₗ[k] S} (hS : IsMRBBimodule wt P P' sL sR)
    (f₁ f₂ : RightMRBHom R mR m'R) : TensorBimodRight.mapDomain hS (f₁ + f₂) =
      TensorBimodRight.mapDomain hS f₁ + TensorBimodRight.mapDomain hS f₂ :=
  RightMRBHom.ext fun x ↦ TensorBimodRight.ext <| by
    change MRBTensor.map (f₁ + f₂) (LeftMRBHom.id R sL) x.toMRBTensor = _
    rw [MRBTensor.map_add_left]; rfl
end TensorBimodRightSection

section BimodTensorFunctors
universe v u₁ u₂ u₃ u₄
variable {k : Type u₁} [CommRing k] {Ω : Type u₂} {R : Type u₃} {R' : Type u₄}
  [Ring R] [Algebra k R] [Ring R'] [Algebra k R'] {wt : Ω → k}
/-- Covariant additive functor $- \otimes_{(R, P_\Omega)} S : \mathbf{Mod}_{(R, P_\Omega)} \to
\mathbf{Mod}_{(R', P'_\Omega)}$ induced by an $(R, P_\Omega)$-$(R', P'_\Omega)$-bimodule $S$ in
universe `v`. -/
def tensorBimodRightFunctor {S : Type v} [AddCommGroup S] [Module k S] [Module R S] [Module R'ᵐᵒᵖ S]
    [IsScalarTower k R S] [IsScalarTower k R'ᵐᵒᵖ S] [SMulCommClass R R'ᵐᵒᵖ S]
    {P : Ω → R →ₗ[k] R} {P' : Ω → R' →ₗ[k] R'}
    {sL sR : Ω → S →ₗ[k] S} (hS : IsMRBBimodule wt P P' sL sR) :
    RightMRBModCat.{v} k wt P ⥤ RightMRBModCat.{v} k wt P' where
  obj X :=
    RightMRBModCat.of (tensorBimodRightOp X.op hS) (hS.isRightMRBModule_tensorBimodRight X.op)
  map f := TensorBimodRight.mapDomain hS f
  map_id _ := by exact TensorBimodRight.mapDomain_id hS
  map_comp f g := by exact TensorBimodRight.mapDomain_comp hS g f
instance instAdditive_tensorBimodRightFunctor {S : Type v} [AddCommGroup S] [Module k S]
    [Module R S] [Module R'ᵐᵒᵖ S]
    [IsScalarTower k R S] [IsScalarTower k R'ᵐᵒᵖ S] [SMulCommClass R R'ᵐᵒᵖ S]
    {P : Ω → R →ₗ[k] R} {P' : Ω → R' →ₗ[k] R'}
    {sL sR : Ω → S →ₗ[k] S} (hS : IsMRBBimodule wt P P' sL sR) :
    (tensorBimodRightFunctor.{v} hS).Additive where
  map_add := by intro _ _ f g; exact TensorBimodRight.mapDomain_add hS f g
end BimodTensorFunctors

/-! ### Tensor–$\mathrm{Hom}$ isomorphism and categorical adjunction -/

section TensorHomAdjunction

section LinearEquiv
variable {k Ω R R' M M' S T T' : Type*}
  [CommRing k] [Ring R] [Algebra k R] [Ring R'] [Algebra k R']
  [AddCommGroup M] [Module k M] [Module Rᵐᵒᵖ M] [AddCommGroup M'] [Module k M'] [Module Rᵐᵒᵖ M']
  [AddCommGroup S] [Module k S] [Module R S] [Module R'ᵐᵒᵖ S]
  [IsScalarTower k R S] [IsScalarTower k R'ᵐᵒᵖ S] [SMulCommClass R R'ᵐᵒᵖ S]
  [AddCommGroup T] [Module k T] [Module R'ᵐᵒᵖ T] [IsScalarTower k R'ᵐᵒᵖ T]
  [AddCommGroup T'] [Module k T'] [Module R'ᵐᵒᵖ T'] [IsScalarTower k R'ᵐᵒᵖ T']
  {wt : Ω → k} {P : Ω → R →ₗ[k] R} {P' : Ω → R' →ₗ[k] R'}
  {mR : Ω → M →ₗ[k] M} {m'R : Ω → M' →ₗ[k] M'}
  {sL sR : Ω → S →ₗ[k] S} {tR : Ω → T →ₗ[k] T} {t'R : Ω → T' →ₗ[k] T'}
/-- Currying morphism $\theta(f)(m)(s) = f(m \otimes s)$ from $\mathrm{Hom}_{(R', P'_\Omega)}(M
\otimes_{(R, P_\Omega)} S, T)$ to $\mathrm{Hom}_{(R, P_\Omega)}(M, \mathrm{Hom}_{(R',
P'_\Omega)}(S, T))$. -/
def mrbTensorHomCurry (hS : IsMRBBimodule wt P P' sL sR)
    (f : RightMRBHom R' (tensorBimodRightOp mR hS) tR) :
    RightMRBHom R mR (homDomainRightOp hS tR) where
  toFun m :=
    ⟨{ toFun := fun s ↦ f (TensorBimodRight.tmul m s)
       map_add' := fun s₁ s₂ ↦ by rw [TensorBimodRight.tmul_add, map_add]
       map_smul' := fun r' s ↦ by
         simp only [RingHom.id_apply, ← TensorBimodRight.smul_tmul, map_smul]
       map_op' := fun ω s ↦ by rw [← tensorBimodRightOp_tmul, f.map_op] }⟩
  map_add' m₁ m₂ := by
    exact RightHomDomainRight.ext fun s ↦ by
      change f (TensorBimodRight.tmul (m₁ + m₂) s) =
        f (TensorBimodRight.tmul m₁ s) + f (TensorBimodRight.tmul m₂ s)
      rw [TensorBimodRight.add_tmul, map_add]
  map_smul' r m := by
    simp only [RingHom.id_apply]
    exact RightHomDomainRight.ext fun s ↦ by
      change f (TensorBimodRight.tmul (r • m) s) = f (TensorBimodRight.tmul m (r.unop • s))
      rw [← MulOpposite.op_unop r, TensorBimodRight.smul_ring_tmul, MulOpposite.unop_op]
  map_op' ω m := by
    exact RightHomDomainRight.ext fun s ↦ by
      change f (TensorBimodRight.tmul (mR ω m) s) = f (TensorBimodRight.tmul m (sL ω s))
      rw [TensorBimodRight.op_ring_tmul]
/-- Underlying additive evaluation lift $M \otimes_{(R, P_\Omega)} S \to+ T$ for uncurrying. -/
def mrbTensorHomEvalLift (hS : IsMRBBimodule wt P P' sL sR)
    (g : RightMRBHom R mR (homDomainRightOp hS tR)) : MRBTensor R mR sL →+ T :=
  MRBTensor.lift (fun p : M × S ↦ g p.1 p.2)
    ⟨fun m₁ m₂ s ↦ by dsimp only; rw [map_add, RightHomDomainRight.add_apply],
     fun m s₁ s₂ ↦ by exact map_add (g m) s₁ s₂,
     fun m s r ↦ by
       dsimp only; rw [map_smul, RightHomDomainRight.smul_apply, MulOpposite.unop_op],
     fun ω m s ↦ by dsimp only; rw [g.map_op, homDomainRightOp_apply]⟩
@[simp] lemma mrbTensorHomEvalLift_tmul (hS : IsMRBBimodule wt P P' sL sR)
    (g : RightMRBHom R mR (homDomainRightOp hS tR)) (m : M) (s : S) :
    mrbTensorHomEvalLift hS g (MRBTensor.tmul R mR sL m s) = g m s := MRBTensor.lift_tmul _ _ m s
/-- Uncurrying morphism $\theta'(g)(m \otimes s) = g(m)(s)$ from $\mathrm{Hom}_{(R, P_\Omega)}(M,
\mathrm{Hom}_{(R', P'_\Omega)}(S, T))$ to $\mathrm{Hom}_{(R', P'_\Omega)}(M \otimes_{(R,
P_\Omega)} S, T)$. -/
def mrbTensorHomUncurry (hS : IsMRBBimodule wt P P' sL sR)
    (g : RightMRBHom R mR (homDomainRightOp hS tR)) :
    RightMRBHom R' (tensorBimodRightOp mR hS) tR where
  toFun x := mrbTensorHomEvalLift hS g x.toMRBTensor
  map_add' x y := by exact map_add (mrbTensorHomEvalLift hS g) x.toMRBTensor y.toMRBTensor
  map_smul' r' x := by
    exact DFunLike.congr_fun
      (MRBTensor.hom_ext (ψ₁ := (mrbTensorHomEvalLift hS g).comp
          (TensorBimodRight.smulEnd (mR := mR) (hS := hS) r'))
        (ψ₂ := (DistribSMul.toAddMonoidHom T r').comp (mrbTensorHomEvalLift hS g))
        fun m s ↦ by simp) x.toMRBTensor
  map_op' ω x := by
    exact DFunLike.congr_fun
      (MRBTensor.hom_ext (ψ₁ := (mrbTensorHomEvalLift hS g).comp
          (tensorBimodRightOpEnd mR hS ω))
        (ψ₂ := (tR ω).toAddMonoidHom.comp (mrbTensorHomEvalLift hS g))
        fun m s ↦ by
          simp only [AddMonoidHom.comp_apply, tensorBimodRightOpEnd_tmul,
            mrbTensorHomEvalLift_tmul, LinearMap.toAddMonoidHom_coe]
          exact (g m).toRightMRBHom.map_op ω s) x.toMRBTensor
/-- Tensor–$\mathrm{Hom}$ $k$-linear isomorphism $\mathrm{Hom}_{(R', P'_\Omega)}(M \otimes_{(R,
P_\Omega)} S, T) \simeq_k \mathrm{Hom}_{(R, P_\Omega)}(M, \mathrm{Hom}_{(R', P'_\Omega)}(S, T))$
for a right $(R, P_\Omega)$-module $M$, an $(R, P_\Omega)$-$(R', P'_\Omega)$-bimodule $S$, and a
right $(R', P'_\Omega)$-module $T$. -/
def mrbTensorHomLinearEquiv (hS : IsMRBBimodule wt P P' sL sR) :
    RightMRBHom R' (tensorBimodRightOp mR hS) tR ≃ₗ[k]
      RightMRBHom R mR (homDomainRightOp hS tR) where
  toFun := mrbTensorHomCurry hS
  map_add' _ _ := RightMRBHom.ext fun _ ↦ RightHomDomainRight.ext fun _ ↦ rfl
  map_smul' _ _ := RightMRBHom.ext fun _ ↦ RightHomDomainRight.ext fun _ ↦ rfl
  invFun := mrbTensorHomUncurry hS
  left_inv f := RightMRBHom.ext fun x ↦ by
    induction x using TensorBimodRight.induction_on with
    | zero => simp only [map_zero]
    | tmul m s => exact mrbTensorHomEvalLift_tmul hS (mrbTensorHomCurry hS f) m s
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  right_inv g := RightMRBHom.ext fun m ↦
    RightHomDomainRight.ext fun s ↦ mrbTensorHomEvalLift_tmul hS g m s
@[simp, grind =] theorem mrbTensorHomLinearEquiv_apply (hS : IsMRBBimodule wt P P' sL sR)
    (f : RightMRBHom R' (tensorBimodRightOp mR hS) tR) (m : M) (s : S) :
    mrbTensorHomLinearEquiv hS f m s = f (TensorBimodRight.tmul m s) := rfl
@[simp, grind =] theorem mrbTensorHomLinearEquiv_symm_tmul (hS : IsMRBBimodule wt P P' sL sR)
    (g : RightMRBHom R mR (homDomainRightOp hS tR)) (m : M) (s : S) :
    (mrbTensorHomLinearEquiv hS).symm g (TensorBimodRight.tmul m s) = g m s :=
  mrbTensorHomEvalLift_tmul hS g m s
theorem mrbTensorHomLinearEquiv_naturality_left (hS : IsMRBBimodule wt P P' sL sR)
    (f : RightMRBHom R m'R mR) (φ : RightMRBHom R' (tensorBimodRightOp mR hS) tR) :
    mrbTensorHomLinearEquiv hS (φ.comp (TensorBimodRight.mapDomain hS f)) =
      (mrbTensorHomLinearEquiv hS φ).comp f :=
  RightMRBHom.ext fun m' ↦ RightHomDomainRight.ext fun s ↦ by
    simp only [mrbTensorHomLinearEquiv_apply, RightMRBHom.comp_apply,
      TensorBimodRight.mapDomain_tmul]
theorem mrbTensorHomLinearEquiv_naturality_right (hS : IsMRBBimodule wt P P' sL sR)
    (g : RightMRBHom R' tR t'R) (φ : RightMRBHom R' (tensorBimodRightOp mR hS) tR) :
    mrbTensorHomLinearEquiv hS (g.comp φ) =
      (RightHomDomainRight.mapCodomain hS g).comp (mrbTensorHomLinearEquiv hS φ) :=
  RightMRBHom.ext fun _ ↦ RightHomDomainRight.ext fun _ ↦ rfl
theorem mrbTensorHomLinearEquiv_naturality_left_symm (hS : IsMRBBimodule wt P P' sL sR)
    (f : RightMRBHom R m'R mR) (ψ : RightMRBHom R mR (homDomainRightOp hS tR)) :
    (mrbTensorHomLinearEquiv hS).symm (ψ.comp f) =
      ((mrbTensorHomLinearEquiv hS).symm ψ).comp (TensorBimodRight.mapDomain hS f) := by
  apply (mrbTensorHomLinearEquiv hS).injective
  rw [LinearEquiv.apply_symm_apply, mrbTensorHomLinearEquiv_naturality_left,
    LinearEquiv.apply_symm_apply]
theorem mrbTensorHomLinearEquiv_naturality_right_symm (hS : IsMRBBimodule wt P P' sL sR)
    (g : RightMRBHom R' tR t'R) (ψ : RightMRBHom R mR (homDomainRightOp hS tR)) :
    (mrbTensorHomLinearEquiv hS).symm ((RightHomDomainRight.mapCodomain hS g).comp ψ) =
      g.comp ((mrbTensorHomLinearEquiv hS).symm ψ) := by
  apply (mrbTensorHomLinearEquiv hS).injective
  rw [LinearEquiv.apply_symm_apply, mrbTensorHomLinearEquiv_naturality_right,
    LinearEquiv.apply_symm_apply]
end LinearEquiv

section CategoricalAdjunction
universe v u₁ u₂ u₃ u₄
variable {k : Type u₁} [CommRing k] {Ω : Type u₂} {R : Type u₃} {R' : Type u₄}
  [Ring R] [Algebra k R] [Ring R'] [Algebra k R']
  {S : Type v} [AddCommGroup S] [Module k S] [Module R S] [Module R'ᵐᵒᵖ S]
  [IsScalarTower k R S] [IsScalarTower k R'ᵐᵒᵖ S] [SMulCommClass R R'ᵐᵒᵖ S]
  {wt : Ω → k} {P : Ω → R →ₗ[k] R} {P' : Ω → R' →ₗ[k] R'} {sL sR : Ω → S →ₗ[k] S}
/-- Categorical tensor–$\mathrm{Hom}$ adjunction $(- \otimes_{(R, P_\Omega)} S) \dashv
\mathrm{Hom}_{(R', P'_\Omega)}(S, -)$ between $\mathbf{Mod}_{(R, P_\Omega)}$ and
$\mathbf{Mod}_{(R', P'_\Omega)}$. -/
def mrbTensorHomAdjunction (hS : IsMRBBimodule wt P P' sL sR) :
    tensorBimodRightFunctor.{v} hS ⊣ rightHomDomainRightFunctor.{v} hS :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦ (mrbTensorHomLinearEquiv (mR := X.op) (tR := Y.op) hS).toEquiv
      homEquiv_naturality_left_symm := fun f g ↦
        mrbTensorHomLinearEquiv_naturality_left_symm hS f g
      homEquiv_naturality_right := fun f g ↦
        mrbTensorHomLinearEquiv_naturality_right hS g f }
@[simp, grind =] theorem mrbTensorHomAdjunction_homEquiv_apply (hS : IsMRBBimodule wt P P' sL sR)
    (X : RightMRBModCat.{v} k wt P) (Y : RightMRBModCat.{v} k wt P')
    (f : (tensorBimodRightFunctor.{v} hS).obj X ⟶ Y) :
    (mrbTensorHomAdjunction.{v} hS).homEquiv X Y f =
      mrbTensorHomLinearEquiv (mR := X.op) (tR := Y.op) hS f := by
  change (Adjunction.mkOfHomEquiv _).homEquiv X Y f = _
  rw [Adjunction.mkOfHomEquiv_homEquiv]; rfl
@[simp, grind =] theorem mrbTensorHomAdjunction_homEquiv_symm_apply
    (hS : IsMRBBimodule wt P P' sL sR) (X : RightMRBModCat.{v} k wt P)
    (Y : RightMRBModCat.{v} k wt P') (g : X ⟶ (rightHomDomainRightFunctor.{v} hS).obj Y) :
    ((mrbTensorHomAdjunction.{v} hS).homEquiv X Y).symm g =
      (mrbTensorHomLinearEquiv (mR := X.op) (tR := Y.op) hS).symm g := by
  change ((Adjunction.mkOfHomEquiv _).homEquiv X Y).symm g = _
  rw [Adjunction.mkOfHomEquiv_homEquiv]; rfl
theorem mrbTensorHomAdjunction_unit_app_apply (hS : IsMRBBimodule wt P P' sL sR)
    (X : RightMRBModCat.{v} k wt P) (m : X) (s : S) :
    RightHomDomainRight.toRightMRBHom (((mrbTensorHomAdjunction.{v} hS).unit.app X) m) s =
      TensorBimodRight.tmul m s := by
  rw [← Adjunction.homEquiv_id, mrbTensorHomAdjunction_homEquiv_apply]; rfl
@[grind =] theorem mrbTensorHomAdjunction_counit_app_tmul (hS : IsMRBBimodule wt P P' sL sR)
    (Y : RightMRBModCat.{v} k wt P') (φ : RightHomDomainRight R R' sL sR Y.op hS) (s : S) :
    ((mrbTensorHomAdjunction.{v} hS).counit.app Y) (TensorBimodRight.tmul φ s) = φ s := by
  rw [← Adjunction.homEquiv_symm_id, mrbTensorHomAdjunction_homEquiv_symm_apply]
  exact mrbTensorHomLinearEquiv_symm_tmul hS (RightMRBHom.id R _) φ s
end CategoricalAdjunction
end TensorHomAdjunction

/-! ### Non-commutative multi-operator intended-domain benchmarks -/

section TensorBenchmarks
/-- Instantiation of the left bimodule-tensor construction on the non-commutative multi-operator
bimodule `isMRBBimodule_benchmark` over $M_2(\mathbb{Z})[\varepsilon]$. -/
theorem isLeftMRBModule_benchmark_tensorBimodLeft : IsLeftMRBModule (0 : Bool → ℤ) benchmarkBimodOpL
      (tensorBimodLeftOp isMRBBimodule_benchmark benchmarkBimodOpL) :=
  isMRBBimodule_benchmark.isLeftMRBModule_tensorBimodLeft benchmarkBimodOpL
/-- Instantiation of the right bimodule-tensor construction on the non-commutative multi-operator
bimodule `isMRBBimodule_benchmark` over $M_2(\mathbb{Z})[\varepsilon]$. -/
theorem isRightMRBModule_benchmark_tensorBimodRight :
    IsRightMRBModule (0 : Bool → ℤ) benchmarkBimodOpL
      (tensorBimodRightOp benchmarkBimodOpR isMRBBimodule_benchmark) :=
  isMRBBimodule_benchmark.isRightMRBModule_tensorBimodRight benchmarkBimodOpR
/-- Instantiation of the tensor–$\mathrm{Hom}$ $\mathbb{Z}$-linear isomorphism on
`isMRBBimodule_benchmark` over $M_2(\mathbb{Z})[\varepsilon]$. -/
def benchmarkTensorHomLinearEquiv : RightMRBHom (DualNumber (Matrix (Fin 2) (Fin 2) ℤ))
        (tensorBimodRightOp benchmarkBimodOpR isMRBBimodule_benchmark) benchmarkBimodOpR ≃ₗ[ℤ]
      RightMRBHom (DualNumber (Matrix (Fin 2) (Fin 2) ℤ))
        benchmarkBimodOpR (homDomainRightOp isMRBBimodule_benchmark benchmarkBimodOpR) :=
  mrbTensorHomLinearEquiv isMRBBimodule_benchmark
/-- Instantiation of the categorical tensor–$\mathrm{Hom}$ adjunction on `isMRBBimodule_benchmark`
over $M_2(\mathbb{Z})[\varepsilon]$. -/
def benchmarkTensorHomAdjunction : tensorBimodRightFunctor.{0} isMRBBimodule_benchmark ⊣
      rightHomDomainRightFunctor.{0} isMRBBimodule_benchmark :=
  mrbTensorHomAdjunction isMRBBimodule_benchmark
/-- On `isMRBBimodule_benchmark`, tensoring `homDomainRightOp` with `isMRBBimodule_benchmark`
yields distinct non-zero induced right operators `false` and `true`, witnessed via the counit of
`mrbTensorHomLinearEquiv`. -/
theorem tensorBimodRightOp_benchmark_hom_false_ne_true :
    tensorBimodRightOp (homDomainRightOp isMRBBimodule_benchmark benchmarkBimodOpR)
        isMRBBimodule_benchmark false ≠
      tensorBimodRightOp (homDomainRightOp isMRBBimodule_benchmark benchmarkBimodOpR)
        isMRBBimodule_benchmark true := by
  intro h
  apply benchmarkBimodOpR_false_ne_true
  refine LinearMap.ext fun x ↦ ?_
  let D := DualNumber (Matrix (Fin 2) (Fin 2) ℤ)
  let counit :=
    (mrbTensorHomLinearEquiv (mR := homDomainRightOp isMRBBimodule_benchmark benchmarkBimodOpR)
        (tR := benchmarkBimodOpR) isMRBBimodule_benchmark).symm
      (RightMRBHom.id D (homDomainRightOp isMRBBimodule_benchmark benchmarkBimodOpR))
  let idHom : RightHomDomainRight D D
      benchmarkBimodOpL benchmarkBimodOpR benchmarkBimodOpR isMRBBimodule_benchmark :=
    ⟨RightMRBHom.id D benchmarkBimodOpR⟩
  have hx := congr_arg (fun q ↦ counit (q (TensorBimodRight.tmul idHom x))) h
  simpa only [counit, idHom, tensorBimodRightOp_tmul, mrbTensorHomLinearEquiv_symm_tmul,
    RightMRBHom.id_apply, RightHomDomainRight.mk_apply] using hx
/-- `benchmarkOp1` equips the non-commutative $\mathbb{Z}$-algebra $M_2(\mathbb{Z}) \times
M_2(\mathbb{Z})$ with a multiple Rota–Baxter bimodule structure over itself of non-zero pair
weight `(benchmarkWeight1, benchmarkWeight1)`. -/
theorem isMRBBimodule_benchmarkOp1 :
    IsMRBBimodule benchmarkWeight1 benchmarkOp1 benchmarkOp1 benchmarkOp1 benchmarkOp1 where
  left := isMultipleRotaBaxterAlgebra_benchmarkOp1.isLeftMRBModule_self
  right α β x m := by
    cases α <;> cases β <;>
      · apply Prod.ext
        · ext i j
          simp only [benchmarkOp1_false_apply, benchmarkOp1_true_apply, benchmarkWeight1_false,
            benchmarkWeight1_true, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
            Prod.fst_mul, Prod.fst_add, Prod.smul_fst, smul_mul_assoc, mul_smul_comm, smul_smul,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        · simp
  rightOp_smul_left ω r m := by
    cases ω <;>
      · apply Prod.ext
        · simp only [benchmarkOp1_false_apply, benchmarkOp1_true_apply, smul_eq_mul, Prod.fst_mul,
            mul_smul_comm]
        · simp [smul_eq_mul]
  leftOp_smul_right ω r' m := by
    cases ω <;>
      · apply Prod.ext
        · simp only [benchmarkOp1_false_apply, benchmarkOp1_true_apply,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Prod.fst_mul, smul_mul_assoc]
        · simp [MulOpposite.smul_eq_mul_unop]
  op_comm α β m := by
    by_cases h : α = β
    · subst h; rfl
    · cases α <;> cases β <;>
        first
        | contradiction
        | (apply Prod.ext
           · ext i j
             simp only [benchmarkOp1_false_apply, benchmarkOp1_true_apply, smul_smul,
               Matrix.smul_apply, smul_eq_mul]
             ring
           · simp)
/-- On `isMRBBimodule_benchmarkOp1` (non-zero weights $1 \neq 2$ over $M_2(\mathbb{Z}) \times
M_2(\mathbb{Z})$), the induced operators `false` and `true` of `tensorBimodRightOp` are distinct
and non-zero. -/
theorem tensorBimodRightOp_benchmarkOp1_false_ne_true :
    tensorBimodRightOp benchmarkOp1 isMRBBimodule_benchmarkOp1 false ≠
      tensorBimodRightOp benchmarkOp1 isMRBBimodule_benchmarkOp1 true := by
  intro h
  let A := Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ
  let μ : A × A → A := fun p ↦ p.1 * p.2
  have hμ : IsMRBBilinear A benchmarkOp1 benchmarkOp1 μ :=
    ⟨fun m₁ m₂ n ↦ add_mul m₁ m₂ n, fun m n₁ n₂ ↦ mul_add m n₁ n₂,
     fun m n r ↦ by
       dsimp only [μ]
       rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul, mul_assoc],
     fun ω m n ↦ by
       dsimp only [μ]
       cases ω <;>
         · apply Prod.ext
           · rw [Prod.fst_mul, Prod.fst_mul]
             simp only [benchmarkOp1_false_apply, benchmarkOp1_true_apply, smul_mul_assoc,
               mul_smul_comm]
           · rw [Prod.snd_mul, Prod.snd_mul]
             simp only [benchmarkOp1_false_apply, benchmarkOp1_true_apply, zero_mul, mul_zero]⟩
  let u : TensorBimodRight A A benchmarkOp1 benchmarkOp1 benchmarkOp1 isMRBBimodule_benchmarkOp1 :=
    TensorBimodRight.tmul 1 1
  have hu := congr_arg (fun q ↦ MRBTensor.lift μ hμ (q u).toMRBTensor) h
  dsimp only [u] at hu
  rw [tensorBimodRightOp_tmul, tensorBimodRightOp_tmul, TensorBimodRight.toMRBTensor_tmul,
    TensorBimodRight.toMRBTensor_tmul, MRBTensor.lift_tmul, MRBTensor.lift_tmul] at hu
  have h00 := congr_arg (fun z : A ↦ z.1 0 0) hu
  simp only [μ, one_mul, benchmarkOp1_false_apply, benchmarkOp1_true_apply, Prod.fst_one,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  omega
end TensorBenchmarks
end Papers.arxiv_2504_16643
end
