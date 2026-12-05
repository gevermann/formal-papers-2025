module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdenacer Makhlouf, Andrés
   Pérez-Rodríguez, "On formal deformations and degenerations of evolution algebras",
   arXiv:2512.07002, https://arxiv.org/abs/2512.07002v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07002.CohomologyDefs
public import Mathlib.Algebra.DualNumber

/-!
# Infinitesimal Deformations of Evolution Algebras over $V \otimes_R R[t]/(t^2)$

Carriers and equivalence theory for infinitesimal evolution deformations (Definition 3.5) of
Makhlouf and Pérez-Rodríguez (`arXiv:2512.07002`) formalized under standard Lean axioms:

- **Dual-number extension**: `DualExt` ($A[\varepsilon]$), `tensorDualNumberEquiv`
  ($R[\varepsilon] \otimes_R A \simeq_{R[\varepsilon]} A[\varepsilon]$), `dualExtAut`
  ($\mathrm{Id} + \varepsilon \varphi$), and `dualExt_linearMap_eq_dualExtAut`.
- **Infinitesimal deformations**: `InfinitesimalDeformation` ($\mathrm{InfDef}(\mathcal{E})$),
  `InfinitesimalDeformedAlgebra` ($A[\varepsilon]$ as an evolution $R[\varepsilon]$-algebra),
  `isEvolutionAlgebra_infinitesimalDeformedAlgebra`, `infDefEquivCocycle`
  ($\mathrm{InfDef}(\mathcal{E}) \simeq \mathcal{Z}^2(V)$), `InfDefEquivVia.mulDual_eq`,
  `InfDefEquiv`, `infDefEquiv_iff_sub_mem_coboundary`, `InfDefQuot`, and `IsTrivialInfDef`.

## Main declarations

- `Papers.arxiv_2512_07002.DualExt`,
  `Papers.arxiv_2512_07002.tensorDualNumberEquiv`,
  `Papers.arxiv_2512_07002.dualExtAut`,
  `Papers.arxiv_2512_07002.dualExt_linearMap_eq_dualExtAut`
- `Papers.arxiv_2512_07002.InfinitesimalDeformation`,
  `Papers.arxiv_2512_07002.InfinitesimalDeformedAlgebra`,
  `Papers.arxiv_2512_07002.isEvolutionAlgebra_infinitesimalDeformedAlgebra`,
  `Papers.arxiv_2512_07002.infDefEquivCocycle`,
  `Papers.arxiv_2512_07002.InfDefEquivVia.mulDual_eq`,
  `Papers.arxiv_2512_07002.infDefEquiv_iff_sub_mem_coboundary`,
  `Papers.arxiv_2512_07002.InfDefQuot`,
  `Papers.arxiv_2512_07002.IsTrivialInfDef`

## Source correspondence

- `deformation_evolution.tex` (`arXiv:2512.07002`):
  - Remark 3.2(4) & Definition 3.5 (lines 290, 313–315): `DualExt`, `tensorDualNumberEquiv`,
    `InfinitesimalDeformation`, `InfinitesimalDeformedAlgebra`,
    `isEvolutionAlgebra_infinitesimalDeformedAlgebra`, `InfDefQuot`, `IsTrivialInfDef`.
-/

public section

namespace Papers.arxiv_2512_07002

open EvolutionAlgebra
open scoped TensorProduct

/-- The dual-number extension module $A[\varepsilon] = A \oplus \varepsilon A$
($\varepsilon^2 = 0$), modeling $A \otimes_R R[t]/(t^2)$. -/
@[ext]
structure DualExt (R A : Type*) where
  /-- Constant part $u_0 \in A$. -/
  fst : A
  /-- First-order part $u_1 \in A$ (coefficient of $\varepsilon$). -/
  snd : A

section DualExtAddGroup

variable {R A : Type*} [AddCommGroup A]

/-- Zero element of `DualExt R A`. -/
instance instZeroDualExt : Zero (DualExt R A) := ⟨⟨0, 0⟩⟩
/-- Addition on `DualExt R A`. -/
instance instAddDualExt : Add (DualExt R A) :=
  ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
/-- Negation on `DualExt R A`. -/
instance instNegDualExt : Neg (DualExt R A) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
/-- Subtraction on `DualExt R A`. -/
instance instSubDualExt : Sub (DualExt R A) :=
  ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

@[simp] theorem DualExt.zero_fst : (0 : DualExt R A).fst = 0 := rfl
@[simp] theorem DualExt.zero_snd : (0 : DualExt R A).snd = 0 := rfl
@[simp] theorem DualExt.add_fst (x y : DualExt R A) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem DualExt.add_snd (x y : DualExt R A) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem DualExt.neg_fst (x : DualExt R A) : (-x).fst = -x.fst := rfl
@[simp] theorem DualExt.neg_snd (x : DualExt R A) : (-x).snd = -x.snd := rfl
@[simp] theorem DualExt.sub_fst (x y : DualExt R A) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem DualExt.sub_snd (x y : DualExt R A) : (x - y).snd = x.snd - y.snd := rfl

/-- Additive commutative group structure on `DualExt R A`. -/
instance instAddCommGroupDualExt : AddCommGroup (DualExt R A) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul n a := ⟨n • a.fst, n • a.snd⟩
  nsmul_zero a := by ext <;> exact zero_smul ℕ _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  zsmul n a := ⟨n • a.fst, n • a.snd⟩
  zsmul_zero' a := by ext <;> exact zero_smul ℤ _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _

end DualExtAddGroup

section DualExtModule

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- $R$-module structure on `DualExt R A`. -/
instance instModuleBaseDualExt : Module R (DualExt R A) where
  smul r x := ⟨r • x.fst, r • x.snd⟩
  one_smul x := by ext <;> exact one_smul R _
  mul_smul r s x := by ext <;> exact mul_smul r s _
  smul_zero r := by ext <;> exact smul_zero r
  smul_add r x y := by ext <;> exact smul_add r _ _
  add_smul r s x := by ext <;> exact add_smul r s _
  zero_smul x := by ext <;> exact zero_smul R _

@[simp] theorem DualExt.base_smul_fst (r : R) (x : DualExt R A) :
    (r • x).fst = r • x.fst := rfl

@[simp] theorem DualExt.base_smul_snd (r : R) (x : DualExt R A) :
    (r • x).snd = r • x.snd := rfl

/-- `DualNumber R`-scalar action on `DualExt R A`. -/
instance instSMulDualNumberDualExt : SMul (DualNumber R) (DualExt R A) where
  smul d x := ⟨d.fst • x.fst, d.fst • x.snd + d.snd • x.fst⟩

@[simp] theorem DualExt.smul_fst (d : DualNumber R) (x : DualExt R A) :
    (d • x).fst = d.fst • x.fst := rfl

@[simp] theorem DualExt.smul_snd (d : DualNumber R) (x : DualExt R A) :
    (d • x).snd = d.fst • x.snd + d.snd • x.fst := rfl

/-- `DualNumber R`-module structure $(r_0 + r_1 \varepsilon)(u_0 + u_1 \varepsilon) =
r_0 u_0 + (r_0 u_1 + r_1 u_0) \varepsilon$ on `DualExt R A`. -/
instance instModuleDualNumberDualExt : Module (DualNumber R) (DualExt R A) where
  smul := (· • ·)
  one_smul x := by ext <;> simp
  mul_smul d₁ d₂ x := by
    ext
    · simp [mul_smul]
    · simp only [DualExt.smul_snd, DualExt.smul_fst, TrivSqZeroExt.fst_mul,
        TrivSqZeroExt.snd_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        smul_add, add_smul, mul_smul, smul_eq_mul]
      abel
  smul_zero d := by ext <;> simp
  smul_add d x y := by
    ext
    · simp
    · simp only [DualExt.add_fst, DualExt.add_snd, DualExt.smul_snd, smul_add]
      abel
  add_smul d₁ d₂ x := by
    ext
    · simp [add_smul]
    · simp only [DualExt.smul_snd, DualExt.add_snd, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.snd_add, add_smul]
      abel
  zero_smul x := by ext <;> simp

variable (R A) in
/-- Constant inclusion $A \hookrightarrow A[\varepsilon]$. -/
def DualExt.inl :
    A →ₗ[R] DualExt R A where
  toFun u := ⟨u, 0⟩
  map_add' u v := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] theorem DualExt.inl_fst (u : A) : (DualExt.inl R A u).fst = u := by
  simp [DualExt.inl]
@[simp] theorem DualExt.inl_snd (u : A) : (DualExt.inl R A u).snd = 0 := by
  simp [DualExt.inl]

private def tensorDualNumberToFun :
    (DualNumber R ⊗[R] A) →ₗ[R] DualExt R A :=
  TensorProduct.lift
    { toFun := fun d ↦
        { toFun := fun u ↦ ⟨d.fst • u, d.snd • u⟩
          map_add' := fun u v ↦ by ext <;> simp [smul_add]
          map_smul' := fun r u ↦ by
            ext <;> exact smul_comm _ r u }
      map_add' := fun d₁ d₂ ↦ LinearMap.ext fun u ↦ by ext <;> simp [add_smul]
      map_smul' := fun r d ↦ LinearMap.ext fun u ↦ by ext <;> exact mul_smul r _ u }

@[simp] private theorem tensorDualNumberToFun_tmul (d : DualNumber R) (u : A) :
    tensorDualNumberToFun (d ⊗ₜ[R] u) = ⟨d.fst • u, d.snd • u⟩ := by
  simp [tensorDualNumberToFun]

variable (R A) in
/-- Canonical `DualNumber R`-linear isomorphism $R[\varepsilon] \otimes_R A \simeq_{R[\varepsilon]}
A[\varepsilon]$. -/
def tensorDualNumberEquiv :
    (DualNumber R ⊗[R] A) ≃ₗ[DualNumber R] DualExt R A where
  toFun := tensorDualNumberToFun
  invFun x := (1 : DualNumber R) ⊗ₜ[R] x.fst + DualNumber.eps ⊗ₜ[R] x.snd
  map_add' := map_add _
  map_smul' d t := by
    induction t using TensorProduct.inductionOn with
    | tmul d' u =>
      simp only [TensorProduct.smul_tmul', tensorDualNumberToFun_tmul]
      ext
      · simp [mul_smul]
      · simp only [RingHom.id_apply, TrivSqZeroExt.snd_mul, MulOpposite.smul_eq_mul_unop,
          MulOpposite.unop_op, smul_eq_mul, add_smul, mul_smul, DualExt.smul_snd]
    | add x y ihx ihy =>
      rw [smul_add, map_add, ihx, ihy, map_add, smul_add]
  left_inv t := by
    induction t using TensorProduct.inductionOn with
    | tmul d u =>
      simp only [tensorDualNumberToFun_tmul]
      rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
      congr 1
      ext <;> simp
    | add x y ihx ihy =>
      dsimp only at ihx ihy ⊢
      simp only [map_add, DualExt.add_fst, DualExt.add_snd, TensorProduct.tmul_add]
      calc
        ((1 : DualNumber R) ⊗ₜ[R] (tensorDualNumberToFun x).fst +
            (1 : DualNumber R) ⊗ₜ[R] (tensorDualNumberToFun y).fst) +
            (DualNumber.eps ⊗ₜ[R] (tensorDualNumberToFun x).snd +
              DualNumber.eps ⊗ₜ[R] (tensorDualNumberToFun y).snd)
          = ((1 : DualNumber R) ⊗ₜ[R] (tensorDualNumberToFun x).fst +
              DualNumber.eps ⊗ₜ[R] (tensorDualNumberToFun x).snd) +
            ((1 : DualNumber R) ⊗ₜ[R] (tensorDualNumberToFun y).fst +
              DualNumber.eps ⊗ₜ[R] (tensorDualNumberToFun y).snd) := by abel
        _ = x + y := by rw [ihx, ihy]
  right_inv x := by
    simp only [map_add, tensorDualNumberToFun_tmul]
    ext <;> simp

private theorem dualExt_inl_smul (r : R) (u : A) :
    DualExt.inl R A (r • u) = (algebraMap R (DualNumber R) r) • DualExt.inl R A u := by
  ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

private theorem dualExt_eq_inl_add_eps_smul (x : DualExt R A) :
    x = DualExt.inl R A x.fst +
      (DualNumber.eps : DualNumber R) • DualExt.inl R A x.snd := by
  ext <;> simp

private theorem dualExt_bilinear_add_eps_smul
    (M : DualExt R A →ₗ[DualNumber R] DualExt R A →ₗ[DualNumber R] DualExt R A)
    (x₀ x₁ y₀ y₁ : DualExt R A) :
    M (x₀ + (DualNumber.eps : DualNumber R) • x₁)
        (y₀ + (DualNumber.eps : DualNumber R) • y₁) =
      M x₀ y₀ + (DualNumber.eps : DualNumber R) • M x₀ y₁ +
        (DualNumber.eps : DualNumber R) • M x₁ y₀ := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul,
    DualNumber.eps_mul_eps, zero_smul, add_zero]
  abel

/-- Infinitesimal `DualNumber R`-linear automorphism $\mathrm{Id} + \varepsilon \varphi$ of
$A[\varepsilon]$ attached to $\varphi \in \mathrm{End}_R(A)$. -/
def dualExtAut (φ : Module.End R A) : DualExt R A ≃ₗ[DualNumber R] DualExt R A where
  toFun x := ⟨x.fst, x.snd + φ x.fst⟩
  invFun x := ⟨x.fst, x.snd - φ x.fst⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' x y := by
    ext
    · rfl
    · simp only [DualExt.add_fst, DualExt.add_snd, map_add]; abel
  map_smul' d x := by
    ext
    · rfl
    · simp only [DualExt.smul_fst, DualExt.smul_snd, RingHom.id_apply, map_smul, smul_add]
      abel

@[simp] theorem dualExtAut_fst (φ : Module.End R A) (x : DualExt R A) :
    (dualExtAut φ x).fst = x.fst := by
  simp [dualExtAut]

@[simp] theorem dualExtAut_snd (φ : Module.End R A) (x : DualExt R A) :
    (dualExtAut φ x).snd = x.snd + φ x.fst := by
  simp [dualExtAut]

@[simp] theorem dualExtAut_inl (φ : Module.End R A) (u : A) :
    dualExtAut φ (DualExt.inl R A u) = ⟨u, φ u⟩ := by
  ext <;> simp [dualExtAut]

/-- Every `DualNumber R`-linear endomorphism of $A[\varepsilon]$ lifting the identity modulo
$\varepsilon$ is of the form `dualExtAut φ`. -/
theorem dualExt_linearMap_eq_dualExtAut
    (Φ : DualExt R A →ₗ[DualNumber R] DualExt R A)
    (hfst : ∀ u : A, (Φ (DualExt.inl R A u)).fst = u) :
    ∃ φ : Module.End R A, Φ = dualExtAut φ := by
  let φ : Module.End R A :=
    { toFun := fun u ↦ (Φ (DualExt.inl R A u)).snd
      map_add' := fun u v ↦ by rw [map_add, map_add, DualExt.add_snd]
      map_smul' := fun r u ↦ by
        rw [dualExt_inl_smul, map_smul, RingHom.id_apply, DualExt.smul_snd]
        simp [TrivSqZeroExt.algebraMap_eq_inl] }
  refine ⟨φ, LinearMap.ext fun x ↦ ?_⟩
  have hinl : ∀ u : A,
      Φ (DualExt.inl R A u) = (dualExtAut φ : DualExt R A →ₗ[DualNumber R] DualExt R A)
        (DualExt.inl R A u) := fun u ↦ by
    ext
    · exact hfst u
    · simp [φ]
  calc
    Φ x = Φ (DualExt.inl R A x.fst +
        (DualNumber.eps : DualNumber R) • DualExt.inl R A x.snd) := by
      rw [← dualExt_eq_inl_add_eps_smul]
    _ = Φ (DualExt.inl R A x.fst) +
        (DualNumber.eps : DualNumber R) • Φ (DualExt.inl R A x.snd) := by
      rw [map_add, map_smul]
    _ = (dualExtAut φ : DualExt R A →ₗ[DualNumber R] DualExt R A) (DualExt.inl R A x.fst) +
        (DualNumber.eps : DualNumber R) •
          (dualExtAut φ : DualExt R A →ₗ[DualNumber R] DualExt R A) (DualExt.inl R A x.snd) := by
      rw [hinl x.fst, hinl x.snd]
    _ = (dualExtAut φ : DualExt R A →ₗ[DualNumber R] DualExt R A)
          (DualExt.inl R A x.fst +
            (DualNumber.eps : DualNumber R) • DualExt.inl R A x.snd) := by
      rw [← map_smul, ← map_add]
    _ = (dualExtAut φ : DualExt R A →ₗ[DualNumber R] DualExt R A) x := by
      rw [← dualExt_eq_inl_add_eps_smul]

end DualExtModule

section InfDefCarriers

variable {ι R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- An infinitesimal deformation of $(A, \mu)$ over $A \otimes_R R[t]/(t^2)$, denoted
$\mathrm{InfDef}(\mathcal{E})$ (Definition 3.5). -/
@[ext]
structure InfinitesimalDeformation (b : Module.Basis ι R A) where
  /-- Underlying `DualNumber R`-bilinear multiplication $\nu_\varepsilon$ on $A[\varepsilon]$. -/
  mulDual : DualExt R A →ₗ[DualNumber R] DualExt R A →ₗ[DualNumber R] DualExt R A
  /-- Setting $\varepsilon = 0$ recovers $\mu$. -/
  fst_inl : ∀ u v : A, (mulDual (DualExt.inl R A u) (DualExt.inl R A v)).fst = u * v
  /-- Naturalness: $\nu_\varepsilon(b_i, b_j) = 0$ for all $i \ne j$. -/
  natural : ∀ i j : ι, i ≠ j → mulDual (DualExt.inl R A (b i)) (DualExt.inl R A (b j)) = 0

/-- Equivalence of two infinitesimal deformations via $\mathrm{Id} + \varepsilon \varphi$. -/
def InfDefEquivVia {b : Module.Basis ι R A} (ν lam : InfinitesimalDeformation b)
    (φ : Module.End R A) : Prop :=
  ∀ u v : A,
    dualExtAut φ (ν.mulDual (DualExt.inl R A u) (DualExt.inl R A v)) =
      lam.mulDual (dualExtAut φ (DualExt.inl R A u)) (dualExtAut φ (DualExt.inl R A v))

/-- Full `DualNumber R`-algebra intertwining on $A[\varepsilon]$ from `InfDefEquivVia`. -/
theorem InfDefEquivVia.mulDual_eq {b : Module.Basis ι R A}
    {ν lam : InfinitesimalDeformation b} {φ : Module.End R A}
    (h : InfDefEquivVia ν lam φ) (x y : DualExt R A) :
    dualExtAut φ (ν.mulDual x y) = lam.mulDual (dualExtAut φ x) (dualExtAut φ y) := by
  have hx : dualExtAut φ x = dualExtAut φ (DualExt.inl R A x.fst) +
      (DualNumber.eps : DualNumber R) • dualExtAut φ (DualExt.inl R A x.snd) := by
    conv_lhs => rw [dualExt_eq_inl_add_eps_smul x, map_add, map_smul]
  have hy : dualExtAut φ y = dualExtAut φ (DualExt.inl R A y.fst) +
      (DualNumber.eps : DualNumber R) • dualExtAut φ (DualExt.inl R A y.snd) := by
    conv_lhs => rw [dualExt_eq_inl_add_eps_smul y, map_add, map_smul]
  rw [hx, hy, dualExt_bilinear_add_eps_smul lam.mulDual]
  conv_lhs => rw [dualExt_eq_inl_add_eps_smul x, dualExt_eq_inl_add_eps_smul y,
    dualExt_bilinear_add_eps_smul ν.mulDual]
  simp only [map_add, map_smul, h x.fst y.fst, h x.fst y.snd, h x.snd y.fst]

/-- Equivalence of two infinitesimal deformations in $\mathrm{InfDef}(\mathcal{E})$. -/
def InfDefEquiv {b : Module.Basis ι R A} (ν lam : InfinitesimalDeformation b) : Prop :=
  ∃ φ : Module.End R A, InfDefEquivVia ν lam φ

/-- Extract the first-order 2-cocycle $\nu_1 \in \mathcal{Z}^2(V)$ of an infinitesimal
deformation. -/
def InfinitesimalDeformation.toCocycle {b : Module.Basis ι R A}
    (ν : InfinitesimalDeformation b) : cocycleSubmodule b :=
  ⟨{ toFun := fun u ↦
       { toFun := fun v ↦ (ν.mulDual (DualExt.inl R A u) (DualExt.inl R A v)).snd
         map_add' := fun v₁ v₂ ↦ by simp
         map_smul' := fun r v ↦ by
           rw [dualExt_inl_smul, map_smul]
           simp [TrivSqZeroExt.algebraMap_eq_inl] }
     map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by simp
     map_smul' := fun r u ↦ LinearMap.ext fun v ↦ by
       simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
       rw [dualExt_inl_smul, map_smul]
       simp [TrivSqZeroExt.algebraMap_eq_inl] },
   mem_cocycleSubmodule_iff.mpr fun i j hij ↦ by simp [ν.natural i j hij]⟩

@[simp] theorem InfinitesimalDeformation.toCocycle_apply {b : Module.Basis ι R A}
    (ν : InfinitesimalDeformation b) (u v : A) :
    (ν.toCocycle : A →ₗ[R] A →ₗ[R] A) u v =
      (ν.mulDual (DualExt.inl R A u) (DualExt.inl R A v)).snd := by
  simp [toCocycle]

/-- Carrier type of $A[\varepsilon]$ equipped with the infinitesimal deformed multiplication
$\nu_\varepsilon$ (Remark 3.2(4), Definition 3.5). -/
@[ext]
structure InfinitesimalDeformedAlgebra {b : Module.Basis ι R A}
    (_ν : InfinitesimalDeformation b) where
  /-- Underlying element of $A[\varepsilon]$. -/
  toDual : DualExt R A

section InfinitesimalDeformedAlgebraAPI

variable {b : Module.Basis ι R A}

/-- Zero element of `InfinitesimalDeformedAlgebra ν`. -/
instance instZeroInfinitesimalDeformedAlgebra (ν : InfinitesimalDeformation b) :
    Zero (InfinitesimalDeformedAlgebra ν) :=
  ⟨⟨0⟩⟩
/-- Addition on `InfinitesimalDeformedAlgebra ν`. -/
instance instAddInfinitesimalDeformedAlgebra (ν : InfinitesimalDeformation b) :
    Add (InfinitesimalDeformedAlgebra ν) :=
  ⟨fun u v ↦ ⟨u.toDual + v.toDual⟩⟩
/-- Negation on `InfinitesimalDeformedAlgebra ν`. -/
instance instNegInfinitesimalDeformedAlgebra (ν : InfinitesimalDeformation b) :
    Neg (InfinitesimalDeformedAlgebra ν) :=
  ⟨fun u ↦ ⟨-u.toDual⟩⟩
/-- Subtraction on `InfinitesimalDeformedAlgebra ν`. -/
instance instSubInfinitesimalDeformedAlgebra (ν : InfinitesimalDeformation b) :
    Sub (InfinitesimalDeformedAlgebra ν) :=
  ⟨fun u v ↦ ⟨u.toDual - v.toDual⟩⟩

@[simp] theorem InfinitesimalDeformedAlgebra.zero_toDual (ν : InfinitesimalDeformation b) :
    (0 : InfinitesimalDeformedAlgebra ν).toDual = 0 := rfl
@[simp] theorem InfinitesimalDeformedAlgebra.add_toDual (ν : InfinitesimalDeformation b)
    (u v : InfinitesimalDeformedAlgebra ν) :
    (u + v).toDual = u.toDual + v.toDual := rfl
@[simp] theorem InfinitesimalDeformedAlgebra.neg_toDual (ν : InfinitesimalDeformation b)
    (u : InfinitesimalDeformedAlgebra ν) :
    (-u).toDual = -u.toDual := rfl
@[simp] theorem InfinitesimalDeformedAlgebra.sub_toDual (ν : InfinitesimalDeformation b)
    (u v : InfinitesimalDeformedAlgebra ν) :
    (u - v).toDual = u.toDual - v.toDual := rfl

/-- Additive group structure on `InfinitesimalDeformedAlgebra ν`. -/
instance instAddCommGroupInfinitesimalDeformedAlgebra (ν : InfinitesimalDeformation b) :
    AddCommGroup (InfinitesimalDeformedAlgebra ν) where
  add_assoc a c d := InfinitesimalDeformedAlgebra.ext <| add_assoc a.toDual c.toDual d.toDual
  zero_add a := InfinitesimalDeformedAlgebra.ext <| zero_add a.toDual
  add_zero a := InfinitesimalDeformedAlgebra.ext <| add_zero a.toDual
  nsmul n a := ⟨n • a.toDual⟩
  nsmul_zero a := InfinitesimalDeformedAlgebra.ext <| zero_smul ℕ a.toDual
  nsmul_succ n a := InfinitesimalDeformedAlgebra.ext <| succ_nsmul a.toDual n
  zsmul n a := ⟨n • a.toDual⟩
  zsmul_zero' a := InfinitesimalDeformedAlgebra.ext <| zero_smul ℤ a.toDual
  zsmul_succ' n a := InfinitesimalDeformedAlgebra.ext <| SubNegMonoid.zsmul_succ' n a.toDual
  zsmul_neg' n a := InfinitesimalDeformedAlgebra.ext <| SubNegMonoid.zsmul_neg' n a.toDual
  neg_add_cancel a := InfinitesimalDeformedAlgebra.ext <| neg_add_cancel a.toDual
  add_comm a c := InfinitesimalDeformedAlgebra.ext <| add_comm a.toDual c.toDual
  sub_eq_add_neg a c := InfinitesimalDeformedAlgebra.ext <| sub_eq_add_neg a.toDual c.toDual

/-- `DualNumber R`-module structure on `InfinitesimalDeformedAlgebra ν`. -/
instance instModuleInfinitesimalDeformedAlgebra (ν : InfinitesimalDeformation b) :
    Module (DualNumber R) (InfinitesimalDeformedAlgebra ν) where
  smul d u := ⟨d • u.toDual⟩
  one_smul u := InfinitesimalDeformedAlgebra.ext <| one_smul (DualNumber R) u.toDual
  mul_smul d₁ d₂ u := InfinitesimalDeformedAlgebra.ext <| mul_smul d₁ d₂ u.toDual
  smul_zero d := InfinitesimalDeformedAlgebra.ext <| smul_zero d
  smul_add d u v := InfinitesimalDeformedAlgebra.ext <| smul_add d u.toDual v.toDual
  add_smul d₁ d₂ u := InfinitesimalDeformedAlgebra.ext <| add_smul d₁ d₂ u.toDual
  zero_smul u := InfinitesimalDeformedAlgebra.ext <| zero_smul (DualNumber R) u.toDual

@[simp] theorem InfinitesimalDeformedAlgebra.smul_toDual (ν : InfinitesimalDeformation b)
    (d : DualNumber R) (u : InfinitesimalDeformedAlgebra ν) :
    (d • u).toDual = d • u.toDual := rfl

/-- Canonical `DualNumber R`-linear isomorphism identifying `InfinitesimalDeformedAlgebra ν` with
`DualExt R A`. -/
def InfinitesimalDeformedAlgebra.dualEquiv (ν : InfinitesimalDeformation b) :
    InfinitesimalDeformedAlgebra ν ≃ₗ[DualNumber R] DualExt R A where
  toFun := InfinitesimalDeformedAlgebra.toDual
  invFun u := ⟨u⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem InfinitesimalDeformedAlgebra.dualEquiv_apply (ν : InfinitesimalDeformation b)
    (u : InfinitesimalDeformedAlgebra ν) :
    InfinitesimalDeformedAlgebra.dualEquiv ν u = u.toDual := by
  simp [dualEquiv]

@[simp] theorem InfinitesimalDeformedAlgebra.dualEquiv_symm_apply (ν : InfinitesimalDeformation b)
    (x : DualExt R A) :
    (InfinitesimalDeformedAlgebra.dualEquiv ν).symm x = ⟨x⟩ :=
  InfinitesimalDeformedAlgebra.ext (by simp [dualEquiv])

/-- Multiplication on `InfinitesimalDeformedAlgebra ν` given by $\nu_\varepsilon$. -/
instance instMulInfinitesimalDeformedAlgebra (ν : InfinitesimalDeformation b) :
    Mul (InfinitesimalDeformedAlgebra ν) :=
  ⟨fun u v ↦ ⟨ν.mulDual u.toDual v.toDual⟩⟩

@[simp] theorem InfinitesimalDeformedAlgebra.mul_toDual (ν : InfinitesimalDeformation b)
    (u v : InfinitesimalDeformedAlgebra ν) :
    (u * v).toDual = ν.mulDual u.toDual v.toDual := rfl

/-- Non-unital non-associative ring structure on `InfinitesimalDeformedAlgebra ν`. -/
instance instNonUnitalNonAssocRingInfinitesimalDeformedAlgebra
    (ν : InfinitesimalDeformation b) :
    NonUnitalNonAssocRing (InfinitesimalDeformedAlgebra ν) where
  toAddCommGroup := instAddCommGroupInfinitesimalDeformedAlgebra ν
  left_distrib a c d :=
    InfinitesimalDeformedAlgebra.ext <| map_add (ν.mulDual a.toDual) c.toDual d.toDual
  right_distrib a c d := InfinitesimalDeformedAlgebra.ext <| by
    change ν.mulDual (a.toDual + c.toDual) d.toDual =
      ν.mulDual a.toDual d.toDual + ν.mulDual c.toDual d.toDual
    simp
  zero_mul a := InfinitesimalDeformedAlgebra.ext <| by
    change ν.mulDual 0 a.toDual = 0
    simp
  mul_zero a := InfinitesimalDeformedAlgebra.ext <| map_zero (ν.mulDual a.toDual)

/-- Commutativity of multiplication on `InfinitesimalDeformedAlgebra ν` when `ι` is finite. -/
theorem InfinitesimalDeformedAlgebra.mul_comm [Finite ι] (ν : InfinitesimalDeformation b)
    (u v : InfinitesimalDeformedAlgebra ν) : u * v = v * u := by
  have := Fintype.ofFinite ι
  have hcomm_inl : ∀ x y : A,
      ν.mulDual (DualExt.inl R A x) (DualExt.inl R A y) =
        ν.mulDual (DualExt.inl R A y) (DualExt.inl R A x) := fun x y ↦ by
    rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [map_sum]
    simp_rw [dualExt_inl_smul]
    simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij; rw [_root_.mul_comm]
    · rw [ν.natural i j hij, ν.natural j i (Ne.symm hij), smul_zero, smul_zero]
  apply InfinitesimalDeformedAlgebra.ext
  change ν.mulDual u.toDual v.toDual = ν.mulDual v.toDual u.toDual
  conv_lhs => rw [dualExt_eq_inl_add_eps_smul u.toDual, dualExt_eq_inl_add_eps_smul v.toDual]
  conv_rhs => rw [dualExt_eq_inl_add_eps_smul v.toDual, dualExt_eq_inl_add_eps_smul u.toDual]
  rw [dualExt_bilinear_add_eps_smul, dualExt_bilinear_add_eps_smul]
  rw [hcomm_inl u.toDual.fst v.toDual.fst, hcomm_inl u.toDual.fst v.toDual.snd,
    hcomm_inl u.toDual.snd v.toDual.fst]
  abel

/-- Scalar-tower compatibility on `InfinitesimalDeformedAlgebra ν`. -/
instance instIsScalarTowerInfinitesimalDeformedAlgebra (ν : InfinitesimalDeformation b) :
    IsScalarTower (DualNumber R) (InfinitesimalDeformedAlgebra ν)
      (InfinitesimalDeformedAlgebra ν) :=
  ⟨fun d u v ↦ InfinitesimalDeformedAlgebra.ext <| by
    change ν.mulDual (d • u.toDual) v.toDual = d • ν.mulDual u.toDual v.toDual
    rw [map_smul, LinearMap.smul_apply]⟩

/-- Scalar commutativity on `InfinitesimalDeformedAlgebra ν`. -/
instance instSMulCommClassInfinitesimalDeformedAlgebra (ν : InfinitesimalDeformation b) :
    SMulCommClass (DualNumber R) (InfinitesimalDeformedAlgebra ν)
      (InfinitesimalDeformedAlgebra ν) :=
  ⟨fun d u v ↦ InfinitesimalDeformedAlgebra.ext <| by
    change d • ν.mulDual u.toDual v.toDual = ν.mulDual u.toDual (d • v.toDual)
    rw [map_smul]⟩

/-- An infinitesimal evolution deformation defines an evolution `DualNumber R`-algebra structure
on $A[\varepsilon]$ with the same natural basis (Remark 3.2(4), Definition 3.5). -/
theorem isEvolutionAlgebra_infinitesimalDeformedAlgebra
    (ν : InfinitesimalDeformation b) :
    IsEvolutionAlgebra (DualNumber R) (InfinitesimalDeformedAlgebra ν) := by
  let B : Module.Basis ι (DualNumber R) (InfinitesimalDeformedAlgebra ν) :=
    ((b.baseChange (DualNumber R)).map (tensorDualNumberEquiv R A)).map
      (InfinitesimalDeformedAlgebra.dualEquiv ν).symm
  refine IsEvolutionAlgebra.of_basis B fun i j hij ↦ InfinitesimalDeformedAlgebra.ext ?_
  have hBi : ∀ k : ι, (B k).toDual = DualExt.inl R A (b k) := fun k ↦ by
    ext <;> simp [B, tensorDualNumberEquiv]
  change ν.mulDual (B i).toDual (B j).toDual = 0
  rw [hBi i, hBi j]
  exact ν.natural i j hij

end InfinitesimalDeformedAlgebraAPI

section InfDefAlgebra

variable [IsScalarTower R A A] [SMulCommClass R A A]

/-- Extension of $\mu + \varepsilon \nu_1$ to a `DualNumber R`-bilinear map on `DualExt R A`. -/
def dualExtMulOfBilinear (ν₁ : A →ₗ[R] A →ₗ[R] A) :
    DualExt R A →ₗ[DualNumber R] DualExt R A →ₗ[DualNumber R] DualExt R A where
  toFun x :=
    { toFun := fun y ↦ ⟨x.fst * y.fst, x.fst * y.snd + x.snd * y.fst + ν₁ x.fst y.fst⟩
      map_add' := fun y₁ y₂ ↦ by
        ext
        · simp [mul_add]
        · simp only [DualExt.add_fst, DualExt.add_snd, mul_add, map_add]; abel
      map_smul' := fun d y ↦ by
        ext
        · simp [mul_smul_comm]
        · simp only [DualExt.smul_fst, DualExt.smul_snd, RingHom.id_apply, mul_add,
            mul_smul_comm, map_smul, smul_add]
          abel }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    ext
    · simp [add_mul]
    · simp only [DualExt.add_fst, DualExt.add_snd, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.add_apply, add_mul, map_add]
      abel
  map_smul' d x := LinearMap.ext fun y ↦ by
    ext
    · simp [smul_mul_assoc]
    · simp only [DualExt.smul_fst, DualExt.smul_snd, LinearMap.coe_mk, AddHom.coe_mk,
        RingHom.id_apply, LinearMap.smul_apply, add_mul, smul_mul_assoc, map_smul, smul_add]
      abel

@[simp] theorem dualExtMulOfBilinear_inl_fst (ν₁ : A →ₗ[R] A →ₗ[R] A) (u v : A) :
    (dualExtMulOfBilinear ν₁ (DualExt.inl R A u) (DualExt.inl R A v)).fst = u * v := by
  simp [dualExtMulOfBilinear]

@[simp] theorem dualExtMulOfBilinear_inl_snd (ν₁ : A →ₗ[R] A →ₗ[R] A) (u v : A) :
    (dualExtMulOfBilinear ν₁ (DualExt.inl R A u) (DualExt.inl R A v)).snd = ν₁ u v := by
  simp [dualExtMulOfBilinear]

/-- Undeformed multiplication $\mu$ on $A[\varepsilon]$. -/
def InfinitesimalDeformation.undeformed (b : Module.Basis ι R A) (hb : IsNaturalBasis b) :
    InfinitesimalDeformation b where
  mulDual := dualExtMulOfBilinear 0
  fst_inl u v := dualExtMulOfBilinear_inl_fst 0 u v
  natural i j hij := by ext <;> simp [hb i j hij]

/-- Build an infinitesimal deformation $\mu + \varepsilon \nu_1$ from a 2-cocycle $\nu_1$. -/
def InfinitesimalDeformation.ofCocycle (b : Module.Basis ι R A) (hb : IsNaturalBasis b)
    (ν₁ : cocycleSubmodule b) : InfinitesimalDeformation b where
  mulDual := dualExtMulOfBilinear ν₁.1
  fst_inl u v := dualExtMulOfBilinear_inl_fst ν₁.1 u v
  natural i j hij := by ext <;> simp [hb i j hij, mem_cocycleSubmodule_iff.mp ν₁.2 i j hij]

@[simp] theorem InfinitesimalDeformation.toCocycle_ofCocycle (b : Module.Basis ι R A)
    (hb : IsNaturalBasis b) (ν₁ : cocycleSubmodule b) :
    (ofCocycle b hb ν₁).toCocycle = ν₁ := by
  ext u v; simp [ofCocycle]

@[simp] theorem InfinitesimalDeformation.toCocycle_undeformed (b : Module.Basis ι R A)
    (hb : IsNaturalBasis b) :
    (undeformed b hb).toCocycle = 0 := by
  ext u v; simp [undeformed]

@[simp] theorem InfinitesimalDeformation.ofCocycle_toCocycle {b : Module.Basis ι R A}
    (hb : IsNaturalBasis b) (ν : InfinitesimalDeformation b) :
    ofCocycle b hb ν.toCocycle = ν := by
  have hdecomp : ∀ x : DualExt R A,
      x = DualExt.inl R A x.fst +
        (DualNumber.eps : DualNumber R) • DualExt.inl R A x.snd := fun x ↦ by
    ext <;> simp
  ext x y
  · conv_rhs => rw [hdecomp x, hdecomp y]
    simp [ofCocycle, dualExtMulOfBilinear, ν.fst_inl]
  · conv_rhs => rw [hdecomp x, hdecomp y]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, ofCocycle,
      dualExtMulOfBilinear, LinearMap.coe_mk, AddHom.coe_mk, DualExt.add_snd, DualExt.add_fst,
      DualExt.smul_snd, DualExt.smul_fst, DualNumber.fst_eps, DualNumber.snd_eps, zero_smul,
      one_smul, zero_add, add_zero, ν.fst_inl, toCocycle_apply]
    abel

/-- Canonical bijection $\mathrm{InfDef}(\mathcal{E}) \simeq \mathcal{Z}^2(V)$. -/
def infDefEquivCocycle (b : Module.Basis ι R A) (hb : IsNaturalBasis b) :
    InfinitesimalDeformation b ≃ cocycleSubmodule b where
  toFun := InfinitesimalDeformation.toCocycle
  invFun := InfinitesimalDeformation.ofCocycle b hb
  left_inv := InfinitesimalDeformation.ofCocycle_toCocycle hb
  right_inv := InfinitesimalDeformation.toCocycle_ofCocycle b hb

/-- Exact coboundary characterization of `InfDefEquivVia`. -/
theorem infDefEquivVia_iff_coboundary {b : Module.Basis ι R A} (hb : IsNaturalBasis b)
    (ν lam : InfinitesimalDeformation b) (φ : Module.End R A) :
    InfDefEquivVia ν lam φ ↔
      (lam.toCocycle : A →ₗ[R] A →ₗ[R] A) - (ν.toCocycle : A →ₗ[R] A →ₗ[R] A) =
        coboundaryMap R A φ := by
  have hnu := InfinitesimalDeformation.ofCocycle_toCocycle hb ν
  have hlam := InfinitesimalDeformation.ofCocycle_toCocycle hb lam
  constructor
  · intro h
    ext u v
    have huv := h u v
    rw [← hnu, ← hlam] at huv
    have hsnd := congrArg DualExt.snd huv
    simp only [InfinitesimalDeformation.ofCocycle, dualExtMulOfBilinear, dualExtAut,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, DualExt.inl_fst, DualExt.inl_snd,
      mul_zero, zero_mul, add_zero, zero_add] at hsnd
    simp only [LinearMap.sub_apply, coboundaryMap_apply]
    calc
      (lam.toCocycle : A →ₗ[R] A →ₗ[R] A) u v - (ν.toCocycle : A →ₗ[R] A →ₗ[R] A) u v
        = (u * φ v + φ u * v + (lam.toCocycle : A →ₗ[R] A →ₗ[R] A) u v) -
            (u * φ v + φ u * v + (ν.toCocycle : A →ₗ[R] A →ₗ[R] A) u v) := by abel
      _ = ((ν.toCocycle : A →ₗ[R] A →ₗ[R] A) u v + φ (u * v)) -
            (u * φ v + φ u * v + (ν.toCocycle : A →ₗ[R] A →ₗ[R] A) u v) := by rw [hsnd]
      _ = φ (u * v) - u * φ v - φ u * v := by abel
  · intro h u v
    rw [← hnu, ← hlam]
    have huv := congrArg (fun f : A →ₗ[R] A ↦ f v) (congrArg (fun g ↦ g u) h)
    simp only [LinearMap.sub_apply, coboundaryMap_apply] at huv
    ext
    · simp [InfinitesimalDeformation.ofCocycle, dualExtMulOfBilinear, dualExtAut]
    · simp only [InfinitesimalDeformation.ofCocycle, dualExtMulOfBilinear, dualExtAut,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, DualExt.inl_fst, DualExt.inl_snd,
        mul_zero, zero_mul, add_zero, zero_add]
      calc
        (ν.toCocycle : A →ₗ[R] A →ₗ[R] A) u v + φ (u * v)
          = u * φ v + φ u * v + ((ν.toCocycle : A →ₗ[R] A →ₗ[R] A) u v +
              (φ (u * v) - u * φ v - φ u * v)) := by abel
        _ = u * φ v + φ u * v + (lam.toCocycle : A →ₗ[R] A →ₗ[R] A) u v := by
            rw [← huv, add_sub_cancel]

/-- Two infinitesimal deformations are equivalent if and only if the difference of their cocycles
lies in $\mathcal{B}^2(\mathcal{E})$. -/
theorem infDefEquiv_iff_sub_mem_coboundary {b : Module.Basis ι R A} (hb : IsNaturalBasis b)
    (ν lam : InfinitesimalDeformation b) :
    InfDefEquiv ν lam ↔ lam.toCocycle - ν.toCocycle ∈ coboundarySubmodule b := by
  simp only [InfDefEquiv, infDefEquivVia_iff_coboundary hb, mem_coboundarySubmodule_iff,
    Submodule.coe_sub, eq_comm]

/-- Setoid of equivalence on `InfinitesimalDeformation b`. -/
def infDefSetoid (b : Module.Basis ι R A) (hb : IsNaturalBasis b) :
    Setoid (InfinitesimalDeformation b) where
  r := InfDefEquiv
  iseqv :=
    { refl := fun ν ↦ ⟨0, (infDefEquivVia_iff_coboundary hb ν ν 0).mpr (by simp)⟩
      symm := fun {ν lam} ⟨φ, hφ⟩ ↦
        ⟨-φ, (infDefEquivVia_iff_coboundary hb lam ν (-φ)).mpr <| by
          have h := (infDefEquivVia_iff_coboundary hb ν lam φ).mp hφ
          rw [map_neg, ← h, neg_sub]⟩
      trans := fun {ν₁ ν₂ ν₃} ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ ↦
        ⟨φ₁ + φ₂, (infDefEquivVia_iff_coboundary hb ν₁ ν₃ (φ₁ + φ₂)).mpr <| by
          have e₁ := (infDefEquivVia_iff_coboundary hb ν₁ ν₂ φ₁).mp h₁
          have e₂ := (infDefEquivVia_iff_coboundary hb ν₂ ν₃ φ₂).mp h₂
          rw [map_add, ← e₁, ← e₂]
          abel⟩ }

@[simp] theorem infDefSetoid_rel (b : Module.Basis ι R A) (hb : IsNaturalBasis b)
    (ν lam : InfinitesimalDeformation b) :
    (infDefSetoid b hb).r ν lam ↔ InfDefEquiv ν lam := by
  rfl

/-- Quotient of infinitesimal deformations $\mathrm{InfDef}(\mathcal{E}) / {\sim}$ up to
equivalence. -/
@[expose] def InfDefQuot (b : Module.Basis ι R A) (hb : IsNaturalBasis b) : Type _ :=
  Quotient (infDefSetoid b hb)

@[simp] theorem InfDefQuot.mk_eq_mk {b : Module.Basis ι R A} (hb : IsNaturalBasis b)
    (ν lam : InfinitesimalDeformation b) :
    (Quotient.mk (infDefSetoid b hb) ν : InfDefQuot b hb) =
      Quotient.mk (infDefSetoid b hb) lam ↔ InfDefEquiv ν lam :=
  Quotient.eq.trans (infDefSetoid_rel b hb ν lam)

/-- An infinitesimal deformation is trivial if it is equivalent to $\mu$. -/
def IsTrivialInfDef (b : Module.Basis ι R A) (hb : IsNaturalBasis b)
    (ν : InfinitesimalDeformation b) : Prop :=
  InfDefEquiv ν (InfinitesimalDeformation.undeformed b hb)

theorem isTrivialInfDef_iff (b : Module.Basis ι R A) (hb : IsNaturalBasis b)
    (ν : InfinitesimalDeformation b) :
    IsTrivialInfDef b hb ν ↔ InfDefEquiv ν (InfinitesimalDeformation.undeformed b hb) :=
  Iff.rfl

end InfDefAlgebra

end InfDefCarriers

end Papers.arxiv_2512_07002
