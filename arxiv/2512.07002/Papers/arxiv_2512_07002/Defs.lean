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
public import Papers.arxiv_2512_07002.InfinitesimalDefs

/-!
# Formal Deformations and Equivalence of Evolution Algebras

Core definitions and algebraic APIs for formal power-series deformations and formal equivalence
from Section 3 of Makhlouf and Pérez-Rodríguez (`arXiv:2512.07002`) formalized under standard Lean
axioms (re-exporting `CohomologyDefs` and `InfinitesimalDefs`):

- **Formal evolution deformations**: `FormalDeformation`, `DeformedAlgebra` ($A[[t]]$ as an
  evolution $R[[t]]$-algebra via `FormalSeriesModule`), `FormalDeformation.infinitesimal`,
  `FormalDeformation.IsOfOrder`, `FormalDeformation.IsFirstOrder`, and
  `FormalDeformation.ofFirstOrder`.
- **Formal isomorphisms and equivalence**: `FormalIso` (with explicit formal inverse
  `FormalIso.inv` and $R[[t]]$-linear equivalence `FormalIso.toLinearEquiv`),
  `DeformationEquivVia`, `DeformationEquiv`, `deformationEquiv_equivalence`, and
  `IsTrivialDeformation`.

## Main declarations

- `Papers.arxiv_2512_07002.FormalDeformation`,
  `Papers.arxiv_2512_07002.DeformedAlgebra`,
  `Papers.arxiv_2512_07002.isEvolutionAlgebra_deformedAlgebra`
- `Papers.arxiv_2512_07002.FormalIso`,
  `Papers.arxiv_2512_07002.FormalIso.toLinearEquiv`,
  `Papers.arxiv_2512_07002.DeformationEquiv`,
  `Papers.arxiv_2512_07002.deformationEquiv_equivalence`,
  `Papers.arxiv_2512_07002.IsTrivialDeformation`

## Source correspondence

- `deformation_evolution.tex` (`arXiv:2512.07002`):
  - Definition 3.1 & Remark 3.2 (`\label{def:def}`, lines 273–293): `FormalDeformation`,
    `DeformedAlgebra`, `isEvolutionAlgebra_deformedAlgebra`.
  - Definition 3.4 (lines 307–309): `FormalDeformation.infinitesimal`,
    `FormalDeformation.IsOfOrder`, `FormalDeformation.IsFirstOrder`.
  - Definition 3.6 & Remark 3.7 (`\label{eq:equiv_def_1}`, lines 318–333):
    `FormalIso`, `FormalIso.toLinearEquiv`, `DeformationEquivVia`, `DeformationEquiv`,
    `deformationEquiv_equivalence`.
  - Definition 3.10 (lines 424–426): `IsTrivialDeformation`.
-/

public section

namespace Papers.arxiv_2512_07002

open EvolutionAlgebra

/-! ### 1. Formal evolution deformations -/

section FormalDeformations

variable {ι R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- The naturalness condition on $\nu_t$ holds if and only if each coefficient $\nu_k$ lies in
$\mathcal{Z}^2(V)$. -/
theorem formalBracket_natural_iff (b : Module.Basis ι R A) (ν : ℕ → (A →ₗ[R] A →ₗ[R] A)) :
    (∀ i j : ι, i ≠ j →
      FormalSeriesModule.formalBracket ν (FormalSeriesModule.inl (R := R) (b i))
        (FormalSeriesModule.inl (R := R) (b j)) = 0) ↔
    ∀ k : ℕ, ν k ∈ cocycleSubmodule b := by
  constructor
  · intro h k
    refine mem_cocycleSubmodule_iff.mpr fun i j hij ↦ ?_
    have hk := congrArg (fun s ↦ s.coeff k) (h i j hij)
    rw [FormalSeriesModule.coeff_formalBracket_inl, FormalSeriesModule.coeff_zero] at hk
    exact hk
  · intro h i j hij
    ext k
    rw [FormalSeriesModule.coeff_formalBracket_inl, FormalSeriesModule.coeff_zero]
    exact mem_cocycleSubmodule_iff.mp (h k) i j hij

/-- A formal evolution deformation $\nu_t = \mu + \sum_{k \ge 1} \nu_k t^k$ of an evolution
$R$-algebra $(A, \mu)$ relative to a natural basis `b`. -/
@[ext]
structure FormalDeformation [IsScalarTower R A A] [SMulCommClass R A A]
    (b : Module.Basis ι R A) where
  /-- Coefficient $\nu_k \colon A \to_R A \to_R A$ of order $k$. -/
  term : ℕ → (A →ₗ[R] A →ₗ[R] A)
  /-- Zeroth-order term equals the original multiplication $\mu$. -/
  term_zero : term 0 = LinearMap.mul R A
  /-- Condition of naturalness: $\nu_t(b_i, b_j) = 0$ for all $i \ne j$. -/
  natural : ∀ i j : ι, i ≠ j →
    FormalSeriesModule.formalBracket term (FormalSeriesModule.inl (R := R) (b i))
      (FormalSeriesModule.inl (R := R) (b j)) = 0

section FormalDeformationAPI

variable [IsScalarTower R A A] [SMulCommClass R A A] {b : Module.Basis ι R A}

/-- Induced $R[[t]]$-bilinear multiplication $\nu_t$ on $A[[t]]$. -/
noncomputable def FormalDeformation.mulSeries (ν : FormalDeformation b) :
    FormalSeriesModule R A →ₗ[PowerSeries R] FormalSeriesModule R A →ₗ[PowerSeries R]
      FormalSeriesModule R A :=
  FormalSeriesModule.formalBracket ν.term

@[simp] theorem FormalDeformation.mulSeries_inl_coeff (ν : FormalDeformation b) (u v : A)
    (k : ℕ) :
    (ν.mulSeries (FormalSeriesModule.inl (R := R) u)
      (FormalSeriesModule.inl (R := R) v)).coeff k = ν.term k u v := by
  rw [mulSeries, FormalSeriesModule.coeff_formalBracket_inl]

@[simp] theorem FormalDeformation.term_zero_apply (ν : FormalDeformation b) (u v : A) :
    ν.term 0 u v = u * v := by
  rw [ν.term_zero]; rfl

/-- Setting $t = 0$ in $\nu_t$ recovers the original product $u * v$ on $A$ (Remark 3.2(1)). -/
theorem FormalDeformation.evalZero_mulSeries_inl (ν : FormalDeformation b) (u v : A) :
    FormalSeriesModule.constantTerm
      (ν.mulSeries (FormalSeriesModule.inl (R := R) u)
        (FormalSeriesModule.inl (R := R) v)) = u * v := by
  simp

/-- Each coefficient $\nu_k$ belongs to $\mathcal{Z}^2(V)$ (Remark 3.2(3)). -/
theorem FormalDeformation.term_mem_cocycleSubmodule (ν : FormalDeformation b) (k : ℕ) :
    ν.term k ∈ cocycleSubmodule b :=
  mem_cocycleSubmodule_iff.mpr fun i j hij ↦ by
    have hk := congrArg (fun s ↦ s.coeff k) (ν.natural i j hij)
    rw [FormalSeriesModule.coeff_formalBracket_inl, FormalSeriesModule.coeff_zero] at hk
    exact hk

/-- A formal evolution deformation is uniquely determined by its action on the natural basis
diagonal `(b i, b i)` (Remark 3.2(2)). -/
theorem FormalDeformation.ext_basis {ν lam : FormalDeformation b}
    (h : ∀ i : ι,
      ν.mulSeries (FormalSeriesModule.inl (R := R) (b i))
        (FormalSeriesModule.inl (R := R) (b i)) =
      lam.mulSeries (FormalSeriesModule.inl (R := R) (b i))
        (FormalSeriesModule.inl (R := R) (b i))) :
    ν = lam :=
  FormalDeformation.ext <| funext fun k ↦
    cocycle_ext_basis (ν.term_mem_cocycleSubmodule k) (lam.term_mem_cocycleSubmodule k)
      fun i ↦ by
        have hk := congrArg (fun s ↦ s.coeff k) (h i)
        rwa [FormalDeformation.mulSeries_inl_coeff,
          FormalDeformation.mulSeries_inl_coeff] at hk

/-- The infinitesimal (first-order coefficient $\nu_1$) of a formal evolution deformation. -/
def FormalDeformation.infinitesimal (ν : FormalDeformation b) : A →ₗ[R] A →ₗ[R] A :=
  ν.term 1

@[simp] theorem FormalDeformation.infinitesimal_apply (ν : FormalDeformation b) (u v : A) :
    ν.infinitesimal u v = ν.term 1 u v := by
  simp [infinitesimal]

/-- The infinitesimal viewed as an element of $\mathcal{Z}^2(V)$. -/
def FormalDeformation.infinitesimalCocycle (ν : FormalDeformation b) : cocycleSubmodule b :=
  ⟨ν.term 1, ν.term_mem_cocycleSubmodule 1⟩

@[simp] theorem FormalDeformation.coe_infinitesimalCocycle (ν : FormalDeformation b) :
    (ν.infinitesimalCocycle : A →ₗ[R] A →ₗ[R] A) = ν.infinitesimal := by
  simp [infinitesimalCocycle, infinitesimal]

/-- A truncated deformation has order $m$ if $\nu_k = 0$ for all $k > m$ and $\nu_m \ne 0$. -/
def FormalDeformation.IsOfOrder (ν : FormalDeformation b) (m : ℕ) : Prop :=
  (∀ k > m, ν.term k = 0) ∧ ν.term m ≠ 0

/-- A deformation is first-order (truncated at degree $1$) if $\nu_k = 0$ for all $k \ge 2$. -/
def FormalDeformation.IsFirstOrder (ν : FormalDeformation b) : Prop :=
  ∀ k ≥ 2, ν.term k = 0

/-- The undeformed multiplication $\mu$ viewed as a formal evolution deformation. -/
def FormalDeformation.undeformed (b : Module.Basis ι R A) (hb : IsNaturalBasis b) :
    FormalDeformation b where
  term k := if k = 0 then LinearMap.mul R A else 0
  term_zero := rfl
  natural i j hij := by
    ext k
    rw [FormalSeriesModule.coeff_formalBracket_inl, FormalSeriesModule.coeff_zero]
    split_ifs with hk
    · exact hb i j hij
    · rfl

@[simp] theorem FormalDeformation.undeformed_infinitesimal (b : Module.Basis ι R A)
    (hb : IsNaturalBasis b) : (undeformed b hb).infinitesimal = 0 := by
  simp [undeformed, infinitesimal]

/-- First-order deformation $\nu_t = \mu + t \nu_1$ associated to a 2-cocycle $\nu_1$. -/
def FormalDeformation.ofFirstOrder (b : Module.Basis ι R A) (hb : IsNaturalBasis b)
    (ν₁ : cocycleSubmodule b) : FormalDeformation b where
  term
    | 0 => LinearMap.mul R A
    | 1 => ν₁.1
    | _ + 2 => 0
  term_zero := rfl
  natural i j hij := by
    ext k
    rw [FormalSeriesModule.coeff_formalBracket_inl, FormalSeriesModule.coeff_zero]
    rcases k with _ | _ | k
    · exact hb i j hij
    · exact mem_cocycleSubmodule_iff.mp ν₁.2 i j hij
    · rfl

@[simp] theorem FormalDeformation.ofFirstOrder_infinitesimal (b : Module.Basis ι R A)
    (hb : IsNaturalBasis b) (ν₁ : cocycleSubmodule b) :
    (ofFirstOrder b hb ν₁).infinitesimal = ν₁.1 := by
  simp [ofFirstOrder, infinitesimal]

/-- `ofFirstOrder b hb ν₁` is a first-order formal deformation. -/
theorem FormalDeformation.isFirstOrder_ofFirstOrder (b : Module.Basis ι R A)
    (hb : IsNaturalBasis b) (ν₁ : cocycleSubmodule b) :
    (ofFirstOrder b hb ν₁).IsFirstOrder := by
  rintro (_ | _ | k) hk <;> try omega
  rfl

/-- Structure constants $\rho_{ij}^k$ of order $k$ of a formal deformation relative to `b`. -/
noncomputable def FormalDeformation.structureCoeff (ν : FormalDeformation b) (k : ℕ) :
    Matrix ι ι R :=
  Matrix.of fun i j ↦ b.repr (ν.term k (b i) (b i)) j

@[simp] theorem FormalDeformation.structureCoeff_apply (ν : FormalDeformation b) (k : ℕ)
    (i j : ι) : ν.structureCoeff k i j = b.repr (ν.term k (b i) (b i)) j := by
  simp [structureCoeff]

@[simp] theorem FormalDeformation.structureCoeff_zero (ν : FormalDeformation b) :
    ν.structureCoeff 0 = structureMatrix b := by
  ext i j; simp [structureMatrix_apply]

/-- Structure matrix in $M_\iota(R[[t]])$ induced by a formal evolution deformation. -/
noncomputable def FormalDeformation.powerSeriesMatrix (ν : FormalDeformation b) :
    Matrix ι ι (PowerSeries R) :=
  Matrix.of fun i j ↦ PowerSeries.mk fun k ↦ ν.structureCoeff k i j

/-- Carrier type of $A[[t]]$ equipped with the deformed multiplication $\nu_t$ (Remark 3.2(4)). -/
@[ext]
structure DeformedAlgebra (_ν : FormalDeformation b) where
  /-- Underlying formal power series in $A[[t]]$. -/
  toSeries : FormalSeriesModule R A

/-- Zero element of `DeformedAlgebra ν`. -/
instance instZeroDeformedAlgebra (ν : FormalDeformation b) : Zero (DeformedAlgebra ν) :=
  ⟨⟨0⟩⟩
/-- Addition on `DeformedAlgebra ν`. -/
instance instAddDeformedAlgebra (ν : FormalDeformation b) : Add (DeformedAlgebra ν) :=
  ⟨fun u v ↦ ⟨u.toSeries + v.toSeries⟩⟩
/-- Negation on `DeformedAlgebra ν`. -/
instance instNegDeformedAlgebra (ν : FormalDeformation b) : Neg (DeformedAlgebra ν) :=
  ⟨fun u ↦ ⟨-u.toSeries⟩⟩
/-- Subtraction on `DeformedAlgebra ν`. -/
instance instSubDeformedAlgebra (ν : FormalDeformation b) : Sub (DeformedAlgebra ν) :=
  ⟨fun u v ↦ ⟨u.toSeries - v.toSeries⟩⟩

/-- Additive group structure on `DeformedAlgebra ν`. -/
instance instAddCommGroupDeformedAlgebra (ν : FormalDeformation b) :
    AddCommGroup (DeformedAlgebra ν) where
  add_assoc a c d := DeformedAlgebra.ext <| add_assoc a.toSeries c.toSeries d.toSeries
  zero_add a := DeformedAlgebra.ext <| zero_add a.toSeries
  add_zero a := DeformedAlgebra.ext <| add_zero a.toSeries
  nsmul n a := ⟨n • a.toSeries⟩
  nsmul_zero a := DeformedAlgebra.ext <| zero_smul ℕ a.toSeries
  nsmul_succ n a := DeformedAlgebra.ext <| succ_nsmul a.toSeries n
  zsmul n a := ⟨n • a.toSeries⟩
  zsmul_zero' a := DeformedAlgebra.ext <| zero_smul ℤ a.toSeries
  zsmul_succ' n a := DeformedAlgebra.ext <| SubNegMonoid.zsmul_succ' n a.toSeries
  zsmul_neg' n a := DeformedAlgebra.ext <| SubNegMonoid.zsmul_neg' n a.toSeries
  neg_add_cancel a := DeformedAlgebra.ext <| neg_add_cancel a.toSeries
  add_comm a c := DeformedAlgebra.ext <| add_comm a.toSeries c.toSeries
  sub_eq_add_neg a c := DeformedAlgebra.ext <| sub_eq_add_neg a.toSeries c.toSeries

/-- $R[[t]]$-module structure on `DeformedAlgebra ν`. -/
noncomputable instance instModuleDeformedAlgebra (ν : FormalDeformation b) :
    Module (PowerSeries R) (DeformedAlgebra ν) where
  smul f u := ⟨f • u.toSeries⟩
  one_smul u := DeformedAlgebra.ext <| one_smul (PowerSeries R) u.toSeries
  mul_smul f g u := DeformedAlgebra.ext <| mul_smul f g u.toSeries
  smul_zero f := DeformedAlgebra.ext <| smul_zero f
  smul_add f u v := DeformedAlgebra.ext <| smul_add f u.toSeries v.toSeries
  add_smul f g u := DeformedAlgebra.ext <| add_smul f g u.toSeries
  zero_smul u := DeformedAlgebra.ext <| zero_smul (PowerSeries R) u.toSeries

/-- Canonical $R[[t]]$-linear isomorphism identifying `DeformedAlgebra ν` with
`FormalSeriesModule R A`. -/
def DeformedAlgebra.seriesEquiv (ν : FormalDeformation b) :
    DeformedAlgebra ν ≃ₗ[PowerSeries R] FormalSeriesModule R A where
  toFun := DeformedAlgebra.toSeries
  invFun u := ⟨u⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Multiplication on `DeformedAlgebra ν` given by $\nu_t$. -/
noncomputable instance instMulDeformedAlgebra (ν : FormalDeformation b) :
    Mul (DeformedAlgebra ν) :=
  ⟨fun u v ↦ ⟨ν.mulSeries u.toSeries v.toSeries⟩⟩

/-- Non-unital non-associative ring structure on `DeformedAlgebra ν`. -/
noncomputable instance instNonUnitalNonAssocRingDeformedAlgebra
    (ν : FormalDeformation b) :
    NonUnitalNonAssocRing (DeformedAlgebra ν) where
  toAddCommGroup := instAddCommGroupDeformedAlgebra ν
  left_distrib a c d :=
    DeformedAlgebra.ext <| map_add (ν.mulSeries a.toSeries) c.toSeries d.toSeries
  right_distrib a c d := DeformedAlgebra.ext <| by
    change ν.mulSeries (a.toSeries + c.toSeries) d.toSeries =
      ν.mulSeries a.toSeries d.toSeries + ν.mulSeries c.toSeries d.toSeries
    simp
  zero_mul a := DeformedAlgebra.ext <| by
    change ν.mulSeries 0 a.toSeries = 0
    simp
  mul_zero a := DeformedAlgebra.ext <| map_zero (ν.mulSeries a.toSeries)

/-- Commutativity of multiplication on `DeformedAlgebra ν` when `ι` is finite. -/
theorem DeformedAlgebra.mul_comm [Finite ι] (ν : FormalDeformation b)
    (u v : DeformedAlgebra ν) : u * v = v * u := by
  have := Fintype.ofFinite ι
  have hcomm_term : ∀ k : ℕ, ∀ x y : A, ν.term k x y = ν.term k y x := fun k x y ↦ by
    have hcoc := mem_cocycleSubmodule_iff.mp (ν.term_mem_cocycleSubmodule k)
    rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij; rw [_root_.mul_comm]
    · rw [hcoc i j hij, hcoc j i (Ne.symm hij), smul_zero, smul_zero]
  apply DeformedAlgebra.ext
  change ν.mulSeries u.toSeries v.toSeries = ν.mulSeries v.toSeries u.toSeries
  ext m
  rw [FormalDeformation.mulSeries, FormalSeriesModule.coeff_formalBracket,
    FormalSeriesModule.coeff_formalBracket, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun x _ ↦ ⟨(x.2.1 + x.1.2, x.2.2), (x.2.1, x.1.2)⟩)
    (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_) (fun y hy ↦ ?_)
    (fun x _ ↦ hcomm_term x.2.1 (u.toSeries.coeff x.2.2) (v.toSeries.coeff x.1.2))
  · rcases x with ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    rcases hx with ⟨hp, hq⟩
    exact ⟨by omega, trivial⟩
  · rcases x with ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩
    rcases y with ⟨⟨p1', p2'⟩, ⟨q1', q2'⟩⟩
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
    rcases hx with ⟨hp, hq⟩
    rcases hy with ⟨hp', hq'⟩
    simp only [Sigma.mk.injEq, Prod.mk.injEq] at hxy
    rcases hxy with ⟨⟨_, hq2⟩, hrest⟩
    have hEq : q1 = q1' ∧ p2 = p2' := by simpa using hrest
    rcases hEq with ⟨rfl, rfl⟩
    subst hq2
    have hp1 : p1 = p1' := by omega
    subst hp1; rfl
  · rcases y with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hy
    rcases hy with ⟨ha, hb⟩
    refine ⟨⟨(b1 + a2, b2), (b1, a2)⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨by omega, trivial⟩
    · simp [hb]

/-- Scalar-tower compatibility on `DeformedAlgebra ν`. -/
instance instIsScalarTowerDeformedAlgebra (ν : FormalDeformation b) :
    IsScalarTower (PowerSeries R) (DeformedAlgebra ν) (DeformedAlgebra ν) :=
  ⟨fun f u v ↦ DeformedAlgebra.ext <| by
    change ν.mulSeries (f • u.toSeries) v.toSeries = f • ν.mulSeries u.toSeries v.toSeries
    rw [map_smul, LinearMap.smul_apply]⟩

/-- Scalar commutativity on `DeformedAlgebra ν`. -/
instance instSMulCommClassDeformedAlgebra (ν : FormalDeformation b) :
    SMulCommClass (PowerSeries R) (DeformedAlgebra ν) (DeformedAlgebra ν) :=
  ⟨fun f u v ↦ DeformedAlgebra.ext <| by
    change f • ν.mulSeries u.toSeries v.toSeries = ν.mulSeries u.toSeries (f • v.toSeries)
    rw [map_smul]⟩

/-- A formal evolution deformation defines an evolution $R[[t]]$-algebra structure on $A[[t]]$
with the same natural basis (Remark 3.2(4)). -/
theorem isEvolutionAlgebra_deformedAlgebra [Finite ι] (ν : FormalDeformation b) :
    IsEvolutionAlgebra (PowerSeries R) (DeformedAlgebra ν) := by
  have := Fintype.ofFinite ι
  let B : Module.Basis ι (PowerSeries R) (DeformedAlgebra ν) :=
    (formalBasis b).map (DeformedAlgebra.seriesEquiv ν).symm
  refine IsEvolutionAlgebra.of_basis B fun i j hij ↦ DeformedAlgebra.ext ?_
  change ν.mulSeries (formalBasis b i) (formalBasis b j) = 0
  rw [formalBasis_apply, formalBasis_apply]
  exact ν.natural i j hij

end FormalDeformationAPI

end FormalDeformations

/-! ### 2. Formal isomorphisms and equivalence of deformations -/

section EquivalenceOfDeformations

section FormalIsoCarriers

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

private theorem seriesLinearMap_comp (φ ψ : ℕ → Module.End R A) :
    (FormalSeriesModule.seriesLinearMap φ).comp (FormalSeriesModule.seriesLinearMap ψ) =
      FormalSeriesModule.seriesLinearMap
        (fun m ↦ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, (φ p.1).comp (ψ p.2)) := by
  ext u m
  simp only [LinearMap.comp_apply, FormalSeriesModule.coeff_seriesLinearMap, LinearMap.sum_apply]
  calc
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        φ p.1 (∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, ψ q.1 (u.coeff q.2))
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, φ p.1 (ψ q.1 (u.coeff q.2)) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp [map_sum]
    _ = ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m,
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal a.1, φ p.1 (ψ p.2 (u.coeff a.2)) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij
          (fun x _ ↦ ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩)
          (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
        · rcases x with ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩
          simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
          rcases hx with ⟨hp, hq⟩
          exact ⟨by omega, trivial⟩
        · rcases x with ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩
          rcases y with ⟨⟨r1, r2⟩, ⟨s1, s2⟩⟩
          simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
          rcases hx with ⟨hp, hq⟩
          rcases hy with ⟨hr, hs⟩
          simp only [Sigma.mk.injEq, Prod.mk.injEq] at hxy
          rcases hxy with ⟨⟨_, hq2⟩, hrest⟩
          have hEq : p1 = r1 ∧ q1 = s1 := by simpa using hrest
          rcases hEq with ⟨rfl, rfl⟩
          subst hq2
          have hp2 : p2 = r2 := by omega
          subst hp2; rfl
        · rcases y with ⟨⟨a1, a2⟩, ⟨p1, p2⟩⟩
          simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hy
          rcases hy with ⟨ha, hp⟩
          refine ⟨⟨(p1, p2 + a2), (p2, a2)⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal]
            exact ⟨by omega, trivial⟩
          · simp [hp]

variable (R A) in
/-- A formal isomorphism $\phi_t = \mathrm{Id} + t \phi_1 + t^2 \phi_2 + \dots$ on $A[[t]]$. -/
@[ext]
structure FormalIso where
  /-- Linear coefficient $\phi_k \in \mathrm{End}_R(A)$ of $t^k$. -/
  term : ℕ → Module.End R A
  /-- Zeroth-order term is the identity on $A$. -/
  term_zero : term 0 = LinearMap.id

/-- Induced $R[[t]]$-linear endomorphism of $A[[t]]$. -/
noncomputable def FormalIso.applySeries (φ : FormalIso R A) :
    FormalSeriesModule R A →ₗ[PowerSeries R] FormalSeriesModule R A :=
  FormalSeriesModule.seriesLinearMap φ.term

@[simp] theorem FormalIso.applySeries_inl_coeff (φ : FormalIso R A) (u : A) (m : ℕ) :
    (φ.applySeries (FormalSeriesModule.inl (R := R) u)).coeff m = φ.term m u := by
  rw [applySeries, FormalSeriesModule.coeff_seriesLinearMap_inl]

variable (R A) in
/-- Identity formal isomorphism $\mathrm{Id}$. -/
def FormalIso.refl : FormalIso R A where
  term k := if k = 0 then LinearMap.id else 0
  term_zero := rfl

@[simp] theorem FormalIso.applySeries_refl :
    (FormalIso.refl R A).applySeries = LinearMap.id := by
  ext u m
  rw [FormalIso.applySeries, FormalSeriesModule.coeff_seriesLinearMap,
    Finset.sum_eq_single (0, m)]
  · simp [FormalIso.refl]
  · rintro ⟨p, q⟩ hpq hne
    have hp : p ≠ 0 := fun h0 ↦ hne (by
      have hm := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq; ext <;> omega)
    simp [FormalIso.refl, hp]
  · intro hm; exact (hm (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add m))).elim

/-- Composition $\phi_t \circ \psi_t$ of formal isomorphisms. -/
def FormalIso.comp (φ ψ : FormalIso R A) : FormalIso R A where
  term m := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, (φ.term p.1).comp (ψ.term p.2)
  term_zero := by simp [φ.term_zero, ψ.term_zero]

@[simp] theorem FormalIso.applySeries_comp (φ ψ : FormalIso R A) :
    (φ.comp ψ).applySeries = φ.applySeries.comp ψ.applySeries :=
  (seriesLinearMap_comp φ.term ψ.term).symm

private def leftInvTerm (φ : ℕ → Module.End R A) : ℕ → Module.End R A
  | 0 => LinearMap.id
  | n + 1 => - ∑ i : Fin (n + 1), (leftInvTerm φ i.val).comp (φ (n + 1 - i.val))
termination_by k => k
decreasing_by exact i.isLt

private def rightInvTerm (φ : ℕ → Module.End R A) : ℕ → Module.End R A
  | 0 => LinearMap.id
  | n + 1 => - ∑ i : Fin (n + 1), (φ (n + 1 - i.val)).comp (rightInvTerm φ i.val)
termination_by k => k
decreasing_by exact i.isLt

private theorem leftInvTerm_mul (φ : FormalIso R A) :
    (FormalSeriesModule.seriesLinearMap (leftInvTerm φ.term)).comp φ.applySeries =
      LinearMap.id := by
  rw [FormalIso.applySeries, seriesLinearMap_comp, ← FormalIso.applySeries_refl]
  congr 1
  funext m
  cases m with
  | zero => simp [leftInvTerm, φ.term_zero, FormalIso.refl]
  | succ n =>
    simp only [FormalIso.refl, Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (leftInvTerm φ.term i).comp (φ.term j)), Finset.sum_range_succ]
    rw [Nat.sub_self, φ.term_zero, LinearMap.comp_id, leftInvTerm,
      ← Fin.sum_univ_eq_sum_range]
    exact add_neg_cancel
      (∑ i : Fin (n + 1), (leftInvTerm φ.term i.val).comp (φ.term (n + 1 - i.val)))

private theorem rightInvTerm_mul (φ : FormalIso R A) :
    φ.applySeries.comp (FormalSeriesModule.seriesLinearMap (rightInvTerm φ.term)) =
      LinearMap.id := by
  rw [FormalIso.applySeries, seriesLinearMap_comp, ← FormalIso.applySeries_refl]
  congr 1
  funext m
  cases m with
  | zero => simp [rightInvTerm, φ.term_zero, FormalIso.refl]
  | succ n =>
    simp only [FormalIso.refl, Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun p ↦ (φ.term p.1).comp (rightInvTerm φ.term p.2))]
    have hsymm :
        (∑ i ∈ Finset.range (n + 2), (φ.term i).comp (rightInvTerm φ.term (n + 1 - i))) =
          ∑ j ∈ Finset.range (n + 2), (φ.term (n + 1 - j)).comp (rightInvTerm φ.term j) :=
      Finset.sum_range_reflect
        (fun i ↦ (φ.term i).comp (rightInvTerm φ.term (n + 1 - i))) (n + 2)
        |>.symm.trans <| Finset.sum_congr rfl fun j hj ↦ by
          have hlt : j < n + 2 := Finset.mem_range.mp hj
          rw [show n + 2 - 1 - j = n + 1 - j by omega,
            show n + 1 - (n + 1 - j) = j by omega]
    rw [hsymm, Finset.sum_range_succ, Nat.sub_self, φ.term_zero, LinearMap.id_comp, rightInvTerm,
      ← Fin.sum_univ_eq_sum_range]
    exact add_neg_cancel
      (∑ i : Fin (n + 1), (φ.term (n + 1 - i.val)).comp (rightInvTerm φ.term i.val))

/-- Formal inverse $\phi_t^{-1}$ of a formal isomorphism $\phi_t$ (Remark 3.7). -/
def FormalIso.inv (φ : FormalIso R A) : FormalIso R A where
  term := leftInvTerm φ.term
  term_zero := by simp [leftInvTerm]

@[simp] theorem FormalIso.inv_term_one (φ : FormalIso R A) :
    φ.inv.term 1 = -φ.term 1 := by
  change leftInvTerm φ.term (0 + 1) = -φ.term 1
  rw [leftInvTerm]
  simp [leftInvTerm]

theorem FormalIso.inv_comp (φ : FormalIso R A) :
    φ.inv.applySeries.comp φ.applySeries = LinearMap.id :=
  leftInvTerm_mul φ

theorem FormalIso.comp_inv (φ : FormalIso R A) :
    φ.applySeries.comp φ.inv.applySeries = LinearMap.id := by
  have hL : φ.inv.applySeries.comp φ.applySeries = LinearMap.id := leftInvTerm_mul φ
  have hR := rightInvTerm_mul φ
  have heq : φ.inv.applySeries = FormalSeriesModule.seriesLinearMap (rightInvTerm φ.term) := calc
    φ.inv.applySeries = φ.inv.applySeries.comp LinearMap.id := rfl
    _ = φ.inv.applySeries.comp
        (φ.applySeries.comp (FormalSeriesModule.seriesLinearMap (rightInvTerm φ.term))) := by
      rw [hR]
    _ = (φ.inv.applySeries.comp φ.applySeries).comp
        (FormalSeriesModule.seriesLinearMap (rightInvTerm φ.term)) :=
      (LinearMap.comp_assoc _ _ _).symm
    _ = FormalSeriesModule.seriesLinearMap (rightInvTerm φ.term) := by
      rw [hL, LinearMap.id_comp]
  rw [heq]
  exact hR

/-- Every formal isomorphism $\phi_t = \mathrm{Id} + t \phi_1 + \dots$ yields an invertible
$R[[t]]$-linear automorphism of $A[[t]]$ (Remark 3.7). -/
noncomputable def FormalIso.toLinearEquiv (φ : FormalIso R A) :
    FormalSeriesModule R A ≃ₗ[PowerSeries R] FormalSeriesModule R A :=
  LinearEquiv.ofLinearMap φ.applySeries φ.inv.applySeries (FormalIso.comp_inv φ)
    (FormalIso.inv_comp φ)

end FormalIsoCarriers

section DeformationEquiv

variable {ι R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] {b : Module.Basis ι R A}

/-- Equivalence $\nu_t \cong_{\phi_t} \lambda_t$ of two formal evolution deformations via a fixed
formal isomorphism $\phi_t$ (Definition 3.6, Equation (3.2)). -/
def DeformationEquivVia (ν lam : FormalDeformation b) (φ : FormalIso R A) : Prop :=
  ∀ u v : A,
    φ.applySeries
      (ν.mulSeries (FormalSeriesModule.inl (R := R) u) (FormalSeriesModule.inl (R := R) v)) =
      lam.mulSeries (φ.applySeries (FormalSeriesModule.inl (R := R) u))
        (φ.applySeries (FormalSeriesModule.inl (R := R) v))

/-- Equivalence of Equations (3.2) and (3.3) in Definition 3.6: $\nu_t \cong_{\phi_t} \lambda_t$
holds on all $u, v \in A$ if and only if it holds on all natural basis pairs $(b_i, b_j)$. -/
theorem deformationEquivVia_iff_basis [Finite ι] (ν lam : FormalDeformation b)
    (φ : FormalIso R A) :
    DeformationEquivVia ν lam φ ↔
      ∀ i j : ι,
        φ.applySeries
          (ν.mulSeries (FormalSeriesModule.inl (R := R) (b i))
            (FormalSeriesModule.inl (R := R) (b j))) =
          lam.mulSeries (φ.applySeries (FormalSeriesModule.inl (R := R) (b i)))
            (φ.applySeries (FormalSeriesModule.inl (R := R) (b j))) := by
  have := Fintype.ofFinite ι
  refine ⟨fun h i j ↦ h (b i) (b j), fun h u v ↦ ?_⟩
  have hinl : ∀ r : R, ∀ x : A,
      FormalSeriesModule.inl (R := R) (r • x) =
        PowerSeries.C r • FormalSeriesModule.inl (R := R) x := fun r x ↦ by
    ext k
    rw [FormalSeriesModule.coeff_smul_inl]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk, PowerSeries.coeff_C]
  rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [map_sum, hinl, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h j i]

/-- Full $R[[t]]$-algebra intertwining on $A[[t]]$ from `DeformationEquivVia`. -/
theorem DeformationEquivVia.applySeries_mulSeries [Finite ι] {ν lam : FormalDeformation b}
    {φ : FormalIso R A} (h : DeformationEquivVia ν lam φ) (U V : FormalSeriesModule R A) :
    φ.applySeries (ν.mulSeries U V) =
      lam.mulSeries (φ.applySeries U) (φ.applySeries V) := by
  have := Fintype.ofFinite ι
  rw [← (formalBasis b).sum_repr U, ← (formalBasis b).sum_repr V]
  simp only [formalBasis_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h (b j) (b i)]

/-- Equivalence of two formal evolution deformations $\nu_t$ and $\lambda_t$ (Definition 3.6). -/
def DeformationEquiv (ν lam : FormalDeformation b) : Prop :=
  ∃ φ : FormalIso R A, DeformationEquivVia ν lam φ

theorem deformationEquiv_iff (ν lam : FormalDeformation b) :
    DeformationEquiv ν lam ↔ ∃ φ : FormalIso R A, DeformationEquivVia ν lam φ :=
  Iff.rfl

theorem DeformationEquiv.refl (ν : FormalDeformation b) : DeformationEquiv ν ν :=
  ⟨FormalIso.refl R A, fun _ _ ↦ by simp⟩

theorem DeformationEquiv.symm [Finite ι] {ν lam : FormalDeformation b}
    (h : DeformationEquiv ν lam) : DeformationEquiv lam ν := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.inv, fun u v ↦ ?_⟩
  have h1 := hφ.applySeries_mulSeries
    (φ.inv.applySeries (FormalSeriesModule.inl (R := R) u))
    (φ.inv.applySeries (FormalSeriesModule.inl (R := R) v))
  have hcomp := FormalIso.comp_inv φ
  have hinv := FormalIso.inv_comp φ
  have happ : ∀ x : FormalSeriesModule R A, φ.applySeries (φ.inv.applySeries x) = x :=
    fun x ↦ congrArg (fun f ↦ f x) hcomp
  have happ' : ∀ x : FormalSeriesModule R A, φ.inv.applySeries (φ.applySeries x) = x :=
    fun x ↦ congrArg (fun f ↦ f x) hinv
  rw [happ, happ] at h1
  exact (congrArg φ.inv.applySeries h1).symm.trans (happ' _)

theorem DeformationEquiv.trans [Finite ι] {ν₁ ν₂ ν₃ : FormalDeformation b}
    (h₁₂ : DeformationEquiv ν₁ ν₂) (h₂₃ : DeformationEquiv ν₂ ν₃) :
    DeformationEquiv ν₁ ν₃ := by
  obtain ⟨φ, hφ⟩ := h₁₂
  obtain ⟨ψ, hψ⟩ := h₂₃
  refine ⟨ψ.comp φ, fun u v ↦ ?_⟩
  simp only [FormalIso.applySeries_comp, LinearMap.comp_apply]
  rw [hφ u v]
  exact hψ.applySeries_mulSeries _ _

/-- `DeformationEquiv` is an equivalence relation on `FormalDeformation b`. -/
theorem deformationEquiv_equivalence [Finite ι] :
    Equivalence (DeformationEquiv (b := b)) :=
  ⟨DeformationEquiv.refl, DeformationEquiv.symm, DeformationEquiv.trans⟩

/-- A formal deformation $\nu_t$ is trivial if it is equivalent to the undeformed multiplication
$\mu$ (Definition 3.10). -/
def IsTrivialDeformation (b : Module.Basis ι R A) (hb : IsNaturalBasis b)
    (ν : FormalDeformation b) : Prop :=
  DeformationEquiv ν (FormalDeformation.undeformed b hb)

theorem isTrivialDeformation_iff (b : Module.Basis ι R A) (hb : IsNaturalBasis b)
    (ν : FormalDeformation b) :
    IsTrivialDeformation b hb ν ↔ DeformationEquiv ν (FormalDeformation.undeformed b hb) :=
  Iff.rfl

/-- Every nontrivial first-order formal evolution deformation has nonzero infinitesimal $\nu_1$
and hence is a truncated deformation of order $1$. -/
theorem FormalDeformation.isOfOrder_one_of_isFirstOrder_not_trivial
    {b : Module.Basis ι R A} (hb : IsNaturalBasis b)
    {ν : FormalDeformation b} (hfo : ν.IsFirstOrder)
    (hntriv : ¬ IsTrivialDeformation b hb ν) : ν.IsOfOrder 1 := by
  refine ⟨fun k hk ↦ hfo k (by omega), fun h1 ↦ hntriv ?_⟩
  have heq : ν = FormalDeformation.undeformed b hb := by
    refine FormalDeformation.ext (funext fun k ↦ ?_)
    rcases k with _ | _ | k
    · exact ν.term_zero
    · exact h1
    · exact hfo (k + 2) (by omega)
  rw [isTrivialDeformation_iff, heq]
  exact DeformationEquiv.refl _

end DeformationEquiv

end EquivalenceOfDeformations

end Papers.arxiv_2512_07002
