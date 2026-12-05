module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Anitchéou, Sylvain Attan,
   "Representations of weighted Rota-Baxter Jacobi-Jordan algebras", arXiv:2508.09394,
   https://arxiv.org/abs/2508.09394. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2508_09394.Representations

/-!
# Rota–Baxter Paired Operators on Jacobi–Jordan Algebras

This module formalizes Section 3 of Jules Anitchéou and Sylvain Attan,
*Representations of weighted Rota-Baxter Jacobi-Jordan algebras* (`arXiv:2508.09394v1`):

1. **Weighted Rota–Baxter paired operators**: Definition 3.1 and
   Proposition 3.2, characterizing a `w`-weighted Rota–Baxter paired operator
   `(I, T)` on `((A, *), (V, ρ))` as a `w`-weighted Rota–Baxter Jacobi–Jordan algebra `(A, I)`
   together with a representation `(V, T)` of `(A, I)`.
2. **Deformed direct sum `(A ⊕ A)_w` and representation `(V ⊕ V, ρ_w)`**: Proposition 3.3,
equipping `A × A` with `(x, x') *_w (y, y') = (x * y, x * y' + x' * y +
   w • (x' * y'))` and `V × V` with `ρ_w (x, y) (u, v) = (ρ x u, ρ x v + ρ y u + w • ρ y v)`.
3. **Four-fold semidirect product `(A ⊕ A ⊕ V ⊕ V)_w` and graph characterization**: Proposition 3.4
   and Proposition 3.5, proving that `(I, T)` is a `w`-weighted Rota–Baxter paired operator if and
   only if its graph `{(I x, x, T u, u) | x ∈ A, u ∈ V}` is a Jacobi–Jordan subalgebra of
   `(A ⊕ A ⊕ V ⊕ V)_w`.

## Main declarations

- `Papers.arxiv_2508_09394.IsPairedRotaBaxterOp`,
  `Papers.arxiv_2508_09394.isPairedRotaBaxterOp_iff`,
  `Papers.arxiv_2508_09394.prop_isPairedRotaBaxterOp_iff`
- `Papers.arxiv_2508_09394.DeformedDoubleAlg`,
  `Papers.arxiv_2508_09394.DeformedDoubleAlg.instIsJacobiJordan`,
  `Papers.arxiv_2508_09394.deformedDoubleRep`,
  `Papers.arxiv_2508_09394.prop_deformedDouble_isJacobiJordan_and_rep`
- `Papers.arxiv_2508_09394.PairedSemidirectAlg`,
  `Papers.arxiv_2508_09394.prop_pairedSemidirect_isJacobiJordan`,
  `Papers.arxiv_2508_09394.pairedOpGraph`,
  `Papers.arxiv_2508_09394.prop_isPairedRotaBaxterOp_iff_isSubalgebra_graph`

## Source correspondence

- Source file: `Art3_Corrig__.tex` (`arXiv:2508.09394v1`,
  Section 3 `\label{s3}`).
- Definition 3.1 and Proposition 3.2:
  `IsPairedRotaBaxterOp`, `prop_isPairedRotaBaxterOp_iff`.
- Proposition 3.3: `DeformedDoubleAlg`, `deformedDoubleRep`,
  `prop_deformedDouble_isJacobiJordan_and_rep`.
- Proposition 3.4: `PairedSemidirectAlg`, `prop_pairedSemidirect_isJacobiJordan`.
- Proposition 3.5: `pairedOpGraph`, `prop_isPairedRotaBaxterOp_iff_isSubalgebra_graph`.

## Formalization notes

- Proposition 3.3 (`\label{ds}`, `Art3_Corrig__.tex:556`): the second component of
  `(x, x') *_λ (y, y')` is printed as `x * y' + x * y' + λ (x' * y')` rather than
  `x * y' + x' * y + λ (x' * y')`; `DeformedDoubleAlg` uses the symmetric formula from the paper's
  proof and Proposition 3.4 (see `Papers/arxiv_2508_09394/README.md`, `## Formalization Notes`).
- Proposition 3.5 (`Art3_Corrig__.tex:632`): `x ∈ g` denotes `x ∈ A`.
-/

public section

namespace Papers.arxiv_2508_09394

/-! ### 1. Definition 3.1 and Proposition 3.2 -/

section PairedDefinitions

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Definition 3.1: a pair `(I, T)` of `R`-linear maps `I : A →ₗ[R] A` and
`T : V →ₗ[R] V` forms `w`-weighted Rota–Baxter paired operators for `((A, *), (V, ρ))` if `I`
satisfies the `w`-weighted Rota–Baxter identity on `A` and `(I, T)` satisfies the module
Rota–Baxter identity with respect to `ρ`. -/
def IsPairedRotaBaxterOp (w : R) (ρ : A →ₗ[R] Module.End R V)
    (I : A →ₗ[R] A) (T : V →ₗ[R] V) : Prop :=
  (∀ x y : A, I x * I y = I (I x * y + x * I y + w • (x * y))) ∧
    ∀ (x : A) (u : V), ρ (I x) (T u) = T (ρ (I x) u + ρ x (T u) + w • ρ x u)

/-- Simplification characterization of `IsPairedRotaBaxterOp`. -/
@[simp, grind =]
theorem isPairedRotaBaxterOp_iff (w : R) (ρ : A →ₗ[R] Module.End R V)
    (I : A →ₗ[R] A) (T : V →ₗ[R] V) :
    IsPairedRotaBaxterOp w ρ I T ↔
      (∀ x y : A, I x * I y = I (I x * y + x * I y + w • (x * y))) ∧
        ∀ (x : A) (u : V), ρ (I x) (T u) = T (ρ (I x) u + ρ x (T u) + w • ρ x u) :=
  Iff.rfl

/-- Proposition 3.2: `(I, T)` is a `w`-weighted Rota–Baxter paired operator if
and only if `(A, I)` is a `w`-weighted Rota–Baxter Jacobi–Jordan algebra and `(V, T)` is a
representation of `(A, I)`. -/
theorem prop_isPairedRotaBaxterOp_iff [IsJacobiJordan A]
    (w : R) {ρ : A →ₗ[R] Module.End R V} (hρ : JacobiJordan.IsRep ρ)
    (I : A →ₗ[R] A) (T : V →ₗ[R] V) :
    IsPairedRotaBaxterOp w ρ I T ↔
      (IsJacobiJordan A ∧ IsWeightedRotaBaxterOp w I) ∧
        IsRBJacobiJordanRep w I ρ T := by
  refine ⟨fun ⟨hI, hT⟩ ↦ ⟨⟨inferInstance, hI⟩, ⟨hρ, hT⟩⟩,
    fun ⟨⟨_, hI⟩, ⟨_, hT⟩⟩ ↦ ⟨hI, hT⟩⟩

end PairedDefinitions

/-! ### 2. Deformed direct sum `(A ⊕ A)_w` and representation `(V ⊕ V, ρ_w)` (Prop. 3.3) -/

/-- Type synonym equipping `A × A` with the `w`-deformed direct sum multiplication
`(x, x') *_w (y, y') = (x * y, x * y' + x' * y + w • (x' * y'))` from Proposition 3.3. -/
@[expose] def DeformedDoubleAlg {R A : Type*} (_w : R) : Type _ :=
  A × A

namespace DeformedDoubleAlg

section OfProd

variable {R : Type*} (A : Type*)

/-- Canonical equivalence between `A × A` and `DeformedDoubleAlg w`. -/
@[expose] def ofProd (w : R) :
    A × A ≃ DeformedDoubleAlg (A := A) w :=
  Equiv.refl (A × A)

end OfProd

section AddCommGroup

variable {R A : Type*} [AddCommGroup A] {w : R}

instance instAddCommGroup : AddCommGroup (DeformedDoubleAlg (A := A) w) :=
  inferInstanceAs (AddCommGroup (A × A))

@[simp, grind =]
theorem symm_zero : (ofProd A w).symm 0 = 0 :=
  rfl

@[simp, grind =]
theorem symm_add (p q : DeformedDoubleAlg (A := A) w) :
    (ofProd A w).symm (p + q) = (ofProd A w).symm p + (ofProd A w).symm q :=
  rfl

end AddCommGroup

section Ring

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A] {w : R}

instance instModule : Module R (DeformedDoubleAlg (A := A) w) :=
  inferInstanceAs (Module R (A × A))

instance instMul : Mul (DeformedDoubleAlg (A := A) w) where
  mul p q :=
    let a := (ofProd A w).symm p
    let b := (ofProd A w).symm q
    ofProd A w (a.1 * b.1, a.1 * b.2 + a.2 * b.1 + w • (a.2 * b.2))

@[simp, grind =]
theorem symm_smul (r : R) (p : DeformedDoubleAlg (A := A) w) :
    (ofProd A w).symm (r • p) = r • (ofProd A w).symm p :=
  rfl

@[simp, grind =]
theorem symm_mul (p q : DeformedDoubleAlg (A := A) w) :
    (ofProd A w).symm (p * q) =
      (((ofProd A w).symm p).1 * ((ofProd A w).symm q).1,
        ((ofProd A w).symm p).1 * ((ofProd A w).symm q).2 +
          ((ofProd A w).symm p).2 * ((ofProd A w).symm q).1 +
          w • (((ofProd A w).symm p).2 * ((ofProd A w).symm q).2)) :=
  rfl

instance instNonUnitalNonAssocCommRing :
    NonUnitalNonAssocCommRing (DeformedDoubleAlg (A := A) w) where
  left_distrib p q r := (ofProd A w).symm.injective <| by
    refine Prod.ext ?_ ?_
    · simp [mul_add]
    · simp [mul_add, smul_add]; abel
  right_distrib p q r := (ofProd A w).symm.injective <| by
    refine Prod.ext ?_ ?_
    · simp [add_mul]
    · simp [add_mul, smul_add]; abel
  zero_mul p := (ofProd A w).symm.injective <| by ext <;> simp
  mul_zero p := (ofProd A w).symm.injective <| by ext <;> simp
  mul_comm p q := (ofProd A w).symm.injective <| by
    ext
    · exact mul_comm _ _
    · simp only [symm_mul]
      rw [mul_comm ((ofProd A w).symm p).1 ((ofProd A w).symm q).2,
        mul_comm ((ofProd A w).symm p).2 ((ofProd A w).symm q).1,
        mul_comm ((ofProd A w).symm p).2 ((ofProd A w).symm q).2]
      abel

instance instIsScalarTower [IsScalarTower R A A] :
    IsScalarTower R (DeformedDoubleAlg (A := A) w) (DeformedDoubleAlg (A := A) w) where
  smul_assoc r p q := (ofProd A w).symm.injective <| by
    ext <;> simp [smul_mul_assoc, smul_add, smul_comm w r]

instance instSMulCommClass [SMulCommClass R A A] :
    SMulCommClass R (DeformedDoubleAlg (A := A) w) (DeformedDoubleAlg (A := A) w) where
  smul_comm r p q := (ofProd A w).symm.injective <| by
    ext <;> simp [mul_smul_comm, smul_add, smul_comm w r]

/-- Proposition 3.3(1): `(A ⊕ A)_w` carries a Jacobi–Jordan algebra structure. -/
instance instIsJacobiJordan [IsJacobiJordan A] [IsScalarTower R A A] :
    IsJacobiJordan (DeformedDoubleAlg (A := A) w) where
  jacobi p q r := (ofProd A w).symm.injective <| by
    let a := (ofProd A w).symm p
    let b := (ofProd A w).symm q
    let c := (ofProd A w).symm r
    have h1 := IsJacobiJordan.jacobi a.1 b.1 c.1
    have h2 := IsJacobiJordan.jacobi a.1 b.1 c.2
    have h3 := IsJacobiJordan.jacobi a.1 b.2 c.1
    have h4 := IsJacobiJordan.jacobi a.2 b.1 c.1
    have h5 := IsJacobiJordan.jacobi a.2 b.2 c.1
    have h6 := IsJacobiJordan.jacobi a.1 b.2 c.2
    have h7 := IsJacobiJordan.jacobi a.2 b.1 c.2
    have h8 := IsJacobiJordan.jacobi a.2 b.2 c.2
    have hsum :
        ((a.1 * b.1) * c.2 + (b.1 * c.2) * a.1 + (c.2 * a.1) * b.1) +
        ((a.1 * b.2) * c.1 + (b.2 * c.1) * a.1 + (c.1 * a.1) * b.2) +
        ((a.2 * b.1) * c.1 + (b.1 * c.1) * a.2 + (c.1 * a.2) * b.1) +
        w • ((a.2 * b.2) * c.1 + (b.2 * c.1) * a.2 + (c.1 * a.2) * b.2) +
        w • ((a.1 * b.2) * c.2 + (b.2 * c.2) * a.1 + (c.2 * a.1) * b.2) +
        w • ((a.2 * b.1) * c.2 + (b.1 * c.2) * a.2 + (c.2 * a.2) * b.1) +
        (w * w) • ((a.2 * b.2) * c.2 + (b.2 * c.2) * a.2 + (c.2 * a.2) * b.2) = 0 := by
      rw [h2, h3, h4, h5, h6, h7, h8, smul_zero, smul_zero]
      abel
    refine Prod.ext ?_ ?_
    · exact h1
    · simp only [symm_add, symm_mul, symm_zero, Prod.snd_add, Prod.snd_zero]
      rw [← hsum]
      simp only [a, b, c, add_mul, smul_mul_assoc, smul_add, smul_smul]
      abel

end Ring

end DeformedDoubleAlg

section DeformedDoubleRep

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Deformed action `ρ_w (x, y) (u, v) = (ρ x u, ρ x v + ρ y u + w • ρ y v)` of `(A ⊕ A)_w` on
`V × V` from Proposition 3.3. -/
@[expose] def deformedDoubleRep (w : R) (ρ : A →ₗ[R] Module.End R V) :
    DeformedDoubleAlg (R := R) (A := A) w →ₗ[R] Module.End R (V × V) where
  toFun p :=
    let a := (DeformedDoubleAlg.ofProd A w).symm p
    { toFun := fun uv ↦ (ρ a.1 uv.1, ρ a.1 uv.2 + ρ a.2 uv.1 + w • ρ a.2 uv.2)
      map_add' := fun uv₁ uv₂ ↦ by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, map_add]
        · simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]; abel
      map_smul' := fun r uv ↦ by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, smul_comm w r,
          RingHom.id_apply] }
  map_add' p q := by
    refine LinearMap.ext fun uv ↦ Prod.ext ?_ ?_
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, DeformedDoubleAlg.symm_add, map_add,
        LinearMap.add_apply, Prod.fst_add]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, DeformedDoubleAlg.symm_add, map_add,
        LinearMap.add_apply, Prod.fst_add, Prod.snd_add, smul_add]
      abel
  map_smul' r p := by
    refine LinearMap.ext fun uv ↦ Prod.ext ?_ ?_
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, DeformedDoubleAlg.symm_smul, map_smul,
        LinearMap.smul_apply, Prod.smul_fst, RingHom.id_apply]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, DeformedDoubleAlg.symm_smul, map_smul,
        LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_add, smul_comm w r,
        RingHom.id_apply]

@[simp, grind =]
theorem deformedDoubleRep_apply (w : R) (ρ : A →ₗ[R] Module.End R V)
    (p : DeformedDoubleAlg (R := R) (A := A) w) (uv : V × V) :
    deformedDoubleRep w ρ p uv =
      (ρ ((DeformedDoubleAlg.ofProd A w).symm p).1 uv.1,
        ρ ((DeformedDoubleAlg.ofProd A w).symm p).1 uv.2 +
          ρ ((DeformedDoubleAlg.ofProd A w).symm p).2 uv.1 +
          w • ρ ((DeformedDoubleAlg.ofProd A w).symm p).2 uv.2) :=
  rfl

/-- Proposition 3.3: `(A ⊕ A)_w` is a Jacobi–Jordan algebra and
`(V ⊕ V, ρ_w)` is a representation of `(A ⊕ A)_w`. -/
theorem prop_deformedDouble_isJacobiJordan_and_rep [IsJacobiJordan A]
    [IsScalarTower R A A]
    (w : R) {ρ : A →ₗ[R] Module.End R V} (hρ : JacobiJordan.IsRep ρ) :
    IsJacobiJordan (DeformedDoubleAlg (R := R) (A := A) w) ∧
      JacobiJordan.IsRep (deformedDoubleRep w ρ) := by
  refine ⟨inferInstance, (JacobiJordan.isRep_iff _).mpr fun p q uv ↦ Prod.ext ?_ ?_⟩
  · let a := (DeformedDoubleAlg.ofProd A w).symm p
    let b := (DeformedDoubleAlg.ofProd A w).symm q
    have hrep := (JacobiJordan.isRep_iff ρ).mp hρ
    exact hrep a.1 b.1 uv.1
  · let a := (DeformedDoubleAlg.ofProd A w).symm p
    let b := (DeformedDoubleAlg.ofProd A w).symm q
    have hrep := (JacobiJordan.isRep_iff ρ).mp hρ
    simp only [deformedDoubleRep_apply, DeformedDoubleAlg.symm_mul, sub_eq_add_neg,
      Prod.snd_add, Prod.snd_neg, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_add, smul_smul]
    rw [hrep a.1 b.1 uv.2, hrep a.1 b.2 uv.1, hrep a.2 b.1 uv.1, hrep a.2 b.2 uv.1,
      hrep a.2 b.1 uv.2, hrep a.1 b.2 uv.2, hrep a.2 b.2 uv.2, mul_comm w w]
    simp only [smul_sub, smul_neg]
    abel

end DeformedDoubleRep

/-! ### 3. Four-fold semidirect product `(A ⊕ A ⊕ V ⊕ V)_w` and graph characterization -/

/-- The four-fold semidirect product `(A ⊕ A)_w ⋉_{ρ_w} (V ⊕ V)` from Proposition 3.4. -/
abbrev PairedSemidirectAlg {R A V : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
    [AddCommGroup V] [Module R V] (w : R) (ρ : A →ₗ[R] Module.End R V) : Type _ :=
  JacobiJordan.SemidirectProd (deformedDoubleRep (R := R) (A := A) (V := V) w ρ)

section GraphCharacterization

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Constructor for elements `(x, x', u, u')` of `PairedSemidirectAlg w ρ`. -/
@[expose] def mkPairedSemidirect (w : R) (ρ : A →ₗ[R] Module.End R V)
    (x x' : A) (u u' : V) : PairedSemidirectAlg w ρ :=
  JacobiJordan.SemidirectProd.ofProd (deformedDoubleRep w ρ)
    (DeformedDoubleAlg.ofProd A w (x, x'), (u, u'))

/-- Unpacking an element of `PairedSemidirectAlg w ρ` into `(x, x', u, u')`. -/
@[expose] def unpackPairedSemidirect {w : R} {ρ : A →ₗ[R] Module.End R V}
    (z : PairedSemidirectAlg w ρ) : (A × A) × (V × V) :=
  let s := (JacobiJordan.SemidirectProd.ofProd (deformedDoubleRep w ρ)).symm z
  ((DeformedDoubleAlg.ofProd A w).symm s.1, s.2)

theorem unpackPairedSemidirect_injective {w : R} {ρ : A →ₗ[R] Module.End R V} :
    Function.Injective (unpackPairedSemidirect (w := w) (ρ := ρ)) := by
  intro z₁ z₂ h
  apply (JacobiJordan.SemidirectProd.ofProd (deformedDoubleRep w ρ)).symm.injective
  refine Prod.ext ?_ (congrArg Prod.snd h)
  exact (DeformedDoubleAlg.ofProd A w).symm.injective (congrArg Prod.fst h)

@[simp, grind =]
theorem unpack_mkPairedSemidirect (w : R) (ρ : A →ₗ[R] Module.End R V)
    (x x' : A) (u u' : V) :
    unpackPairedSemidirect (mkPairedSemidirect w ρ x x' u u') = ((x, x'), (u, u')) :=
  rfl

/-- Explicit product law in `PairedSemidirectAlg w ρ` matching Proposition 3.4. -/
theorem unpack_mul_mkPairedSemidirect (w : R) (ρ : A →ₗ[R] Module.End R V)
    (x x' y y' : A) (u u' v v' : V) :
    unpackPairedSemidirect (mkPairedSemidirect w ρ x x' u u' * mkPairedSemidirect w ρ y y' v v') =
      ((x * y, x * y' + x' * y + w • (x' * y')),
        (ρ x v + ρ y u,
          ρ x v' + ρ x' v + w • ρ x' v' + ρ y u' + ρ y' u + w • ρ y' u')) := by
  refine Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl ?_)
  simp only [unpackPairedSemidirect, mkPairedSemidirect, JacobiJordan.SemidirectProd.symm_mul,
    Prod.snd_add, Equiv.symm_apply_apply, deformedDoubleRep_apply]
  abel

/-- Proposition 3.4: `(A ⊕ A ⊕ V ⊕ V)_w` carries a Jacobi–Jordan algebra structure. -/
theorem prop_pairedSemidirect_isJacobiJordan [IsJacobiJordan A]
    [IsScalarTower R A A]
    (w : R) {ρ : A →ₗ[R] Module.End R V} (hρ : JacobiJordan.IsRep ρ) :
    IsJacobiJordan (PairedSemidirectAlg w ρ) := by
  have hrep : JacobiJordan.IsRep (deformedDoubleRep w ρ) :=
    (prop_deformedDouble_isJacobiJordan_and_rep w hρ).2
  exact JacobiJordan.SemidirectProd.isJacobiJordan_iff.mpr ⟨inferInstance, hrep⟩

/-- Graph submodule `Gr_{(I, T)} = {(I x, x, T u, u) | x ∈ A, u ∈ V}` inside
`PairedSemidirectAlg w ρ` from Proposition 3.5. -/
@[expose] def pairedOpGraph (w : R) (ρ : A →ₗ[R] Module.End R V)
    (I : A →ₗ[R] A) (T : V →ₗ[R] V) : Submodule R (PairedSemidirectAlg w ρ) where
  carrier := {z | ∃ (x : A) (u : V), z = mkPairedSemidirect w ρ (I x) x (T u) u}
  add_mem' := by
    rintro _ _ ⟨x₁, u₁, rfl⟩ ⟨x₂, u₂, rfl⟩
    refine ⟨x₁ + x₂, u₁ + u₂, unpackPairedSemidirect_injective ?_⟩
    simp only [unpackPairedSemidirect, mkPairedSemidirect, JacobiJordan.SemidirectProd.symm_add,
      Prod.fst_add, Prod.snd_add, DeformedDoubleAlg.symm_add, Equiv.symm_apply_apply, map_add]
    rfl
  zero_mem' := by
    refine ⟨0, 0, unpackPairedSemidirect_injective ?_⟩
    simp only [unpackPairedSemidirect, mkPairedSemidirect, JacobiJordan.SemidirectProd.symm_zero,
      Prod.fst_zero, Prod.snd_zero, DeformedDoubleAlg.symm_zero, Equiv.symm_apply_apply, map_zero]
    rfl
  smul_mem' := by
    rintro r _ ⟨x, u, rfl⟩
    refine ⟨r • x, r • u, unpackPairedSemidirect_injective ?_⟩
    simp only [unpackPairedSemidirect, mkPairedSemidirect, JacobiJordan.SemidirectProd.symm_smul,
      Prod.smul_fst, Prod.smul_snd, DeformedDoubleAlg.symm_smul, Equiv.symm_apply_apply, map_smul]
    rfl

/-- Proposition 3.5: `(I, T)` forms `w`-weighted Rota–Baxter paired operators if and only if
the graph `Gr_{(I, T)}` is a Jacobi–Jordan subalgebra of `(A ⊕ A ⊕ V ⊕ V)_w`. -/
theorem prop_isPairedRotaBaxterOp_iff_isSubalgebra_graph
    (w : R) (ρ : A →ₗ[R] Module.End R V) (I : A →ₗ[R] A) (T : V →ₗ[R] V) :
    IsPairedRotaBaxterOp w ρ I T ↔
      IsJacobiJordanSubalgebra (pairedOpGraph w ρ I T) := by
  constructor
  · rintro ⟨hI, hT⟩ _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    refine ⟨I x * y + x * I y + w • (x * y),
      ρ (I x) v + ρ x (T v) + w • ρ x v + (ρ (I y) u + ρ y (T u) + w • ρ y u),
      unpackPairedSemidirect_injective ?_⟩
    rw [unpack_mul_mkPairedSemidirect, unpack_mkPairedSemidirect]
    refine Prod.ext (Prod.ext (hI x y) rfl) (Prod.ext ?_ ?_)
    · dsimp only
      rw [map_add, ← hT x v, ← hT y u]
    · dsimp only
      abel
  · intro hsub
    refine ⟨fun x y ↦ ?_, fun x u ↦ ?_⟩
    · rcases hsub (mkPairedSemidirect w ρ (I x) x 0 0) ⟨x, 0, by simp⟩
          (mkPairedSemidirect w ρ (I y) y 0 0) ⟨y, 0, by simp⟩ with ⟨z, _, hz⟩
      have hmul := unpack_mul_mkPairedSemidirect w ρ (I x) x (I y) y 0 0 0 0
      have hz' := congrArg unpackPairedSemidirect hz
      rw [hmul, unpack_mkPairedSemidirect] at hz'
      have h1 := congrArg (fun s ↦ s.1.1) hz'
      have h2 := congrArg (fun s ↦ s.1.2) hz'
      dsimp only at h1 h2
      rw [← h2] at h1
      exact h1
    · rcases hsub (mkPairedSemidirect w ρ (I x) x 0 0) ⟨x, 0, by simp⟩
          (mkPairedSemidirect w ρ 0 0 (T u) u) ⟨0, u, by simp⟩ with ⟨_, v₀, hw⟩
      have hmul := unpack_mul_mkPairedSemidirect w ρ (I x) x 0 0 0 0 (T u) u
      have hw' := congrArg unpackPairedSemidirect hw
      rw [hmul, unpack_mkPairedSemidirect] at hw'
      have h3 := congrArg (fun s ↦ s.2.1) hw'
      have h4 := congrArg (fun s ↦ s.2.2) hw'
      simp only [map_zero, smul_zero, add_zero] at h3 h4
      rw [← h4] at h3
      exact h3

end GraphCharacterization

end Papers.arxiv_2508_09394
