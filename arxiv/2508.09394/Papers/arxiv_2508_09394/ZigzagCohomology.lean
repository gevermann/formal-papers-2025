module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Anitchéou, Sylvain Attan,
   "Representations of weighted Rota-Baxter Jacobi-Jordan algebras", arXiv:2508.09394,
   https://arxiv.org/abs/2508.09394. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Algebra.NonAssociative.JacobiJordan.Cohomology
public import Papers.arxiv_2508_09394.Representations

/-!
# Zigzag Cohomology of Weighted Rota–Baxter Jacobi–Jordan Algebras

This module formalizes Section 4 of Jules Anitchéou and Sylvain Attan,
*Representations of weighted Rota-Baxter Jacobi-Jordan algebras* (`arXiv:2508.09394v1`):

1. **Cochain maps `φ₁ⁿ`, `φ₂ⁿ` and compatibility**: Proposition 4.1, proving
   `\tilde{d}^0 ∘ φ₂^0 = φ₁^1 ∘ δ^0` relating the zigzag complex of `(A, *)` with coefficients in
   `(V, ρ)` to the zigzag complex of `A_I` with coefficients in `(V, \tilde{ρ})`.
2. **Low-degree Rota–Baxter zigzag complex**: the spaces `C^n_{RB}(A, V)` and `A^n_{RB}(A, V)`
   for `n = 0, 1`, differentials `d^0_{RB}`, `δ^0_{RB}`, `d^1_{RB}`, `δ^1_{RB}`, and
   Proposition 4.2, proving `d^1_{RB} ∘ δ^0_{RB} = 0`.
3. **Antiderivations, inner antiderivations, and cohomology spaces**: Definition 4.3,
Proposition 4.4, Remark 4.5, and the low-degree
   cohomology computations `H^0_{RB}(A, V) = {0}` and `H^1_{RB}(A, V) ≃ ADer(A, V) / InnADer(A, V)`.

## Main declarations

- `Papers.arxiv_2508_09394.phi1Zero`, `Papers.arxiv_2508_09394.phi2Zero`,
  `Papers.arxiv_2508_09394.phi1One`, `Papers.arxiv_2508_09394.phi2One`,
  `Papers.arxiv_2508_09394.prop_zigzag_phi_comm`
- `Papers.arxiv_2508_09394.rbZigzagD0`, `Papers.arxiv_2508_09394.rbZigzagDelta0`,
  `Papers.arxiv_2508_09394.rbZigzagD1`, `Papers.arxiv_2508_09394.rbZigzagDelta1`,
  `Papers.arxiv_2508_09394.prop_rbZigzagD1_comp_rbZigzagDelta0`
- `Papers.arxiv_2508_09394.IsRBAntiderivation`,
  `Papers.arxiv_2508_09394.rbAntiderivationSubmodule`,
  `Papers.arxiv_2508_09394.innerRBAntiderivation`,
  `Papers.arxiv_2508_09394.prop_isRBAntiderivation_inner`,
  `Papers.arxiv_2508_09394.innerRBAntiderivationSubmodule`,
  `Papers.arxiv_2508_09394.ex46_adjoint_innerRBAntiderivation`
- `Papers.arxiv_2508_09394.RBZigzagHZero`,
  `Papers.arxiv_2508_09394.thm_rbZigzagHZero_subsingleton`,
  `Papers.arxiv_2508_09394.RBZigzagHOne`,
  `Papers.arxiv_2508_09394.rbZigzagHOneEquivAntiderivQuot`

## Source correspondence

- Source file: `Art3_Corrig__.tex` (`arXiv:2508.09394v1`,
  Section 4 `\label{s4}`).
- Proposition 4.1: `phi1Zero`, `phi2Zero`, `phi1One`, `phi2One`,
  `prop_zigzag_phi_comm`.
- Proposition 4.2: `rbZigzagD0`, `rbZigzagDelta0`, `rbZigzagD1`,
  `rbZigzagDelta1`, `prop_rbZigzagD1_comp_rbZigzagDelta0`.
- Definition 4.3, Proposition 4.4, Remark 4.5, and
  Example 4.6(i): `IsRBAntiderivation`, `rbAntiderivationSubmodule`,
  `innerRBAntiderivation`, `prop_isRBAntiderivation_inner`, `innerRBAntiderivationSubmodule`,
  `rbAdjointAntiderivationSubmodule`, `rbAdjointInnerAntiderivationSubmodule`,
  `ex46_adjoint_innerRBAntiderivation`.
- Computations of `H^0_{RB}(A, V)` and `H^1_{RB}(A, V)`: `RBZigzagHZero`,
  `thm_rbZigzagHZero_subsingleton`, `RBZigzagHOne`, `rbZigzagHOneEquivAntiderivQuot`.

## Formalization notes

None for the general theory in Section 4 (in the displayed proof of Proposition 4.1 on
`Art3_Corrig__.tex:715`, `\mathcal{I}(\rho(x)v)` stands for `\mathcal{T}(\rho(x)v)`, matching the
immediately following line 720).
-/

public section

namespace Papers.arxiv_2508_09394

section ZigzagMaps

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Degree-`0` cochain map `φ₁⁰ : V →ₗ[R] V` (identity on `V`). -/
@[expose] def phi1Zero : V →ₗ[R] V :=
  LinearMap.id

@[simp, grind =]
theorem phi1Zero_apply (v : V) : (phi1Zero : V →ₗ[R] V) v = v :=
  rfl

/-- Degree-`0` cochain map `φ₂⁰ : V →ₗ[R] V` (identity on `V`). -/
@[expose] def phi2Zero : V →ₗ[R] V :=
  LinearMap.id

@[simp, grind =]
theorem phi2Zero_apply (v : V) : (phi2Zero : V →ₗ[R] V) v = v :=
  rfl

/-- Degree-`1` cochain map `φ₁¹ : (A →ₗ[R] V) →ₗ[R] (A_I →ₗ[R] V)` defined by
`φ₁¹(f)(x) = f(I x) - T(f x)`. -/
@[expose] def phi1One (w : R) (I : A →ₗ[R] A) (T : V →ₗ[R] V) :
    (A →ₗ[R] V) →ₗ[R] (NonAssocRotaBaxter.TwistedMul w I →ₗ[R] V) where
  toFun f :=
    { toFun := fun x ↦
        let a := (NonAssocRotaBaxter.TwistedMul.ofBase w I).symm x
        f (I a) - T (f a)
      map_add' := fun x y ↦ by
        simp only [NonAssocRotaBaxter.TwistedMul.symm_add, map_add]
        abel
      map_smul' := fun r x ↦ by
        simp only [NonAssocRotaBaxter.TwistedMul.symm_smul, map_smul, smul_sub, RingHom.id_apply] }
  map_add' f g := by
    ext x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
    abel
  map_smul' r f := by
    ext x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_sub,
      RingHom.id_apply]

@[simp, grind =]
theorem phi1One_apply (w : R) (I : A →ₗ[R] A) (T : V →ₗ[R] V)
    (f : A →ₗ[R] V) (x : NonAssocRotaBaxter.TwistedMul w I) :
    phi1One w I T f x =
      f (I ((NonAssocRotaBaxter.TwistedMul.ofBase w I).symm x)) -
        T (f ((NonAssocRotaBaxter.TwistedMul.ofBase w I).symm x)) :=
  rfl

/-- Degree-`1` cochain map `φ₂¹ : (A →ₗ[R] V) →ₗ[R] (A_I →ₗ[R] V)` defined by
`φ₂¹(f)(x) = f(I x) + T(f x)`. -/
@[expose] def phi2One (w : R) (I : A →ₗ[R] A) (T : V →ₗ[R] V) :
    (A →ₗ[R] V) →ₗ[R] (NonAssocRotaBaxter.TwistedMul w I →ₗ[R] V) where
  toFun f :=
    { toFun := fun x ↦
        let a := (NonAssocRotaBaxter.TwistedMul.ofBase w I).symm x
        f (I a) + T (f a)
      map_add' := fun x y ↦ by
        simp only [NonAssocRotaBaxter.TwistedMul.symm_add, map_add]
        abel
      map_smul' := fun r x ↦ by
        simp only [NonAssocRotaBaxter.TwistedMul.symm_smul, map_smul, smul_add, RingHom.id_apply] }
  map_add' f g := by
    ext x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
    abel
  map_smul' r f := by
    ext x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_add,
      RingHom.id_apply]

@[simp, grind =]
theorem phi2One_apply (w : R) (I : A →ₗ[R] A) (T : V →ₗ[R] V)
    (f : A →ₗ[R] V) (x : NonAssocRotaBaxter.TwistedMul w I) :
    phi2One w I T f x =
      f (I ((NonAssocRotaBaxter.TwistedMul.ofBase w I).symm x)) +
        T (f ((NonAssocRotaBaxter.TwistedMul.ofBase w I).symm x)) :=
  rfl

/-- Proposition 4.1: `\tilde{d}^0 ∘ φ₂^0 = φ₁^1 ∘ δ^0`. -/
theorem prop_zigzag_phi_comm (w : R) (I : A →ₗ[R] A)
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] V) :
    (JacobiJordan.zigzagD0 (tildeRep w I ρ T)).comp (phi2Zero (R := R) (V := V)) =
      (phi1One w I T).comp (JacobiJordan.zigzagDelta0 ρ) := by
  ext v x
  rfl

end ZigzagMaps

/-! ### Low-degree Rota–Baxter zigzag cochain complex (Prop. 4.2) -/

section Complex

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Degree-`0` symmetric differential `d^0_{RB} : V →ₗ[R] (A →ₗ[R] V) × V` defined by
`d^0_{RB}(v) = (d^0(v), -v)`. -/
@[expose] def rbZigzagD0 (ρ : A →ₗ[R] Module.End R V) :
    V →ₗ[R] (A →ₗ[R] V) × V where
  toFun v := (JacobiJordan.zigzagD0 ρ v, -v)
  map_add' u v := by
    apply Prod.ext
    · exact map_add (JacobiJordan.zigzagD0 ρ) u v
    · exact neg_add u v
  map_smul' r v := by
    apply Prod.ext
    · exact map_smul (JacobiJordan.zigzagD0 ρ) r v
    · exact (smul_neg r v).symm

@[simp, grind =]
theorem rbZigzagD0_apply (ρ : A →ₗ[R] Module.End R V) (v : V) :
    rbZigzagD0 ρ v = (JacobiJordan.zigzagD0 ρ v, -v) :=
  rfl

/-- Degree-`0` alternating differential `δ^0_{RB} : V →ₗ[R] (A →ₗ[R] V) × V` defined by
`δ^0_{RB}(v) = (δ^0(v), -v)`. -/
@[expose] def rbZigzagDelta0 (ρ : A →ₗ[R] Module.End R V) :
    V →ₗ[R] (A →ₗ[R] V) × V :=
  rbZigzagD0 ρ

@[simp, grind =]
theorem rbZigzagDelta0_apply (ρ : A →ₗ[R] Module.End R V) (v : V) :
    rbZigzagDelta0 ρ v = (JacobiJordan.zigzagDelta0 ρ v, -v) :=
  rfl

section DegreeOne

variable [SMulCommClass R A A] [IsScalarTower R A A]

/-- Degree-`1` symmetric differential
`d^1_{RB} : (A →ₗ[R] V) × V →ₗ[R] (A →ₗ[R] A →ₗ[R] V) × (A_I →ₗ[R] V)` defined by
`d^1_{RB}(f, v) = (d^1(f), -\tilde{d}^0(v) - φ₁^1(f))`. -/
@[expose] def rbZigzagD1 (w : R) (I : A →ₗ[R] A)
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] V) :
    (A →ₗ[R] V) × V →ₗ[R]
      (A →ₗ[R] A →ₗ[R] V) × (NonAssocRotaBaxter.TwistedMul w I →ₗ[R] V) where
  toFun p := (JacobiJordan.zigzagD1 ρ p.1,
    -JacobiJordan.zigzagD0 (tildeRep w I ρ T) p.2 - phi1One w I T p.1)
  map_add' p q := by
    apply Prod.ext
    · exact map_add (JacobiJordan.zigzagD1 ρ) p.1 q.1
    · simp only [Prod.snd_add, Prod.fst_add, map_add]
      abel
  map_smul' r p := by
    apply Prod.ext
    · exact map_smul (JacobiJordan.zigzagD1 ρ) r p.1
    · simp only [Prod.smul_snd, Prod.smul_fst, map_smul, smul_neg, smul_sub, RingHom.id_apply]

@[simp, grind =]
theorem rbZigzagD1_apply (w : R) (I : A →ₗ[R] A)
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] V) (p : (A →ₗ[R] V) × V) :
    rbZigzagD1 w I ρ T p =
      (JacobiJordan.zigzagD1 ρ p.1,
        -JacobiJordan.zigzagD0 (tildeRep w I ρ T) p.2 - phi1One w I T p.1) :=
  rfl

/-- Degree-`1` alternating differential
`δ^1_{RB} : (A →ₗ[R] V) × V →ₗ[R] (A →ₗ[R] A →ₗ[R] V) × (A_I →ₗ[R] V)` defined by
`δ^1_{RB}(f, v) = (δ^1(f), -\tilde{δ}^0(v) - φ₂^1(f))`. -/
@[expose] def rbZigzagDelta1 (w : R) (I : A →ₗ[R] A)
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] V) :
    (A →ₗ[R] V) × V →ₗ[R]
      (A →ₗ[R] A →ₗ[R] V) × (NonAssocRotaBaxter.TwistedMul w I →ₗ[R] V) where
  toFun p := (JacobiJordan.zigzagDelta1 ρ p.1,
    -JacobiJordan.zigzagDelta0 (tildeRep w I ρ T) p.2 - phi2One w I T p.1)
  map_add' p q := by
    apply Prod.ext
    · exact map_add (JacobiJordan.zigzagDelta1 ρ) p.1 q.1
    · simp only [Prod.snd_add, Prod.fst_add, map_add]
      abel
  map_smul' r p := by
    apply Prod.ext
    · exact map_smul (JacobiJordan.zigzagDelta1 ρ) r p.1
    · simp only [Prod.smul_snd, Prod.smul_fst, map_smul, smul_neg, smul_sub, RingHom.id_apply]

@[simp, grind =]
theorem rbZigzagDelta1_apply (w : R) (I : A →ₗ[R] A)
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] V) (p : (A →ₗ[R] V) × V) :
    rbZigzagDelta1 w I ρ T p =
      (JacobiJordan.zigzagDelta1 ρ p.1,
        -JacobiJordan.zigzagDelta0 (tildeRep w I ρ T) p.2 - phi2One w I T p.1) :=
  rfl

/-- Proposition 4.2: `d^1_{RB} ∘ δ^0_{RB} = 0` for any representation `(V, ρ, T)`
of `(A, I)`. -/
theorem prop_rbZigzagD1_comp_rbZigzagDelta0 {w : R} {I : A →ₗ[R] A}
    {ρ : A →ₗ[R] Module.End R V} {T : V →ₗ[R] V} (h : IsRBJacobiJordanRep w I ρ T) :
    (rbZigzagD1 w I ρ T).comp (rbZigzagDelta0 ρ) = 0 := by
  refine LinearMap.ext fun v ↦ Prod.ext ?_ ?_
  · exact LinearMap.congr_fun (JacobiJordan.zigzagD1_comp_zigzagDelta0 h.1) v
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply, rbZigzagDelta0_apply, rbZigzagD1_apply,
      Prod.snd_zero, map_neg, neg_neg]
    have hphi := LinearMap.congr_fun (prop_zigzag_phi_comm w I ρ T) v
    simp only [LinearMap.comp_apply, phi2Zero_apply] at hphi
    rw [← hphi, sub_self]

end DegreeOne

end Complex

/-! ### Antiderivations, inner antiderivations, and `H^0_{RB}`, `H^1_{RB}` -/

section Antiderivations

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Definition 4.3: a pair `(η, v) ∈ (A →ₗ[R] V) × V` is an
*antiderivation* of `(A, I)` with values in `(V, ρ, T)` if `η` is an antiderivation of `A` into
`(V, ρ)` and `η(I x) - T(η x) = T(ρ x v) - ρ(I x) v` for all `x ∈ A`. -/
@[expose] def IsRBAntiderivation (I : A →ₗ[R] A)
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] V) (p : (A →ₗ[R] V) × V) : Prop :=
  JacobiJordan.IsAntiderivation ρ p.1 ∧
    ∀ x : A, p.1 (I x) - T (p.1 x) = T (ρ x p.2) - ρ (I x) p.2

/-- Definitional unfolding of `IsRBAntiderivation`. -/
theorem isRBAntiderivation_def (I : A →ₗ[R] A)
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] V) (p : (A →ₗ[R] V) × V) :
    IsRBAntiderivation I ρ T p ↔
      JacobiJordan.IsAntiderivation ρ p.1 ∧
        ∀ x : A, p.1 (I x) - T (p.1 x) = T (ρ x p.2) - ρ (I x) p.2 :=
  Iff.rfl

/-- Simplification characterization of `IsRBAntiderivation`. -/
@[simp, grind =]
theorem isRBAntiderivation_iff (I : A →ₗ[R] A)
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] V) (p : (A →ₗ[R] V) × V) :
    IsRBAntiderivation I ρ T p ↔
      JacobiJordan.IsAntiderivation ρ p.1 ∧
        ∀ x : A, p.1 (I x) - T (p.1 x) = T (ρ x p.2) - ρ (I x) p.2 :=
  Iff.rfl

/-- The `R`-submodule `ADer(A, V)` of antiderivations of `(A, I)` with values in `(V, ρ, T)`. -/
@[expose] def rbAntiderivationSubmodule (I : A →ₗ[R] A)
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] V) : Submodule R ((A →ₗ[R] V) × V) where
  carrier := {p | IsRBAntiderivation I ρ T p}
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  add_mem' {p q} hp hq := ⟨fun x y ↦ by
      simp only [Prod.fst_add, LinearMap.add_apply, map_add, hp.1 x y, hq.1 x y]
      abel,
    fun x ↦ by
      simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]
      calc p.1 (I x) + q.1 (I x) - (T (p.1 x) + T (q.1 x))
          = (p.1 (I x) - T (p.1 x)) + (q.1 (I x) - T (q.1 x)) := by abel
        _ = (T (ρ x p.2) - ρ (I x) p.2) + (T (ρ x q.2) - ρ (I x) q.2) := by
          rw [hp.2 x, hq.2 x]
        _ = T (ρ x p.2) + T (ρ x q.2) - (ρ (I x) p.2 + ρ (I x) q.2) := by abel⟩
  smul_mem' r {p} hp := ⟨fun x y ↦ by
      simp only [Prod.smul_fst, LinearMap.smul_apply, hp.1 x y, map_smul, smul_sub, smul_neg],
    fun x ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul, ← smul_sub,
        hp.2 x]⟩

@[simp, grind =]
theorem mem_rbAntiderivationSubmodule_iff (I : A →ₗ[R] A)
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] V) (p : (A →ₗ[R] V) × V) :
    p ∈ rbAntiderivationSubmodule I ρ T ↔ IsRBAntiderivation I ρ T p :=
  Iff.rfl

/-- The inner antiderivation `(D_v, -v) = (x ↦ ρ x v, -v)` associated to `v ∈ V`
(Proposition 4.4). -/
@[expose] def innerRBAntiderivation (ρ : A →ₗ[R] Module.End R V) (v : V) : (A →ₗ[R] V) × V :=
  (JacobiJordan.innerAntiderivation ρ v, -v)

@[simp, grind =]
theorem innerRBAntiderivation_fst (ρ : A →ₗ[R] Module.End R V) (v : V) :
    (innerRBAntiderivation ρ v).1 = JacobiJordan.innerAntiderivation ρ v :=
  rfl

@[simp, grind =]
theorem innerRBAntiderivation_snd (ρ : A →ₗ[R] Module.End R V) (v : V) :
    (innerRBAntiderivation ρ v).2 = -v :=
  rfl

/-- Proposition 4.4: for every `v ∈ V`, `(D_v, -v)` is an antiderivation of `(A, I)` with values
in `(V, ρ, T)`. -/
theorem prop_isRBAntiderivation_inner (I : A →ₗ[R] A)
    {ρ : A →ₗ[R] Module.End R V} (T : V →ₗ[R] V) (hρ : JacobiJordan.IsRep ρ) (v : V) :
    IsRBAntiderivation I ρ T (innerRBAntiderivation ρ v) := by
  refine ⟨JacobiJordan.isAntiderivation_innerAntiderivation hρ v, fun x ↦ ?_⟩
  simp only [innerRBAntiderivation_fst, innerRBAntiderivation_snd,
    JacobiJordan.innerAntiderivation_apply, map_neg]
  abel

/-- The `R`-submodule `InnADer(A, V)` of inner antiderivations. -/
@[expose] def innerRBAntiderivationSubmodule (ρ : A →ₗ[R] Module.End R V) :
    Submodule R ((A →ₗ[R] V) × V) :=
  LinearMap.range (rbZigzagDelta0 ρ)

@[simp, grind =]
theorem mem_innerRBAntiderivationSubmodule_iff (ρ : A →ₗ[R] Module.End R V)
    (p : (A →ₗ[R] V) × V) :
    p ∈ innerRBAntiderivationSubmodule ρ ↔ ∃ v : V, innerRBAntiderivation ρ v = p :=
  Iff.rfl

/-- Remark 4.5 (and Example 4.6(i)): antiderivations `ADer(A)` of `(A, I)` with values in the
adjoint representation `(A, I)`. -/
@[expose] def rbAdjointAntiderivationSubmodule [SMulCommClass R A A] [IsScalarTower R A A]
    (I : A →ₗ[R] A) : Submodule R ((A →ₗ[R] A) × A) :=
  rbAntiderivationSubmodule I (JacobiJordan.adjointRep R A) I

/-- Remark 4.5 (and Example 4.6(i)): inner antiderivations `InnADer(A)` of `(A, I)`. -/
@[expose] def rbAdjointInnerAntiderivationSubmodule [SMulCommClass R A A] [IsScalarTower R A A] :
    Submodule R ((A →ₗ[R] A) × A) :=
  innerRBAntiderivationSubmodule (JacobiJordan.adjointRep R A)

/-- Example 4.6(i): for every `x ∈ A`, the adjoint inner antiderivation
`(L_x, -x)` belongs to `ADer(A)` and `InnADer(A)`. -/
theorem ex46_adjoint_innerRBAntiderivation [IsJacobiJordan A]
    [SMulCommClass R A A] [IsScalarTower R A A] (I : A →ₗ[R] A) (x : A) :
    innerRBAntiderivation (JacobiJordan.adjointRep R A) x ∈
        rbAdjointAntiderivationSubmodule I ∧
      innerRBAntiderivation (JacobiJordan.adjointRep R A) x ∈
        rbAdjointInnerAntiderivationSubmodule :=
  ⟨prop_isRBAntiderivation_inner I I JacobiJordan.isRep_adjointRep x, ⟨x, rfl⟩⟩

/-- The degree-`0` cocycle submodule `Z^0_{RB}(A, V) = ker(d^0_{RB})`. -/
@[expose] def rbZigzagCocycleZero (ρ : A →ₗ[R] Module.End R V) : Submodule R V :=
  LinearMap.ker (rbZigzagD0 ρ)

/-- Computation of `Z^0_{RB}(A, V)`: `Z^0_{RB}(A, V) = {0}`. -/
theorem thm_rbZigzagCocycleZero_eq_bot (ρ : A →ₗ[R] Module.End R V) :
    rbZigzagCocycleZero ρ = ⊥ := by
  ext v
  simp only [rbZigzagCocycleZero, LinearMap.mem_ker, rbZigzagD0_apply, Prod.mk_eq_zero,
    neg_eq_zero, Submodule.mem_bot]
  exact ⟨fun h ↦ h.2, fun h ↦ by simp [h]⟩

/-- Degree-`0` Rota–Baxter zigzag cohomology `H^0_{RB}(A, V) = Z^0_{RB}(A, V)`. -/
abbrev RBZigzagHZero (ρ : A →ₗ[R] Module.End R V) : Type _ :=
  rbZigzagCocycleZero ρ

/-- Computation of `H^0_{RB}(A, V)`: `H^0_{RB}(A, V) = {0}`. -/
theorem thm_rbZigzagHZero_subsingleton (ρ : A →ₗ[R] Module.End R V) :
    Subsingleton (RBZigzagHZero ρ) := by
  rw [RBZigzagHZero, thm_rbZigzagCocycleZero_eq_bot]
  infer_instance

/-- The degree-`1` coboundary submodule `B^1_{RB}(A, V) = range(δ^0_{RB})`. -/
@[expose] def rbZigzagCoboundaryOne (ρ : A →ₗ[R] Module.End R V) :
    Submodule R ((A →ₗ[R] V) × V) :=
  LinearMap.range (rbZigzagDelta0 ρ)

/-- Identification `B^1_{RB}(A, V) = InnADer(A, V)` from Section 4. -/
theorem thm_rbZigzagCoboundaryOne_eq_inner (ρ : A →ₗ[R] Module.End R V) :
    rbZigzagCoboundaryOne ρ = innerRBAntiderivationSubmodule ρ :=
  rfl

section DegreeOneCohomology

variable [SMulCommClass R A A] [IsScalarTower R A A]

/-- The degree-`1` cocycle submodule `Z^1_{RB}(A, V) = ker(d^1_{RB})`. -/
@[expose] def rbZigzagCocycleOne (w : R) (I : A →ₗ[R] A)
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] V) : Submodule R ((A →ₗ[R] V) × V) :=
  LinearMap.ker (rbZigzagD1 w I ρ T)

/-- Identification `Z^1_{RB}(A, V) = ADer(A, V)` from Section 4 (`\mathcal{Z}^1_{RB}(A, V) =
\mathcal{AD}er(A, V)`). -/
theorem thm_rbZigzagCocycleOne_eq_antiderivation (w : R) (I : A →ₗ[R] A)
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] V) :
    rbZigzagCocycleOne w I ρ T = rbAntiderivationSubmodule I ρ T := by
  ext ⟨η, v⟩
  simp only [rbZigzagCocycleOne, LinearMap.mem_ker, rbZigzagD1_apply, Prod.mk_eq_zero,
    ← JacobiJordan.isAntiderivation_iff_zigzagD1_eq_zero, mem_rbAntiderivationSubmodule_iff,
    isRBAntiderivation_iff, and_congr_right_iff]
  intro _
  constructor
  · intro h2 x
    have hx := LinearMap.congr_fun h2 (NonAssocRotaBaxter.TwistedMul.ofBase w I x)
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, JacobiJordan.zigzagD0_apply,
      tildeRep_apply, phi1One_apply, Equiv.symm_apply_apply, LinearMap.zero_apply] at hx
    calc η (I x) - T (η x)
        = (T (ρ x v) - ρ (I x) v) -
            (-(ρ (I x) v - T (ρ x v)) - (η (I x) - T (η x))) := by abel
      _ = T (ρ x v) - ρ (I x) v := by rw [hx, sub_zero]
  · intro h2
    ext x
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, JacobiJordan.zigzagD0_apply,
      tildeRep_apply, phi1One_apply, LinearMap.zero_apply]
    rw [h2 _]
    abel

/-- Inclusion `B^1_{RB}(A, V) ≤ Z^1_{RB}(A, V)` for any representation `(V, ρ, T)` of `(A, I)`. -/
theorem rbZigzagCoboundaryOne_le_rbZigzagCocycleOne {w : R} {I : A →ₗ[R] A}
    {ρ : A →ₗ[R] Module.End R V} {T : V →ₗ[R] V} (h : IsRBJacobiJordanRep w I ρ T) :
    rbZigzagCoboundaryOne ρ ≤ rbZigzagCocycleOne w I ρ T := by
  rw [thm_rbZigzagCoboundaryOne_eq_inner, thm_rbZigzagCocycleOne_eq_antiderivation]
  rintro _ ⟨v, rfl⟩
  exact prop_isRBAntiderivation_inner I T h.1 v

/-- Degree-`1` Rota–Baxter zigzag cohomology `H^1_{RB}(A, V) = Z^1_{RB}(A, V) / B^1_{RB}(A, V)`. -/
abbrev RBZigzagHOne (w : R) (I : A →ₗ[R] A)
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] V) : Type _ :=
  (rbZigzagCocycleOne w I ρ T) ⧸
    (Submodule.comap (rbZigzagCocycleOne w I ρ T).subtype (rbZigzagCoboundaryOne ρ))

/-- Identification `H^1_{RB}(A, V) ≃ₗ[R] ADer(A, V) / InnADer(A, V)` from Section 4. -/
@[expose] def rbZigzagHOneEquivAntiderivQuot (w : R) (I : A →ₗ[R] A)
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] V) :
    RBZigzagHOne w I ρ T ≃ₗ[R]
      ((rbAntiderivationSubmodule I ρ T) ⧸
        (Submodule.comap (rbAntiderivationSubmodule I ρ T).subtype
          (innerRBAntiderivationSubmodule ρ))) :=
  Submodule.Quotient.equiv _ _
    (LinearEquiv.ofEq _ _ (thm_rbZigzagCocycleOne_eq_antiderivation w I ρ T))
    (by
      ext ⟨p, hp⟩
      simp [thm_rbZigzagCoboundaryOne_eq_inner])

end DegreeOneCohomology

end Antiderivations

end Papers.arxiv_2508_09394
