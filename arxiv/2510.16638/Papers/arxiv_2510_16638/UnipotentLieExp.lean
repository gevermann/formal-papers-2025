module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Nistiuk, Yulia Zaitseva, "Root
   monoids and active algebraic groups", arXiv:2510.16638, https://arxiv.org/abs/2510.16638.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Papers.arxiv_2510_16638.AffineMonoid
public import Papers.arxiv_2510_16638.UnipotentLieExpCore
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SemidirectProduct
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic

import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.RingTheory.Nullstellensatz
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed

/-!
# Characteristic-Zero Unipotent Exponential and Torus Diagonalization (Lemma 3.1)

Re-exports the canonical characteristic-zero exponential isomorphism
$K[U] \simeq_K \mathrm{Sym}_K(\mathfrak{u}^*)$ and the abelian Lie algebra criterion
$U \cong \mathbb{G}_a^k$ from `Papers.arxiv_2510_16638.UnipotentLieExpCore`, and proves
Lemma 3.1 of Nistiuk–Zaitseva (simultaneous diagonalization of a torus action on a finite-type
unipotent algebraic group $U$, its $K$-points $U(K)$, and its Lie algebra $\mathfrak{u}$) on
canonical `TauCeti.Algebra.AlgebraicGroup` carriers under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2510_16638.actionPointBialgEquiv`: Hopf automorphism of $K[U]$ induced by a
  point $t \in T(K)$.
* `Papers.arxiv_2510_16638.torusPointAction`: action of $T(K)$ on $U(K)$ induced by `act`.
* `Papers.arxiv_2510_16638.actionPointLieEquiv`: Lie-algebra automorphism of $\mathfrak{u}$
  induced by $t \in T(K)$.

## Main results

* `Papers.arxiv_2510_16638.unipotent_torus_diagonalization_split`: Lemma 3.1 for a split torus.
* `Papers.arxiv_2510_16638.unipotent_torus_diagonalization_torus`: Lemma 3.1 for an arbitrary
  algebraic torus over an algebraically closed field of characteristic zero.
* `Papers.arxiv_2510_16638.unipotent_torus_diagonalization_bialg_of_isLieAbelian`: bialgebra
  diagonalization of a split torus action on an abelian finite-type unipotent algebraic group.
-/

public section

open CategoryTheory
open scoped TensorProduct MonoidalCategory

namespace Papers.arxiv_2510_16638

universe u

section TorusDiagonalization

variable {K : Type u} [Field K]

private noncomputable def actionPointAlgHom {T U : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) (t : WithConv (T →ₐ[K] K)) : U →ₐ[K] U :=
  ((Algebra.TensorProduct.rid K U U).toAlgHom.restrictScalars K).comp
    ((Algebra.TensorProduct.map (AlgHom.id K U) t.ofConv).comp (actionCoactAlgHom act))

private theorem unop_lift_hom_tmul {A B X : (CommAlgCat.{u} K)ᵒᵖ} (f : X ⟶ A) (g : X ⟶ B)
    (a : A.unop) (b : B.unop) :
    CommAlgCat.Hom.hom (CartesianMonoidalCategory.lift f g).unop (a ⊗ₜ[K] b) =
      CommAlgCat.Hom.hom f.unop a * CommAlgCat.Hom.hom g.unop b := by
  simp

private theorem unop_one_hom {H : CommHopfAlgCat.{u} K} {X : (CommAlgCat.{u} K)ᵒᵖ} :
    let _ := CategoryTheory.Hom.group (G := H.grpObj) (X := X)
    CommAlgCat.Hom.hom (1 : X ⟶ H.grpObj).unop =
      (Algebra.ofId K X.unop).comp (Bialgebra.counitAlgHom K H) := by
  dsimp only
  let _ := CategoryTheory.Hom.group (G := H.grpObj) (X := X)
  rw [Hom.one_def]
  ext h
  simp

private theorem unop_mul_hom {H : CommHopfAlgCat.{u} K} {X : (CommAlgCat.{u} K)ᵒᵖ}
    (f g : X ⟶ H.grpObj) :
    let _ := CategoryTheory.Hom.group (G := H.grpObj) (X := X)
    CommAlgCat.Hom.hom (f * g).unop =
      (Algebra.TensorProduct.lift (CommAlgCat.Hom.hom f.unop) (CommAlgCat.Hom.hom g.unop)
        (fun _ _ => Commute.all _ _)).comp (Bialgebra.comulAlgHom K H) := by
  dsimp only
  let _ := CategoryTheory.Hom.group (G := H.grpObj) (X := X)
  rw [Hom.mul_def]
  ext h
  have h1 : CommAlgCat.Hom.hom (CartesianMonoidalCategory.lift f g ≫ MonObj.mul).unop h =
      CommAlgCat.Hom.hom (CartesianMonoidalCategory.lift f g).unop
        (CoalgebraStruct.comul (R := K) h) := by
    simp
  rw [h1]
  change CommAlgCat.Hom.hom (CartesianMonoidalCategory.lift f g).unop
      (CoalgebraStruct.comul (R := K) h) =
    Algebra.TensorProduct.lift (CommAlgCat.Hom.hom f.unop) (CommAlgCat.Hom.hom g.unop)
      (fun _ _ => Commute.all _ _) (CoalgebraStruct.comul (R := K) h)
  generalize CoalgebraStruct.comul (R := K) h = z
  induction z using TensorProduct.inductionOn with
  | tmul a b => rw [unop_lift_hom_tmul, Algebra.TensorProduct.lift_tmul]
  | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]

private theorem algRid_map_eq_linRid_lTensor {A B : Type*} [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (φ : B →ₐ[K] K) (z : A ⊗[K] B) :
    ((Algebra.TensorProduct.rid K A A).toAlgHom.restrictScalars K)
      (Algebra.TensorProduct.map (AlgHom.id K A) φ z) =
    TensorProduct.rid K A (LinearMap.lTensor A φ.toLinearMap z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => simp [Algebra.smul_def, mul_comm]
  | add z₁ z₂ hz₁ hz₂ => simp [map_add, hz₁, hz₂]

private theorem actionPointAlgHom_comp_eq_act {T U : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) (t : WithConv (T →ₐ[K] K))
    (X : (CommAlgCat.{u} K)ᵒᵖ) (n : X ⟶ U.grpObj) :
    CommAlgCat.Hom.hom
        (act.act (Opposite.op (CommAlgCat.ofHom ((Algebra.ofId K X.unop).comp t.ofConv))) n).unop =
      (CommAlgCat.Hom.hom n.unop).comp (actionPointAlgHom act t) := by
  rw [act.act_def]
  ext h
  simp only [AlgHom.comp_apply, actionPointAlgHom, actionCoactAlgHom_apply]
  change CommAlgCat.Hom.hom
      (CartesianMonoidalCategory.lift
        (Opposite.op (CommAlgCat.ofHom ((Algebra.ofId K X.unop).comp t.ofConv))) n).unop
      (CommAlgCat.Hom.hom act.hom.unop h) =
    CommAlgCat.Hom.hom n.unop (((Algebra.TensorProduct.rid K U U).toAlgHom.restrictScalars K)
      ((Algebra.TensorProduct.map (AlgHom.id K U) t.ofConv)
        ((Algebra.TensorProduct.comm K T U) (CommAlgCat.Hom.hom act.hom.unop h))))
  generalize CommAlgCat.Hom.hom act.hom.unop h = z
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    rw [unop_lift_hom_tmul]
    change algebraMap K X.unop (t.ofConv a) * CommAlgCat.Hom.hom n.unop b = _
    simp only [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgHom.restrictScalars_apply, AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.rid_tmul,
      Algebra.smul_def, map_mul, AlgHom.commutes]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]

private theorem actionPointAlgHom_one {T U : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) :
    actionPointAlgHom act 1 = AlgHom.id K U := by
  let _ := CategoryTheory.Hom.group (G := T.grpObj) (X := U.grpObj)
  have h1 := actionPointAlgHom_comp_eq_act act 1 U.grpObj (𝟙 U.grpObj)
  have hg : Opposite.op (CommAlgCat.ofHom
      ((Algebra.ofId K U).comp (1 : WithConv (T →ₐ[K] K)).ofConv)) =
      (1 : U.grpObj ⟶ T.grpObj) := by
    apply Quiver.Hom.unop_inj; apply CommAlgCat.hom_ext
    rw [unop_one_hom]
    ext a; rfl
  rw [hg, act.one_act_apply] at h1
  simpa using h1.symm

private theorem actionPointAlgHom_mul {T U : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) (t₁ t₂ : WithConv (T →ₐ[K] K)) :
    actionPointAlgHom act (t₁ * t₂) =
      (actionPointAlgHom act t₂).comp (actionPointAlgHom act t₁) := by
  let _ := CategoryTheory.Hom.group (G := T.grpObj) (X := U.grpObj)
  let g₁ : U.grpObj ⟶ T.grpObj :=
    Opposite.op (CommAlgCat.ofHom ((Algebra.ofId K U).comp t₁.ofConv))
  let g₂ : U.grpObj ⟶ T.grpObj :=
    Opposite.op (CommAlgCat.ofHom ((Algebra.ofId K U).comp t₂.ofConv))
  have hmul : g₁ * g₂ =
      Opposite.op (CommAlgCat.ofHom ((Algebra.ofId K U).comp (t₁ * t₂).ofConv)) := by
    apply Quiver.Hom.unop_inj; apply CommAlgCat.hom_ext
    rw [unop_mul_hom]
    ext a
    change (Algebra.TensorProduct.lift (CommAlgCat.Hom.hom g₁.unop) (CommAlgCat.Hom.hom g₂.unop)
      (fun _ _ => Commute.all _ _)) (CoalgebraStruct.comul (R := K) a) =
      algebraMap K U ((t₁ * t₂).ofConv a)
    rw [AlgHom.convMul_apply]
    generalize CoalgebraStruct.comul (R := K) a = z
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [g₁, g₂]
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  have h1 := actionPointAlgHom_comp_eq_act act (t₁ * t₂) U.grpObj (𝟙 U.grpObj)
  have h2 := actionPointAlgHom_comp_eq_act act t₁ U.grpObj (act.act g₂ (𝟙 U.grpObj))
  have h3 := actionPointAlgHom_comp_eq_act act t₂ U.grpObj (𝟙 U.grpObj)
  rw [← hmul, act.mul_act_apply] at h1
  have h12 : actionPointAlgHom act (t₁ * t₂) =
      (CommAlgCat.Hom.hom (act.act g₂ (𝟙 U.grpObj)).unop).comp (actionPointAlgHom act t₁) := by
    have h1' : CommAlgCat.Hom.hom (act.act g₁ (act.act g₂ (𝟙 U.grpObj))).unop =
        actionPointAlgHom act (t₁ * t₂) := by simpa using h1
    exact h1'.symm.trans h2
  have h3' : CommAlgCat.Hom.hom (act.act g₂ (𝟙 U.grpObj)).unop = actionPointAlgHom act t₂ := by
    simpa [g₂] using h3
  rw [h12, h3']

/-- The Hopf (bialgebra) automorphism of $K[U]$ induced by a $K$-point $t \in T(K)$ via `act`. -/
noncomputable def actionPointBialgEquiv {T U : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) (t : WithConv (T →ₐ[K] K)) : U ≃ₐc[K] U :=
  let e : U ≃ₐ[K] U := AlgEquiv.ofAlgHom (actionPointAlgHom act t) (actionPointAlgHom act t⁻¹)
    (by rw [← actionPointAlgHom_mul, inv_mul_cancel, actionPointAlgHom_one])
    (by rw [← actionPointAlgHom_mul, mul_inv_cancel, actionPointAlgHom_one])
  { toLinearEquiv := e.toLinearEquiv
    counit_comp := by
      let _ := CategoryTheory.Hom.group (G := U.grpObj) (X := Opposite.op (CommAlgCat.of K K))
      have h1 := actionPointAlgHom_comp_eq_act act t (Opposite.op (CommAlgCat.of K K)) 1
      rw [act.act_one_apply, unop_one_hom] at h1
      ext u; have hu := AlgHom.congr_fun h1 u; simpa [e] using hu.symm
    map_comp_comul := by
      let X : (CommAlgCat.{u} K)ᵒᵖ := U.grpObj ⊗ U.grpObj
      let _ := CategoryTheory.Hom.group (G := U.grpObj) (X := X)
      let gX : X ⟶ T.grpObj :=
        Opposite.op (CommAlgCat.ofHom ((Algebra.ofId K X.unop).comp t.ofConv))
      let n₁ : X ⟶ U.grpObj := CartesianMonoidalCategory.fst U.grpObj U.grpObj
      let n₂ : X ⟶ U.grpObj := CartesianMonoidalCategory.snd U.grpObj U.grpObj
      have hact := act.act_mul X gX n₁ n₂
      have hL := actionPointAlgHom_comp_eq_act act t X (n₁ * n₂)
      have hR₁ := actionPointAlgHom_comp_eq_act act t X n₁
      have hR₂ := actionPointAlgHom_comp_eq_act act t X n₂
      have hnm : CommAlgCat.Hom.hom (n₁ * n₂).unop = Bialgebra.comulAlgHom K U := by
        rw [unop_mul_hom]
        ext u
        change (Algebra.TensorProduct.lift (CommAlgCat.Hom.hom n₁.unop)
          (CommAlgCat.Hom.hom n₂.unop) (fun _ _ => Commute.all _ _))
          (CoalgebraStruct.comul (R := K) u) = CoalgebraStruct.comul (R := K) u
        generalize CoalgebraStruct.comul (R := K) u = z
        induction z using TensorProduct.inductionOn with
        | tmul a b =>
          change (a ⊗ₜ[K] (1 : U)) * ((1 : U) ⊗ₜ[K] b) = a ⊗ₜ[K] b
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
      have hprod : CommAlgCat.Hom.hom (act.act gX n₁ * act.act gX n₂).unop =
          (Algebra.TensorProduct.map (actionPointAlgHom act t) (actionPointAlgHom act t)).comp
            (Bialgebra.comulAlgHom K U) := by
        rw [unop_mul_hom]
        ext u
        change (Algebra.TensorProduct.lift (CommAlgCat.Hom.hom (act.act gX n₁).unop)
          (CommAlgCat.Hom.hom (act.act gX n₂).unop) (fun _ _ => Commute.all _ _))
          (CoalgebraStruct.comul (R := K) u) =
          (Algebra.TensorProduct.map (actionPointAlgHom act t) (actionPointAlgHom act t))
            (CoalgebraStruct.comul (R := K) u)
        generalize CoalgebraStruct.comul (R := K) u = z
        induction z using TensorProduct.inductionOn with
        | tmul a b =>
          rw [Algebra.TensorProduct.lift_tmul, hR₁, hR₂]
          simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul]
          change ((actionPointAlgHom act t a) ⊗ₜ[K] (1 : U)) *
            ((1 : U) ⊗ₜ[K] (actionPointAlgHom act t b)) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
      have hact' : CommAlgCat.Hom.hom (act.act gX (n₁ * n₂)).unop =
          CommAlgCat.Hom.hom (act.act gX n₁ * act.act gX n₂).unop := by
        rw [act.act_def, act.act_def, act.act_def]
        exact congrArg (fun f => CommAlgCat.Hom.hom f.unop) hact
      ext u
      have hu := AlgHom.congr_fun (hL.symm.trans (hact'.trans hprod)) u
      rw [hnm] at hu
      exact hu.symm
    map_mul' := map_mul e }

theorem actionPointBialgEquiv_apply {T U : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) (t : WithConv (T →ₐ[K] K)) (u : U) :
    actionPointBialgEquiv act t u =
      ((Algebra.TensorProduct.rid K U U).toAlgHom.restrictScalars K)
        ((Algebra.TensorProduct.map (AlgHom.id K U) t.ofConv) (actionCoactAlgHom act u)) := by rfl

/-- The action of $T(K)$ on $U(K)$ induced by `act`. -/
noncomputable def torusPointAction {T U : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) (t : WithConv (T →ₐ[K] K))
    (u : WithConv (U →ₐ[K] K)) : WithConv (U →ₐ[K] K) :=
  WithConv.toConv (u.ofConv.comp (actionPointBialgEquiv act t).toAlgEquiv.toAlgHom)

theorem torusPointAction_apply {T U : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) (t : WithConv (T →ₐ[K] K))
    (u : WithConv (U →ₐ[K] K)) (x : U) :
    (torusPointAction act t u).ofConv x = u.ofConv (actionPointBialgEquiv act t x) := by rfl

/-- The Lie-algebra automorphism $\mathrm{Ad}(t) : \mathfrak{u} \simeq_{\mathrm{Lie}} \mathfrak{u}$
induced by a $K$-point $t \in T(K)$ via `act`. -/
noncomputable def actionPointLieEquiv {T U : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) (t : WithConv (T →ₐ[K] K)) :
    Derivation K U (TauCeti.Bialgebra.CounitAlgebra K U K) ≃ₗ⁅K⁆
      Derivation K U (TauCeti.Bialgebra.CounitAlgebra K U K) :=
  LieEquiv.mk
    (TauCeti.derivationCompLieHom (actionPointBialgEquiv act t).toBialgHom)
    (TauCeti.derivationCompLieHom (actionPointBialgEquiv act t⁻¹).toBialgHom)
    (fun d => by
      ext u
      change (TauCeti.derivationCompLieHom (actionPointBialgEquiv act t⁻¹).toBialgHom
        (TauCeti.derivationCompLieHom (actionPointBialgEquiv act t).toBialgHom d)) u = d u
      simp only [TauCeti.derivationCompLieHom_apply, TauCeti.derivationComp_apply]
      change d (((actionPointAlgHom act t).comp (actionPointAlgHom act t⁻¹)) u) = d u
      rw [← actionPointAlgHom_mul, inv_mul_cancel, actionPointAlgHom_one]; rfl)
    (fun d => by
      ext u
      change (TauCeti.derivationCompLieHom (actionPointBialgEquiv act t).toBialgHom
        (TauCeti.derivationCompLieHom (actionPointBialgEquiv act t⁻¹).toBialgHom d)) u = d u
      simp only [TauCeti.derivationCompLieHom_apply, TauCeti.derivationComp_apply]
      change d (((actionPointAlgHom act t⁻¹).comp (actionPointAlgHom act t)) u) = d u
      rw [← actionPointAlgHom_mul, mul_inv_cancel, actionPointAlgHom_one]; rfl)

theorem actionPointLieEquiv_apply {T U : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) (t : WithConv (T →ₐ[K] K))
    (d : Derivation K U (TauCeti.Bialgebra.CounitAlgebra K U K)) :
    actionPointLieEquiv act t d =
      TauCeti.derivationCompLieHom (actionPointBialgEquiv act t).toBialgHom d := by rfl

private theorem eq_zero_of_forall_algHom_apply_eq_zero [IsAlgClosed K] {A : Type u} [CommRing A]
    [Algebra K A] [IsReduced A] [Algebra.FiniteType K A] (a : A)
    (ha : ∀ φ : A →ₐ[K] K, φ a = 0) : a = 0 := by
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType K A›
  obtain ⟨p, rfl⟩ := hπ a
  let I : Ideal (MvPolynomial (Fin n) K) := RingHom.ker π.toRingHom
  have hp : p ∈ MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K I) := by
    intro x hx
    let φ : A →ₐ[K] K :=
      (Ideal.Quotient.liftₐ I (MvPolynomial.aeval x) fun q hq => hx q hq).comp
        (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toAlgHom
    have hφ : φ (π p) = MvPolynomial.aeval x p := by
      have hsymm : (Ideal.quotientKerAlgEquivOfSurjective hπ).symm (π p) =
          Ideal.Quotient.mk I p := by
        apply (Ideal.quotientKerAlgEquivOfSurjective hπ).injective
        rw [AlgEquiv.apply_symm_apply]; rfl
      change Ideal.Quotient.liftₐ I (MvPolynomial.aeval x) (fun q hq => hx q hq)
        ((Ideal.quotientKerAlgEquivOfSurjective hπ).symm (π p)) = _
      rw [hsymm]; rfl
    rw [← hφ, ha φ]
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, Ideal.mem_radical_iff] at hp
  obtain ⟨m, hm⟩ := hp
  exact IsReduced.eq_zero _ ⟨m, by rw [← map_pow]; exact hm⟩

private theorem tensor_eq_of_forall_right_algHom [IsAlgClosed K] {A B : Type u} [CommRing A]
    [Algebra K A] [CommRing B] [Algebra K B] [IsReduced B] [Algebra.FiniteType K B]
    (x y : A ⊗[K] B)
    (hxy : ∀ φ : B →ₐ[K] K,
      ((Algebra.TensorProduct.rid K A A).toAlgHom.restrictScalars K)
        (Algebra.TensorProduct.map (AlgHom.id K A) φ x) =
      ((Algebra.TensorProduct.rid K A A).toAlgHom.restrictScalars K)
        (Algebra.TensorProduct.map (AlgHom.id K A) φ y)) : x = y := by
  classical
  rw [← sub_eq_zero]
  set z := x - y
  have hz : ∀ φ : B →ₐ[K] K,
      TensorProduct.rid K A (LinearMap.lTensor A φ.toLinearMap z) = 0 := fun φ => by
    have h1 := sub_eq_zero.mpr (hxy φ)
    rw [algRid_map_eq_linRid_lTensor, algRid_map_eq_linRid_lTensor] at h1
    simpa [z, map_sub] using h1
  let b := Module.Basis.ofVectorSpace K A
  have hcoord : ∀ i, TensorProduct.lid K B (LinearMap.rTensor B (b.coord i) z) = 0 := fun i => by
    apply eq_zero_of_forall_algHom_apply_eq_zero (K := K)
    intro φ
    have hcomm : ∀ w : A ⊗[K] B,
        φ (TensorProduct.lid K B (LinearMap.rTensor B (b.coord i) w)) =
        b.coord i (TensorProduct.rid K A (LinearMap.lTensor A φ.toLinearMap w)) := fun w => by
      induction w using TensorProduct.inductionOn with
      | tmul a b' => simp [mul_comm]
      | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]
    rw [hcomm z, hz φ, map_zero]
  apply (TensorProduct.congr b.repr (LinearEquiv.refl K B)).injective
  rw [map_zero]
  apply (TensorProduct.finsuppLeft K K K B (Module.Basis.ofVectorSpaceIndex K A)).injective
  rw [map_zero]; ext i
  have hfi : ∀ w : A ⊗[K] B,
      TensorProduct.lid K B ((TensorProduct.finsuppLeft K K K B
        (Module.Basis.ofVectorSpaceIndex K A)
        ((TensorProduct.congr b.repr (LinearEquiv.refl K B)) w)) i) =
      TensorProduct.lid K B (LinearMap.rTensor B (b.coord i) w) := fun w => by
    induction w using TensorProduct.inductionOn with
    | tmul a b' =>
      simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply,
        TensorProduct.finsuppLeft_apply_tmul, Finsupp.sum_apply, LinearMap.rTensor_tmul,
        Module.Basis.coord_apply, TensorProduct.lid_tmul]
      rw [Finsupp.sum_eq_single i]
      · simp
      · intro j _ hji; rw [Finsupp.single_eq_of_ne (Ne.symm hji)]
      · intro _; simp
    | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]
  apply (TensorProduct.lid K B).injective
  rw [hfi z, hcoord i]; simp

@[instance_reducible]
private noncomputable def actionComodule {T U : CommHopfAlgCat.{u} K} [Coalgebra.IsCocomm K T]
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) : TauCeti.Comodule K T U where
  coact := (actionCoactAlgHom act).toLinearMap
  lTensor_counit_comp_coact := by
    have h1 := actionPointAlgHom_one act
    ext u
    have hu := AlgHom.congr_fun h1 u
    apply (TensorProduct.rid K U).injective
    have hu' : TensorProduct.rid K U
        (LinearMap.lTensor U (CoalgebraStruct.counit (R := K)) (actionCoactAlgHom act u)) = u := by
      have h2 := algRid_map_eq_linRid_lTensor (1 : WithConv (T →ₐ[K] K)).ofConv
        (actionCoactAlgHom act u)
      have h3 : (1 : WithConv (T →ₐ[K] K)).ofConv.toLinearMap =
          CoalgebraStruct.counit (R := K) (A := T) := by ext x; rfl
      rw [h3] at h2
      simpa [actionPointAlgHom] using h2.symm.trans hu
    simpa using hu'
  coassoc := by
    let X : (CommAlgCat.{u} K)ᵒᵖ := (T.grpObj ⊗ T.grpObj) ⊗ U.grpObj
    let _ := CategoryTheory.Hom.group (G := T.grpObj) (X := X)
    let g : X ⟶ T.grpObj :=
      CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.fst _ _
    let h : X ⟶ T.grpObj :=
      CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.snd _ _
    let n : X ⟶ U.grpObj := CartesianMonoidalCategory.snd _ _
    have hact := act.mul_act X g h n
    have hcomm : g * h = h * g := by
      apply Quiver.Hom.unop_inj; apply CommAlgCat.hom_ext
      ext a
      have hc : (TensorProduct.comm K T T) (CoalgebraStruct.comul (R := K) a) =
          CoalgebraStruct.comul (R := K) a :=
        LinearMap.congr_fun (Coalgebra.IsCocomm.comm_comp_comul (R := K) (A := T)) a
      rw [Hom.mul_def, Hom.mul_def]
      have hl : ∀ (f₁ f₂ : X ⟶ T.grpObj),
          CommAlgCat.Hom.hom (CartesianMonoidalCategory.lift f₁ f₂ ≫ MonObj.mul).unop a =
          CommAlgCat.Hom.hom (CartesianMonoidalCategory.lift f₁ f₂).unop
            (CoalgebraStruct.comul (R := K) a) := fun f₁ f₂ => by simp
      rw [hl g h, hl h g]
      conv_lhs => rw [← hc]
      generalize CoalgebraStruct.comul (R := K) a = z
      induction z using TensorProduct.inductionOn with
      | tmul x y =>
        rw [TensorProduct.comm_tmul, unop_lift_hom_tmul, unop_lift_hom_tmul, mul_comm]
      | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
    rw [hcomm] at hact
    let e : X.unop ≃ₐ[K] U ⊗[K] (T ⊗[K] T) :=
      (Algebra.TensorProduct.comm K (T ⊗[K] T) U).trans
        (Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.comm K T T))
    ext u
    apply e.symm.injective
    have hu := AlgHom.congr_fun (congrArg (fun f => CommAlgCat.Hom.hom f.unop) hact) u
    have hL : ∀ z : T ⊗[K] U,
        e.symm ((TensorProduct.assoc K U T T)
          (LinearMap.rTensor T (actionCoactAlgHom act).toLinearMap
            ((Algebra.TensorProduct.comm K T U) z))) =
        CommAlgCat.Hom.hom (CartesianMonoidalCategory.lift g
          (CartesianMonoidalCategory.lift h n ≫ act.hom)).unop z := fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul t₁ u₁ =>
        rw [unop_lift_hom_tmul]
        simp only [Algebra.TensorProduct.comm_tmul, LinearMap.rTensor_tmul,
          AlgHom.toLinearMap_apply, actionCoactAlgHom_apply]
        change e.symm ((TensorProduct.assoc K U T T)
            (((Algebra.TensorProduct.comm K T U) (CommAlgCat.Hom.hom act.hom.unop u₁)) ⊗ₜ[K] t₁)) =
          CommAlgCat.Hom.hom g.unop t₁ *
            CommAlgCat.Hom.hom (CartesianMonoidalCategory.lift h n).unop
              (CommAlgCat.Hom.hom act.hom.unop u₁)
        generalize CommAlgCat.Hom.hom act.hom.unop u₁ = w
        induction w using TensorProduct.inductionOn with
        | tmul t₂ u₂ =>
          rw [unop_lift_hom_tmul]
          change (t₁ ⊗ₜ[K] t₂) ⊗ₜ[K] u₂ =
            ((t₁ ⊗ₜ[K] (1 : T)) ⊗ₜ[K] (1 : U)) *
              ((((1 : T) ⊗ₜ[K] t₂) ⊗ₜ[K] (1 : U)) * ((1 : T ⊗[K] T) ⊗ₜ[K] u₂))
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        | add w₁ w₂ hw₁ hw₂ => simp only [map_add, TensorProduct.add_tmul, mul_add, hw₁, hw₂]
      | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
    have hR : ∀ z : T ⊗[K] U,
        e.symm (LinearMap.lTensor U CoalgebraStruct.comul
          ((Algebra.TensorProduct.comm K T U) z)) =
        CommAlgCat.Hom.hom (CartesianMonoidalCategory.lift (h * g) n).unop z := fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul t₁ u₁ =>
        rw [unop_lift_hom_tmul, unop_mul_hom]
        simp only [Algebra.TensorProduct.comm_tmul, LinearMap.lTensor_tmul, AlgHom.comp_apply,
          Bialgebra.comulAlgHom_apply]
        generalize CoalgebraStruct.comul (R := K) t₁ = w
        induction w using TensorProduct.inductionOn with
        | tmul s₁ s₂ =>
          change (s₂ ⊗ₜ[K] s₁) ⊗ₜ[K] u₁ =
            ((((1 : T) ⊗ₜ[K] s₁) ⊗ₜ[K] (1 : U)) * ((s₂ ⊗ₜ[K] (1 : T)) ⊗ₜ[K] (1 : U))) *
              ((1 : T ⊗[K] T) ⊗ₜ[K] u₁)
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        | add w₁ w₂ hw₁ hw₂ => simp only [TensorProduct.tmul_add, map_add, add_mul, hw₁, hw₂]
      | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply,
      actionCoactAlgHom_apply]
    change e.symm ((TensorProduct.assoc K U T T)
        (LinearMap.rTensor T (actionCoactAlgHom act).toLinearMap
          ((Algebra.TensorProduct.comm K T U) (CommAlgCat.Hom.hom act.hom.unop u)))) =
      e.symm (LinearMap.lTensor U CoalgebraStruct.comul
        ((Algebra.TensorProduct.comm K T U) (CommAlgCat.Hom.hom act.hom.unop u)))
    rw [hL, hR]
    exact hu.symm

private theorem actionCoact_counit {T U : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) (u : U) :
    (LinearMap.rTensor T (CoalgebraStruct.counit (R := K))) (actionCoactAlgHom act u) =
      (CoalgebraStruct.counit (R := K) u) ⊗ₜ[K] (1 : T) := by
  let _ := CategoryTheory.Hom.group (G := U.grpObj) (X := T.grpObj)
  have h1 := congrArg (fun f => CommAlgCat.Hom.hom f.unop)
    (act.act_one_apply (X := T.grpObj) (𝟙 T.grpObj))
  rw [act.act_def] at h1
  have hu := AlgHom.congr_fun h1 u
  have hsub : ∀ z : T ⊗[K] U,
      TensorProduct.lid K T (LinearMap.rTensor T (CoalgebraStruct.counit (R := K))
        ((Algebra.TensorProduct.comm K T U) z)) =
      CommAlgCat.Hom.hom (CartesianMonoidalCategory.lift (𝟙 T.grpObj)
        (1 : T.grpObj ⟶ U.grpObj)).unop z := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul t u' =>
      rw [unop_lift_hom_tmul, unop_one_hom]
      simp [Algebra.smul_def, mul_comm]
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  apply (TensorProduct.lid K T).injective
  rw [actionCoactAlgHom_apply]
  change TensorProduct.lid K T (LinearMap.rTensor T (CoalgebraStruct.counit (R := K))
      ((Algebra.TensorProduct.comm K T U) (CommAlgCat.Hom.hom act.hom.unop u))) = _
  rw [hsub]
  have hu' : CommAlgCat.Hom.hom (CartesianMonoidalCategory.lift (𝟙 T.grpObj)
      (1 : T.grpObj ⟶ U.grpObj)).unop (CommAlgCat.Hom.hom act.hom.unop u) =
      algebraMap K T (CoalgebraStruct.counit u) := by
    have h2 : CommAlgCat.Hom.hom (1 : T.grpObj ⟶ U.grpObj).unop u =
        algebraMap K T (CoalgebraStruct.counit u) := by
      rw [unop_one_hom]; rfl
    exact hu.trans h2
  rw [hu']; simp [Algebra.algebraMap_eq_smul_one]

private theorem actionCoact_cotangent_mul {T U : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) (a b : U) :
    LinearMap.rTensor T (TauCeti.Bialgebra.cotangentMap K U) (actionCoactAlgHom act (a * b)) =
      CoalgebraStruct.counit (R := K) a •
        LinearMap.rTensor T (TauCeti.Bialgebra.cotangentMap K U) (actionCoactAlgHom act b) +
      CoalgebraStruct.counit (R := K) b •
        LinearMap.rTensor T (TauCeti.Bialgebra.cotangentMap K U) (actionCoactAlgHom act a) := by
  have hstep : ∀ z w : U ⊗[K] T,
      LinearMap.rTensor T (TauCeti.Bialgebra.cotangentMap K U) (z * w) =
      LinearMap.rTensor T (TauCeti.Bialgebra.cotangentMap K U)
        ((LinearMap.rTensor T ((Algebra.linearMap K U).comp CoalgebraStruct.counit) z) * w) +
      LinearMap.rTensor T (TauCeti.Bialgebra.cotangentMap K U)
        (z * (LinearMap.rTensor T ((Algebra.linearMap K U).comp CoalgebraStruct.counit) w)) :=
    fun z w => by
      induction z using TensorProduct.inductionOn with
      | tmul u₁ t₁ =>
        induction w using TensorProduct.inductionOn with
        | tmul u₂ t₂ =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
            TauCeti.Bialgebra.cotangentMap_mul, LinearMap.comp_apply, Algebra.linearMap_apply,
            Algebra.algebraMap_eq_smul_one, TensorProduct.add_tmul,
            Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, map_smul]
        | add w₁ w₂ hw₁ hw₂ => simp only [mul_add, map_add, hw₁, hw₂]; abel
      | add z₁ z₂ hz₁ hz₂ => simp only [add_mul, map_add, hz₁, hz₂]; abel
  have hlin : ∀ x : U, LinearMap.rTensor T ((Algebra.linearMap K U).comp
      CoalgebraStruct.counit) (actionCoactAlgHom act x) =
      (CoalgebraStruct.counit (R := K) x • (1 : U)) ⊗ₜ[K] (1 : T) := fun x => by
    have hl := congrArg (LinearMap.rTensor T (Algebra.linearMap K U)) (actionCoact_counit act x)
    simpa [LinearMap.rTensor_comp, Algebra.algebraMap_eq_smul_one] using hl
  have hsmul1 : ∀ (c : K) (z : U ⊗[K] T), ((c • (1 : U)) ⊗ₜ[K] (1 : T)) * z = c • z :=
    fun c z => by
      induction z using TensorProduct.inductionOn with
      | tmul x y =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, Algebra.smul_mul_assoc, one_mul,
          TensorProduct.smul_tmul']
      | add z₁ z₂ hz₁ hz₂ => simp only [mul_add, smul_add, hz₁, hz₂]
  rw [map_mul, hstep, hlin a, hlin b, hsmul1,
    mul_comm _ ((CoalgebraStruct.counit (R := K) b • (1 : U)) ⊗ₜ[K] (1 : T)), hsmul1,
    map_smul, map_smul]

private theorem actionCoact_ker_le {T U : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) :
    LinearMap.ker (TauCeti.Bialgebra.cotangentMap K U) ≤
      LinearMap.ker ((LinearMap.rTensor T (TauCeti.Bialgebra.cotangentMap K U)).comp
        (actionCoactAlgHom act).toLinearMap) := by
  classical
  let ρ : U →ₗ[K] TauCeti.Bialgebra.CotangentSpace K U ⊗[K] T :=
    (LinearMap.rTensor T (TauCeti.Bialgebra.cotangentMap K U)).comp
      (actionCoactAlgHom act).toLinearMap
  intro u hu
  rw [LinearMap.mem_ker] at hu ⊢
  let bT := Module.Basis.ofVectorSpace K T
  have hcoord : ∀ i, TensorProduct.rid K _ (LinearMap.lTensor _ (bT.coord i) (ρ u)) = 0 := by
    intro i
    have hfactor : ∀ (ℓ : Module.Dual K (TauCeti.Bialgebra.CotangentSpace K U)),
        ℓ (TensorProduct.rid K _ (LinearMap.lTensor _ (bT.coord i) (ρ u))) = 0 := fun ℓ => by
      let d : Derivation K U (TauCeti.Bialgebra.CounitAlgebra K U K) :=
        Derivation.mk'
          ((TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K U K).symm.toLinearMap.comp
            (ℓ.comp ((TensorProduct.rid K _).toLinearMap.comp
              ((LinearMap.lTensor _ (bT.coord i)).comp ρ))))
          fun a b => by
            apply (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K U K).injective
            simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply,
              ρ, AlgHom.toLinearMap_apply, actionCoact_cotangent_mul act a b, map_add, map_smul,
              TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_smul, smul_eq_mul,
              Algebra.algebraMap_self, RingHom.id_apply]
      have hd := Derivation.algEquivSelf_cotangentLinearEquiv_apply
        (Derivation.cotangentLinearEquiv.symm d) u
      rw [LinearEquiv.apply_symm_apply, hu, map_zero] at hd
      change TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K U K
        ((TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K U K).symm
          (ℓ (TensorProduct.rid K _ (LinearMap.lTensor _ (bT.coord i) (ρ u))))) = 0 at hd
      rw [AlgEquiv.apply_symm_apply] at hd
      exact hd
    let bV := Module.Basis.ofVectorSpace K (TauCeti.Bialgebra.CotangentSpace K U)
    apply bV.ext_elem
    intro j
    simpa [Module.Basis.coord_apply] using hfactor (bV.coord j)
  apply (TensorProduct.congr (LinearEquiv.refl K _) bT.repr).injective
  rw [map_zero]
  apply (TensorProduct.finsuppRight K K (TauCeti.Bialgebra.CotangentSpace K U) K
    (Module.Basis.ofVectorSpaceIndex K T)).injective
  rw [map_zero]; ext i
  have hfi : ∀ w : TauCeti.Bialgebra.CotangentSpace K U ⊗[K] T,
      TensorProduct.rid K _ ((TensorProduct.finsuppRight K K _ K
        (Module.Basis.ofVectorSpaceIndex K T)
        ((TensorProduct.congr (LinearEquiv.refl K _) bT.repr) w)) i) =
      TensorProduct.rid K _ (LinearMap.lTensor _ (bT.coord i) w) := fun w => by
    induction w using TensorProduct.inductionOn with
    | tmul v t =>
      simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply,
        TensorProduct.finsuppRight_apply_tmul, Finsupp.sum_apply, LinearMap.lTensor_tmul,
        Module.Basis.coord_apply, TensorProduct.rid_tmul]
      rw [Finsupp.sum_eq_single i]
      · simp
      · intro j _ hji; rw [Finsupp.single_eq_of_ne (Ne.symm hji)]
      · intro _; simp
    | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]
  apply (TensorProduct.rid K _).injective
  rw [hfi (ρ u), hcoord i]; simp

@[instance_reducible]
private noncomputable def cotangentActionComodule {T U : CommHopfAlgCat.{u} K}
    [Coalgebra.IsCocomm K T] (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) :
    TauCeti.Comodule K T (TauCeti.Bialgebra.CotangentSpace K U) :=
  let _ := actionComodule act
  let ρ : U →ₗ[K] TauCeti.Bialgebra.CotangentSpace K U ⊗[K] T :=
    (LinearMap.rTensor T (TauCeti.Bialgebra.cotangentMap K U)).comp
      (actionCoactAlgHom act).toLinearMap
  let coactCot : TauCeti.Bialgebra.CotangentSpace K U →ₗ[K]
      TauCeti.Bialgebra.CotangentSpace K U ⊗[K] T :=
    (Submodule.liftQ _ ρ (actionCoact_ker_le act)).comp
      (LinearMap.quotKerEquivOfSurjective _
        (TauCeti.Bialgebra.cotangentMap_surjective K U)).symm.toLinearMap
  have hcoact_eq : ∀ u : U, coactCot (TauCeti.Bialgebra.cotangentMap K U u) = ρ u := fun u => by
    have hq : (LinearMap.quotKerEquivOfSurjective (TauCeti.Bialgebra.cotangentMap K U)
        (TauCeti.Bialgebra.cotangentMap_surjective K U)).symm
          (TauCeti.Bialgebra.cotangentMap K U u) = Submodule.Quotient.mk u := by
      apply (LinearMap.quotKerEquivOfSurjective _ _).injective
      rw [LinearEquiv.apply_symm_apply]; rfl
    simp only [coactCot, LinearMap.comp_apply, LinearEquiv.coe_coe, hq, Submodule.liftQ_apply]
  { coact := coactCot
    lTensor_counit_comp_coact := by
      ext w; obtain ⟨u, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective K U w
      simp only [LinearMap.comp_apply, hcoact_eq u, ρ, TensorProduct.mk_apply, LinearMap.flip_apply]
      have h1 := LinearMap.congr_fun (TauCeti.Comodule.lTensor_counit_comp_coact (R := K)
        (C := T) (M := U)) u
      have h2 := congrArg (LinearMap.rTensor K (TauCeti.Bialgebra.cotangentMap K U)) h1
      have hswap : ∀ z : U ⊗[K] T,
          LinearMap.lTensor _ (CoalgebraStruct.counit (R := K))
            (LinearMap.rTensor T (TauCeti.Bialgebra.cotangentMap K U) z) =
          LinearMap.rTensor K (TauCeti.Bialgebra.cotangentMap K U)
            (LinearMap.lTensor U (CoalgebraStruct.counit (R := K)) z) := fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul a b => rfl | add z₁ z₂ hz₁ hz₂ => simp [map_add, hz₁, hz₂]
      rw [hswap]
      exact h2.trans (by simp)
    coassoc := by
      ext w; obtain ⟨u, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective K U w
      have h1 := LinearMap.congr_fun (TauCeti.Comodule.coassoc (R := K) (C := T) (M := U)) u
      have h2 := congrArg (LinearMap.rTensor (T ⊗[K] T) (TauCeti.Bialgebra.cotangentMap K U)) h1
      simp only [LinearMap.comp_apply, hcoact_eq u, ρ]
      have hL : ∀ z : U ⊗[K] T,
          (TensorProduct.assoc K _ T T).toLinearMap (LinearMap.rTensor T coactCot
            (LinearMap.rTensor T (TauCeti.Bialgebra.cotangentMap K U) z)) =
          LinearMap.rTensor (T ⊗[K] T) (TauCeti.Bialgebra.cotangentMap K U)
            ((TensorProduct.assoc K U T T).toLinearMap
              (LinearMap.rTensor T (actionCoactAlgHom act).toLinearMap z)) := fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul a t =>
          simp only [LinearMap.rTensor_tmul, hcoact_eq a, ρ, LinearMap.comp_apply]
          generalize (actionCoactAlgHom act).toLinearMap a = z'
          induction z' using TensorProduct.inductionOn with
          | tmul a' t' => rfl
          | add w₁ w₂ hw₁ hw₂ => simp only [TensorProduct.add_tmul, map_add, hw₁, hw₂]
        | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
      have hR : ∀ z : U ⊗[K] T,
          LinearMap.lTensor _ CoalgebraStruct.comul
            (LinearMap.rTensor T (TauCeti.Bialgebra.cotangentMap K U) z) =
          LinearMap.rTensor (T ⊗[K] T) (TauCeti.Bialgebra.cotangentMap K U)
            (LinearMap.lTensor U CoalgebraStruct.comul z) := fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul a t => simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
        | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
      rw [hL, hR]; exact h2 }

private theorem isCocomm_of_bialgEquiv_monoidAlgebra {T : Type u} [CommRing T] [Bialgebra K T]
    {G : Type u} [CommGroup G] (eT : T ≃ₐc[K] MonoidAlgebra K G) : Coalgebra.IsCocomm K T := by
  refine ⟨?_⟩; ext x
  apply (TensorProduct.congr eT.toLinearEquiv eT.toLinearEquiv).injective
  have h1 := LinearMap.congr_fun eT.map_comp_comul x
  have hcomm_map : ∀ z : T ⊗[K] T,
      (TensorProduct.congr eT.toLinearEquiv eT.toLinearEquiv)
        ((TensorProduct.comm K T T).toLinearMap z) =
      (TensorProduct.comm K _ _).toLinearMap
        ((TensorProduct.congr eT.toLinearEquiv eT.toLinearEquiv) z) := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul a b => rfl | add z₁ z₂ hz₁ hz₂ => simp only [map_add]; rw [hz₁, hz₂]
  simp only [LinearMap.comp_apply] at h1 ⊢
  rw [hcomm_map]
  change (TensorProduct.comm K _ _).toLinearMap
      ((TensorProduct.map eT.toLinearMap eT.toLinearMap) (CoalgebraStruct.comul (R := K) x)) =
    (TensorProduct.map eT.toLinearMap eT.toLinearMap) (CoalgebraStruct.comul (R := K) x)
  rw [h1]
  generalize eT.toLinearMap x = y
  induction y using MonoidAlgebra.induction_on with
  | of g => simp
  | add y₁ y₂ hy₁ hy₂ => simp [map_add, hy₁, hy₂]
  | smul r y hy => simp [map_smul, hy]

/-- Lemma 3.1 (split torus form): any action of a split torus $T \cong \mathrm{Spec}\, K[M]$ on a
finite-type unipotent algebraic group $U$ over an algebraically closed field of characteristic zero
is simultaneously diagonalizable on $K[U] \simeq_K K[X_1, \dots, X_k]$, on $U(K)$, and on the Lie
algebra $\mathfrak{u}$ with the same weights $\chi_1, \dots, \chi_k \in M$. -/
theorem unipotent_torus_diagonalization_split [IsAlgClosed K] [CharZero K]
    (T U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K T] [Algebra.FiniteType K U]
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U)
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj)
    {M : Type u} [AddCommGroup M] (eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative M)) :
    let k := Module.finrank K (TauCeti.Bialgebra.CotangentSpace K U)
    ∃ (eU : U ≃ₐ[K] MvPolynomial (Fin k) K) (χ : Fin k → M)
      (e : Module.Basis (Fin k) K (Derivation K U (TauCeti.Bialgebra.CounitAlgebra K U K))),
      (∀ i : Fin k,
        (Algebra.TensorProduct.map eU.toAlgHom eT.toAlgEquiv.toAlgHom)
          (actionCoactAlgHom act (eU.symm (MvPolynomial.X i))) =
        MvPolynomial.X i ⊗ₜ[K] MonoidAlgebra.single (Multiplicative.ofAdd (χ i)) 1) ∧
      (∀ (t : Multiplicative M →* Kˣ) (u : WithConv (U →ₐ[K] K)) (i : Fin k),
        (torusPointAction act
          (WithConv.toConv ((TauCeti.DiagonalizableGroup.point t).comp eT.toAlgEquiv.toAlgHom))
          u).ofConv (eU.symm (MvPolynomial.X i)) =
        (t (Multiplicative.ofAdd (χ i)) : K) * u.ofConv (eU.symm (MvPolynomial.X i))) ∧
      (∀ (t : Multiplicative M →* Kˣ) (i : Fin k),
        actionPointLieEquiv act
          (WithConv.toConv ((TauCeti.DiagonalizableGroup.point t).comp eT.toAlgEquiv.toAlgHom))
          (e i) =
        (t (Multiplicative.ofAdd (χ i)) : K) • e i) := by
  have : Coalgebra.IsCocomm K T := isCocomm_of_bialgEquiv_monoidAlgebra eT
  have : IsReduced T := TauCeti.HopfAlgebra.isReduced_of_charZero K T
  have : IsReduced (MonoidAlgebra K (Multiplicative M)) :=
    isReduced_of_injective eT.symm.toAlgEquiv.toRingHom eT.symm.injective
  have : Algebra.FiniteType K (MonoidAlgebra K (Multiplicative M)) :=
    Algebra.FiniteType.of_surjective eT.toAlgEquiv.toAlgHom eT.surjective
  have : FiniteDimensional K (TauCeti.Bialgebra.CotangentSpace K U) :=
    finiteDimensional_cotangentSpace_of_finiteType U
  let _ := cotangentActionComodule act
  classical
  let V := TauCeti.Bialgebra.CotangentSpace K U
  let π := eT.toBialgHom.toCoalgHom
  let b_raw := (TauCeti.DiagonalizableGroup.isInternal_weightSpace V π).collectedBasis
    (fun m => Module.Basis.ofVectorSpace K (TauCeti.DiagonalizableGroup.weightSpace V π m))
  let I_raw := (m : Multiplicative M) ×
    Module.Basis.ofVectorSpaceIndex K (TauCeti.DiagonalizableGroup.weightSpace V π m)
  have hfin_raw : Finite I_raw := Module.Finite.finite_basis b_raw
  let _ : Fintype I_raw := Fintype.ofFinite I_raw
  let eIdx : Fin (Module.finrank K V) ≃ I_raw :=
    (finCongr (Module.finrank_eq_card_basis b_raw)).trans (Fintype.equivFin I_raw).symm
  let v : Module.Basis (Fin (Module.finrank K V)) K V := b_raw.reindex eIdx.symm
  let χ : Fin (Module.finrank K V) → M := fun i => Multiplicative.toAdd (eIdx i).1
  have hv_wt : ∀ i, v i ∈ TauCeti.DiagonalizableGroup.weightSpace V π
      (Multiplicative.ofAdd (χ i)) := fun i => by
    rw [show v i = b_raw (eIdx i) by simp [v], DirectSum.IsInternal.collectedBasis_coe]
    exact (Module.Basis.ofVectorSpace K _ (eIdx i).2).2
  have hv_act : ∀ (s : MonoidAlgebra K (Multiplicative M) →ₐ[K] K) (i : Fin (Module.finrank K V)),
      TauCeti.Bialgebra.cotangentSpaceMap
        (actionPointBialgEquiv act (WithConv.toConv (s.comp eT.toAlgEquiv.toAlgHom))).toBialgHom
        (v i) =
      s (MonoidAlgebra.single (Multiplicative.ofAdd (χ i)) 1) • v i := by
    intro s i
    let t : WithConv (T →ₐ[K] K) := WithConv.toConv (s.comp eT.toAlgEquiv.toAlgHom)
    have hmem := (TauCeti.DiagonalizableGroup.mem_weightSpace (R := K)).mp (hv_wt i)
    have hact_cot : ∀ w : V,
        TauCeti.Bialgebra.cotangentSpaceMap (actionPointBialgEquiv act t).toBialgHom w =
        TensorProduct.rid K V (LinearMap.lTensor V s.toLinearMap
          (TensorProduct.map LinearMap.id π.toLinearMap (TauCeti.Comodule.coact w))) := by
      intro w
      obtain ⟨u, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective K U w
      rw [TauCeti.Bialgebra.cotangentSpaceMap_cotangentMap]
      have hco : TauCeti.Comodule.coact (R := K) (C := T) (TauCeti.Bialgebra.cotangentMap K U u) =
          LinearMap.rTensor T (TauCeti.Bialgebra.cotangentMap K U) (actionCoactAlgHom act u) := by
        have hq : (LinearMap.quotKerEquivOfSurjective (TauCeti.Bialgebra.cotangentMap K U)
            (TauCeti.Bialgebra.cotangentMap_surjective K U)).symm
              (TauCeti.Bialgebra.cotangentMap K U u) = Submodule.Quotient.mk u := by
          apply (LinearMap.quotKerEquivOfSurjective _ _).injective
          rw [LinearEquiv.apply_symm_apply]; rfl
        change ((Submodule.liftQ _ _ _).comp
          (LinearMap.quotKerEquivOfSurjective _ _).symm.toLinearMap)
          (TauCeti.Bialgebra.cotangentMap K U u) = _
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hq, Submodule.liftQ_apply]; rfl
      rw [hco]
      change TauCeti.Bialgebra.cotangentMap K U (actionPointBialgEquiv act t u) = _
      rw [actionPointBialgEquiv_apply]
      generalize actionCoactAlgHom act u = z
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.restrictScalars_apply,
          AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.rid_tmul, LinearMap.rTensor_tmul,
          TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.lTensor_tmul,
            TensorProduct.rid_tmul,
          map_smul]
        rfl
      | add z₁ z₂ hz₁ hz₂ =>
        rw [map_add, map_add, map_add, map_add, map_add, map_add, map_add, hz₁, hz₂]
    rw [hact_cot (v i), hmem]; simp
  let eU : U ≃ₐ[K] MvPolynomial (Fin (Module.finrank K V)) K :=
    (unipotentExpAlgEquiv U hU).trans (symmetricAlgebraEquivMvPolynomial v)
  let e : Module.Basis (Fin (Module.finrank K V)) K
      (Derivation K U (TauCeti.Bialgebra.CounitAlgebra K U K)) :=
    v.dualBasis.map Derivation.cotangentLinearEquiv
  have hpt : ∀ (s : MonoidAlgebra K (Multiplicative M) →ₐ[K] K) (i : Fin (Module.finrank K V)),
      eU (actionPointBialgEquiv act (WithConv.toConv (s.comp eT.toAlgEquiv.toAlgHom))
        (eU.symm (MvPolynomial.X i))) =
      s (MonoidAlgebra.single (Multiplicative.ofAdd (χ i)) 1) • MvPolynomial.X i := by
    intro s i
    let t : WithConv (T →ₐ[K] K) := WithConv.toConv (s.comp eT.toAlgEquiv.toAlgHom)
    have hnat := AlgHom.congr_fun
      (unipotentExpAlgHom_comp U U hU hU (actionPointBialgEquiv act t).toBialgHom)
      (eU.symm (MvPolynomial.X i))
    have hexp_symm : unipotentExpAlgHom U hU (eU.symm (MvPolynomial.X i)) =
        SymmetricAlgebra.ι K V (v i) := by
      dsimp only [eU]
      rw [AlgEquiv.symm_trans_apply, symmetricAlgebraEquivMvPolynomial_symm_X,
        ← unipotentExpAlgEquiv_apply U hU, AlgEquiv.apply_symm_apply]
    dsimp only [eU]
    rw [AlgEquiv.trans_apply, unipotentExpAlgEquiv_apply]
    change symmetricAlgebraEquivMvPolynomial v
      (unipotentExpAlgHom U hU (actionPointBialgEquiv act t (eU.symm (MvPolynomial.X i)))) = _
    rw [show unipotentExpAlgHom U hU (actionPointBialgEquiv act t (eU.symm (MvPolynomial.X i))) =
        symCotangentMap (actionPointBialgEquiv act t).toBialgHom
          (unipotentExpAlgHom U hU (eU.symm (MvPolynomial.X i))) from hnat.symm,
      hexp_symm, symCotangentMap_ι, hv_act s i, map_smul, map_smul,
      symmetricAlgebraEquivMvPolynomial_ι]
  refine ⟨eU, χ, e, ?_, ?_, ?_⟩
  · intro i
    apply tensor_eq_of_forall_right_algHom
    intro s
    have hL : ∀ x : U,
        ((Algebra.TensorProduct.rid K (MvPolynomial (Fin (Module.finrank K V)) K)
          (MvPolynomial (Fin (Module.finrank K V)) K)).toAlgHom.restrictScalars K)
          (Algebra.TensorProduct.map (AlgHom.id K _) s
            ((Algebra.TensorProduct.map eU.toAlgHom eT.toAlgEquiv.toAlgHom)
              (actionCoactAlgHom act x))) =
        eU (actionPointBialgEquiv act (WithConv.toConv (s.comp eT.toAlgEquiv.toAlgHom)) x) :=
      fun x => by
        rw [actionPointBialgEquiv_apply]
        generalize actionCoactAlgHom act x = z
        induction z using TensorProduct.inductionOn with
        | tmul a b => simp [map_smul]
        | add z₁ z₂ hz₁ hz₂ => simp [map_add, hz₁, hz₂]
    rw [hL, hpt s i]; simp
  · intro t u i
    rw [torusPointAction_apply]
    have h1 := congrArg (fun p => u.ofConv (eU.symm p))
      (hpt (TauCeti.DiagonalizableGroup.point t) i)
    simp only [AlgEquiv.symm_apply_apply, map_smul, smul_eq_mul,
      TauCeti.DiagonalizableGroup.point_single_one] at h1
    exact h1
  · intro t i
    let t_T : WithConv (T →ₐ[K] K) :=
      WithConv.toConv ((TauCeti.DiagonalizableGroup.point t).comp eT.toAlgEquiv.toAlgHom)
    have hei : e i = Derivation.cotangentLinearEquiv (v.coord i) := by
      simp only [e, Module.Basis.map_apply]
      congr 1; apply v.ext; intro k
      simp [Module.Basis.coord_apply]
    apply Derivation.cotangentLinearEquiv.symm.injective
    apply v.ext; intro j
    obtain ⟨u, hu⟩ := TauCeti.Bialgebra.cotangentMap_surjective K U (v j)
    have heval : ∀ (d : Derivation K U (TauCeti.Bialgebra.CounitAlgebra K U K)),
        Derivation.cotangentLinearEquiv.symm d (v j) =
        TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K U K (d u) := fun d => by
      rw [← hu]; exact (Derivation.algEquivSelf_cotangentLinearEquiv_apply _ u).symm.trans
        (by rw [LinearEquiv.apply_symm_apply])
    rw [map_smul, LinearMap.smul_apply, heval, heval, actionPointLieEquiv_apply]
    have hcomp : TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K U K
        ((TauCeti.derivationCompLieHom (actionPointBialgEquiv act t_T).toBialgHom (e i)) u) =
      v.coord i (TauCeti.Bialgebra.cotangentSpaceMap
        (actionPointBialgEquiv act t_T).toBialgHom (v j)) := by
      rw [TauCeti.derivationCompLieHom_apply, TauCeti.derivationComp_apply, hei, ← hu,
        TauCeti.Bialgebra.cotangentSpaceMap_cotangentMap]
      exact Derivation.algEquivSelf_cotangentLinearEquiv_apply (v.coord i) _
    rw [hcomp, hv_act (TauCeti.DiagonalizableGroup.point t) j, map_smul,
      TauCeti.DiagonalizableGroup.point_single_one]
    have hej : TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K U K ((e i) u) = v.coord i (v j) := by
      rw [hei, ← hu]; exact Derivation.algEquivSelf_cotangentLinearEquiv_apply (v.coord i) u
    rw [hej, Module.Basis.coord_apply, v.repr_self]
    by_cases hij : i = j
    · subst hij; simp
    · rw [Finsupp.single_eq_of_ne hij, smul_zero, smul_zero]

/-- Lemma 3.1 (arbitrary torus form): over an algebraically closed field of characteristic zero,
every algebraic torus splits, so any torus action on a finite-type unipotent algebraic group $U$
is simultaneously diagonalizable on $K[U] \simeq_K K[X_1, \dots, X_k]$, $U(K)$,
  and $\mathfrak{u}$. -/
theorem unipotent_torus_diagonalization_torus [IsAlgClosed K] [CharZero K]
    (T U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K T] [Algebra.FiniteType K U]
    (hT : TauCeti.torusCommHopfAlgProperty K (TauCeti.FiniteTypeCommHopfAlgCat.of K T))
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U)
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) :
    let k := Module.finrank K (TauCeti.Bialgebra.CotangentSpace K U)
    ∃ (r : ℕ) (eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative (ULift.{u, 0} (Fin r) →₀ ℤ)))
      (eU : U ≃ₐ[K] MvPolynomial (Fin k) K) (χ : Fin k → (ULift.{u, 0} (Fin r) →₀ ℤ))
      (e : Module.Basis (Fin k) K (Derivation K U (TauCeti.Bialgebra.CounitAlgebra K U K))),
      (∀ i : Fin k,
        (Algebra.TensorProduct.map eU.toAlgHom eT.toAlgEquiv.toAlgHom)
          (actionCoactAlgHom act (eU.symm (MvPolynomial.X i))) =
        MvPolynomial.X i ⊗ₜ[K] MonoidAlgebra.single (Multiplicative.ofAdd (χ i)) 1) ∧
      (∀ (t : Multiplicative (ULift.{u, 0} (Fin r) →₀ ℤ) →* Kˣ) (u : WithConv (U →ₐ[K] K))
          (i : Fin k),
        (torusPointAction act
          (WithConv.toConv ((TauCeti.DiagonalizableGroup.point t).comp eT.toAlgEquiv.toAlgHom))
          u).ofConv (eU.symm (MvPolynomial.X i)) =
        (t (Multiplicative.ofAdd (χ i)) : K) * u.ofConv (eU.symm (MvPolynomial.X i))) ∧
      (∀ (t : Multiplicative (ULift.{u, 0} (Fin r) →₀ ℤ) →* Kˣ) (i : Fin k),
        actionPointLieEquiv act
          (WithConv.toConv ((TauCeti.DiagonalizableGroup.point t).comp eT.toAlgEquiv.toAlgHom))
          (e i) =
        (t (Multiplicative.ofAdd (χ i)) : K) • e i) := by
  have hsplit := TauCeti.torusCommHopfAlgProperty.split K
    (TauCeti.FiniteTypeCommHopfAlgCat.of K T) hT
  obtain ⟨r, ⟨iso⟩⟩ := (TauCeti.splitTorusCommHopfAlgProperty_iff K
    (TauCeti.FiniteTypeCommHopfAlgCat.of K T)).mp hsplit
  let eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative (ULift.{u, 0} (Fin r) →₀ ℤ)) :=
    { toLinearEquiv := LinearEquiv.ofLinearMap
        (TauCeti.FiniteTypeCommHopfAlgCat.toBialgHom iso.inv).toLinearMap
        (TauCeti.FiniteTypeCommHopfAlgCat.toBialgHom iso.hom).toLinearMap
        (by
          apply LinearMap.ext; intro x
          exact congrArg (fun f => TauCeti.FiniteTypeCommHopfAlgCat.toBialgHom f x) iso.hom_inv_id)
        (by
          apply LinearMap.ext; intro x
          exact congrArg (fun f => TauCeti.FiniteTypeCommHopfAlgCat.toBialgHom f x) iso.inv_hom_id)
      counit_comp := (TauCeti.FiniteTypeCommHopfAlgCat.toBialgHom iso.inv).counit_comp
      map_comp_comul := (TauCeti.FiniteTypeCommHopfAlgCat.toBialgHom iso.inv).map_comp_comul
      map_mul' := map_mul (TauCeti.FiniteTypeCommHopfAlgCat.toBialgHom iso.inv) }
  obtain ⟨eU, χ, e, h1, h2, h3⟩ := unipotent_torus_diagonalization_split T U hU act eT
  exact ⟨r, eT, eU, χ, e, h1, h2, h3⟩

private theorem symmetricAlgebra_ι_injective {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] : Function.Injective (SymmetricAlgebra.ι K V) := by
  classical
  let b := Module.finBasis K V; let e := SymmetricAlgebra.equivMvPolynomial b
  intro v₁ v₂ h; apply b.ext_elem; intro j
  have hev : ∀ v : V, MvPolynomial.aeval (Pi.single j (1 : K)) (e (SymmetricAlgebra.ι K V v)) =
      b.repr v j := fun v => by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, e, SymmetricAlgebra.equivMvPolynomial_ι_apply,
      MvPolynomial.aeval_X, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← hev v₁, ← hev v₂, congrArg e h]

private theorem mem_range_symmetricAlgebra_ι_of_primitive [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {x : SymmetricAlgebra K V}
    (hx : CoalgebraStruct.comul (R := K) x = x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x) :
    x ∈ LinearMap.range (SymmetricAlgebra.ι K V) := by
  classical
  let k := Module.finrank K V; let b := Module.finBasis K V
  let e := SymmetricAlgebra.equivMvPolynomial b; let p := e x
  let μ : SymmetricAlgebra K V ⊗[K] SymmetricAlgebra K V →ₐ[K] SymmetricAlgebra K V :=
    Algebra.TensorProduct.lmul' K
  let δ := SymmetricAlgebra.lift ((2 : K) • SymmetricAlgebra.ι K V)
  have hμΔ : μ.comp (Bialgebra.comulAlgHom K (SymmetricAlgebra K V)) = δ := by
    apply SymmetricAlgebra.algHom_ext; ext v; simp [δ, μ, two_smul, SymmetricAlgebra.comul_ι]
  have hδx : δ x = (2 : K) • x := by
    have h1 := AlgHom.congr_fun hμΔ x
    rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, hx, map_add] at h1
    simpa [μ, ← two_smul K] using h1.symm
  have heδ : e.toAlgHom.comp δ =
      (MvPolynomial.aeval (fun i : Fin k => (2 : K) • MvPolynomial.X i)).comp e.toAlgHom := by
    apply SymmetricAlgebra.algHom_ext; apply b.ext; intro i; simp [δ, e]
  have h2p : MvPolynomial.aeval (fun i : Fin k => (2 : K) • MvPolynomial.X i) p = (2 : K) • p := by
    simpa [p, hδx, map_smul] using (AlgHom.congr_fun heδ x).symm
  have haeval_mon : ∀ (d : Fin k →₀ ℕ) (c : K),
      MvPolynomial.aeval (fun i : Fin k => (2 : K) • MvPolynomial.X i)
        (MvPolynomial.monomial d c) =
      MvPolynomial.monomial d (((2 : K) ^ (d.sum fun _ n => n)) * c) := fun d c => by
    rw [MvPolynomial.aeval_monomial, Finsupp.prod]
    have hprod : ∀ s : Finset (Fin k),
        (∏ i ∈ s, ((2 : K) • (MvPolynomial.X i : MvPolynomial (Fin k) K)) ^ d i) =
        ((2 : K) ^ (∑ i ∈ s, d i)) •
          (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin k) K) ^ d i) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, ih, smul_pow,
          pow_add, smul_mul_smul_comm]
    rw [hprod d.support, Algebra.smul_def, ← mul_assoc, ← map_mul, ← MvPolynomial.C_eq_algebraMap,
      mul_comm c, MvPolynomial.monomial_eq]; rfl
  have hcoeff_zero : ∀ d : Fin k →₀ ℕ, d.sum (fun _ n => n) ≠ 1 → p.coeff d = 0 := fun d hd => by
    have haeval_d : (MvPolynomial.aeval (fun i : Fin k => (2 : K) • MvPolynomial.X i) p).coeff d =
        (2 : K) ^ (d.sum fun _ n => n) * p.coeff d := by
      conv_lhs => rw [p.as_sum, map_sum]
      simp_rw [haeval_mon]; rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
      by_cases hd' : d ∈ p.support
      · rw [Finset.sum_eq_single d]
        · simp
        · intro d' _ hne; simp [hne]
        · intro h; exact absurd hd' h
      · rw [MvPolynomial.notMem_support_iff.mp hd', mul_zero]
        exact Finset.sum_eq_zero fun d' h => by simp [show d' ≠ d from fun he => hd' (he ▸ h)]
    have hmul : ((2 : K) ^ (d.sum fun _ n => n) - 2) * p.coeff d = 0 := by
      have h1 := congrArg (fun q : MvPolynomial (Fin k) K => q.coeff d) h2p
      rw [haeval_d, MvPolynomial.coeff_smul, smul_eq_mul] at h1; rw [sub_mul, h1, sub_self]
    have hne : (2 : K) ^ (d.sum fun _ n => n) - 2 ≠ 0 := by
      rw [sub_ne_zero]; intro heq
      have hnat : (2 : ℕ) ^ (d.sum fun _ n => n) = 2 := by exact_mod_cast heq
      apply hd; rcases eq_or_ne (d.sum fun _ n => n) 0 with h0 | h0
      · rw [h0] at hnat; norm_num at hnat
      · by_contra h1
        have := le_trans (by decide : 4 ≤ 2 ^ 2)
          (Nat.pow_le_pow_right (by decide) (show 2 ≤ d.sum fun _ n => n by omega))
        omega
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hp_lin : p = ∑ i : Fin k, p.coeff (Finsupp.single i 1) • MvPolynomial.X i := by
    ext d; rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X, smul_eq_mul]
    by_cases hsum : d.sum (fun _ n => n) = 1
    · obtain ⟨j, hj⟩ : d.support.Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [Finsupp.sum, h] at hsum
      have hdj : d j = 1 := le_antisymm
        (hsum ▸ Finset.single_le_sum (f := fun m => d m) (fun _ _ => Nat.zero_le _) hj)
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
      have hd_eq : d = Finsupp.single j 1 := Finsupp.ext fun i => by
        by_cases hij : i = j
        · subst hij; simp [hdj]
        · rw [Finsupp.single_eq_of_ne hij]; by_contra hdi
          have hsub : ({j, i} : Finset (Fin k)) ⊆ d.support := fun m hm => by
            rcases Finset.mem_insert.mp hm with rfl | hm
            · exact hj
            · exact (Finset.mem_singleton.mp hm) ▸ Finsupp.mem_support_iff.mpr hdi
          have hle := Finset.sum_le_sum_of_subset (f := fun m => d m) hsub
          rw [Finset.sum_pair (Ne.symm hij)] at hle; rw [Finsupp.sum] at hsum
          have := Nat.pos_of_ne_zero hdi; omega
      rw [hd_eq, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [show Finsupp.single i 1 ≠ Finsupp.single j (1 : ℕ) from
          fun hs => hij (Finsupp.single_left_injective one_ne_zero hs)]
      · intro h; exact absurd (Finset.mem_univ j) h
    · rw [hcoeff_zero d hsum]; symm
      exact Finset.sum_eq_zero fun i _ => by
        simp [show Finsupp.single i 1 ≠ d from fun heq => hsum (by rw [← heq]; simp)]
  refine ⟨∑ i : Fin k, p.coeff (Finsupp.single i 1) • b i, e.injective ?_⟩
  rw [map_sum, map_sum]; simp only [map_smul, e, SymmetricAlgebra.equivMvPolynomial_ι_apply]
  exact hp_lin.symm

private noncomputable def symBialgEquivOfLinearEquiv {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V ≃ₗ[K] W) :
    SymmetricAlgebra K V ≃ₐc[K] SymmetricAlgebra K W :=
  let eAlg : SymmetricAlgebra K V ≃ₐ[K] SymmetricAlgebra K W := AlgEquiv.ofAlgHom
    (SymmetricAlgebra.lift ((SymmetricAlgebra.ι K W).comp f.toLinearMap))
    (SymmetricAlgebra.lift ((SymmetricAlgebra.ι K V).comp f.symm.toLinearMap))
    (by apply SymmetricAlgebra.algHom_ext; ext x; simp)
    (by apply SymmetricAlgebra.algHom_ext; ext x; simp)
  { toLinearEquiv := eAlg.toLinearEquiv
    counit_comp := LinearMap.ext <| AlgHom.congr_fun (by
      change (Bialgebra.counitAlgHom K _).comp eAlg.toAlgHom = Bialgebra.counitAlgHom K _
      apply SymmetricAlgebra.algHom_ext; ext x
      change CoalgebraStruct.counit (R := K) (eAlg (SymmetricAlgebra.ι K V x)) =
        CoalgebraStruct.counit (R := K) (SymmetricAlgebra.ι K V x)
      rw [show eAlg (SymmetricAlgebra.ι K V x) = SymmetricAlgebra.ι K W (f x) by simp [eAlg],
        SymmetricAlgebra.counit_ι, SymmetricAlgebra.counit_ι])
    map_comp_comul := LinearMap.ext <| AlgHom.congr_fun (by
      change (Algebra.TensorProduct.map eAlg.toAlgHom eAlg.toAlgHom).comp
          (Bialgebra.comulAlgHom K _) = (Bialgebra.comulAlgHom K _).comp eAlg.toAlgHom
      apply SymmetricAlgebra.algHom_ext; ext x
      simp [eAlg, Bialgebra.comulAlgHom_apply, SymmetricAlgebra.comul_ι])
    map_mul' := map_mul eAlg }

private theorem bialgEquiv_primitive {A B : Type*} [CommRing A] [Bialgebra K A] [CommRing B]
    [Bialgebra K B] (e : A ≃ₐc[K] B) {a : A}
    (ha : CoalgebraStruct.comul (R := K) a = a ⊗ₜ[K] 1 + 1 ⊗ₜ[K] a) :
    CoalgebraStruct.comul (R := K) (e a) = e a ⊗ₜ[K] 1 + 1 ⊗ₜ[K] e a := by
  have h : CoalgebraStruct.comul (R := K) (e a) =
      TensorProduct.map e.toLinearMap e.toLinearMap (CoalgebraStruct.comul (R := K) a) :=
    (LinearMap.congr_fun e.map_comp_comul a).symm
  rw [h, ha, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]
  change e a ⊗ₜ[K] e 1 + e 1 ⊗ₜ[K] e a = _; rw [map_one]

/-- Bialgebra diagonalization of a split torus action on an abelian finite-type unipotent
algebraic group $U$ over an algebraically closed field of characteristic zero: when
$\mathrm{Lie}(U)$
is abelian, `unipotentExpBialgEquivOfIsLieAbelian` gives a Hopf algebra isomorphism
$U \simeq_{\mathrm{bialg}} \mathrm{Sym}_K(K^k)$ intertwining the torus action with diagonal
weights $\chi : \mathrm{Fin}\, k \to M$. -/
theorem unipotent_torus_diagonalization_bialg_of_isLieAbelian [IsAlgClosed K] [CharZero K]
    (T U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K T] [Algebra.FiniteType K U]
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U)
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj)
    (hab : IsLieAbelian (Derivation K U (TauCeti.Bialgebra.CounitAlgebra K U K)))
    {M : Type u} [AddCommGroup M] (eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative M)) :
    let k := Module.finrank K (TauCeti.Bialgebra.CotangentSpace K U)
    ∃ (eU : U ≃ₐc[K] SymmetricAlgebra K (Fin k → K)) (χ : Fin k → M),
      (∀ j : Fin k,
        act.hom.unop.hom (eU.symm (SymmetricAlgebra.ι K (Fin k → K) (Pi.single j (1 : K)))) =
          eT.symm (MonoidAlgebra.single (Multiplicative.ofAdd (χ j)) (1 : K)) ⊗ₜ[K]
            eU.symm (SymmetricAlgebra.ι K (Fin k → K) (Pi.single j (1 : K)))) ∧
      (∀ j : Fin k,
        let eUMv : U ≃ₐ[K] MvPolynomial (Fin k) K :=
          eU.toAlgEquiv.trans (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin k)))
        (Algebra.TensorProduct.map eUMv.toAlgHom eT.toAlgEquiv.toAlgHom)
          (actionCoactAlgHom act (eUMv.symm (MvPolynomial.X j))) =
        MvPolynomial.X j ⊗ₜ[K] MonoidAlgebra.single (Multiplicative.ofAdd (χ j)) (1 : K)) := by
  classical
  have : Coalgebra.IsCocomm K T := isCocomm_of_bialgEquiv_monoidAlgebra eT
  have : IsReduced T := TauCeti.HopfAlgebra.isReduced_of_charZero K T
  have : FiniteDimensional K (TauCeti.Bialgebra.CotangentSpace K U) :=
    finiteDimensional_cotangentSpace_of_finiteType U
  let V := TauCeti.Bialgebra.CotangentSpace K U; let k := Module.finrank K V
  let e₀ := unipotentExpBialgEquivOfIsLieAbelian U hU hab
  let ιU : V →ₗ[K] U := e₀.symm.toLinearMap.comp (SymmetricAlgebra.ι K V)
  let W : Submodule K U := LinearMap.range ιU
  let eVW : V ≃ₗ[K] W :=
    LinearEquiv.ofInjective ιU (e₀.symm.injective.comp symmetricAlgebra_ι_injective)
  have : FiniteDimensional K W := Module.Finite.equiv eVW
  have hmemW : ∀ u : U,
      u ∈ W ↔ CoalgebraStruct.comul (R := K) u = u ⊗ₜ[K] 1 + 1 ⊗ₜ[K] u := fun u =>
    ⟨by rintro ⟨v, rfl⟩; exact bialgEquiv_primitive e₀.symm (SymmetricAlgebra.comul_ι K V v),
     fun hprim => by
      obtain ⟨v, hv⟩ := mem_range_symmetricAlgebra_ι_of_primitive (bialgEquiv_primitive e₀ hprim)
      exact ⟨v, e₀.injective (by
        change e₀ (e₀.symm (SymmetricAlgebra.ι K V v)) = e₀ u; rw [e₀.apply_symm_apply, hv])⟩⟩
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let proj : U →ₗ[K] W := W.projectionOnto W' hW'
  have hproj_sub : proj.comp W.subtype = LinearMap.id :=
    LinearMap.ext fun w => Submodule.projectionOnto_apply_left hW' w
  let coactW : W →ₗ[K] W ⊗[K] T :=
    (LinearMap.rTensor T proj).comp ((actionCoactAlgHom act).toLinearMap.comp W.subtype)
  have hcoactW : ∀ w : W, LinearMap.rTensor T W.subtype (coactW w) = actionCoactAlgHom act w.1 :=
    fun w => by
      apply tensor_eq_of_forall_right_algHom; intro φ
      rw [algRid_map_eq_linRid_lTensor, algRid_map_eq_linRid_lTensor]
      have hcomm : ∀ (f : U →ₗ[K] U) (z : U ⊗[K] T),
          TensorProduct.rid K U (LinearMap.lTensor U φ.toLinearMap (LinearMap.rTensor T f z)) =
          f (TensorProduct.rid K U (LinearMap.lTensor U φ.toLinearMap z)) := fun f z => by
        induction z using TensorProduct.inductionOn with
        | tmul a b => simp [map_smul] | add z₁ z₂ hz₁ hz₂ => simp [map_add, hz₁, hz₂]
      have hpt : TensorProduct.rid K U (LinearMap.lTensor U φ.toLinearMap
          (actionCoactAlgHom act w.1)) = actionPointBialgEquiv act (WithConv.toConv φ) w.1 := by
        rw [actionPointBialgEquiv_apply, ← algRid_map_eq_linRid_lTensor]
      have hstab : actionPointBialgEquiv act (WithConv.toConv φ) w.1 ∈ W :=
        (hmemW _).mpr (bialgEquiv_primitive _ ((hmemW _).mp w.2))
      rw [show LinearMap.rTensor T W.subtype (coactW w) =
          LinearMap.rTensor T (W.subtype.comp proj) (actionCoactAlgHom act w.1) by
        simp [coactW, LinearMap.rTensor_comp], hcomm, hpt, LinearMap.comp_apply]
      exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hW' ⟨_, hstab⟩)
  have hsub_rTensor_inj : ∀ {E : Type u} [AddCommGroup E] [Module K E],
      Function.Injective (LinearMap.rTensor E W.subtype) := by
    intro E _ _ x y hxy
    simpa [← LinearMap.rTensor_comp_apply, hproj_sub] using congrArg (LinearMap.rTensor E proj) hxy
  have hswap : ∀ {E : Type u} [AddCommGroup E] [Module K E] (g : T →ₗ[K] E) (z : W ⊗[K] T),
      LinearMap.rTensor E W.subtype (LinearMap.lTensor W g z) =
      LinearMap.lTensor U g (LinearMap.rTensor T W.subtype z) := fun g z => by
    induction z using TensorProduct.inductionOn with
    | tmul a b => rfl | add z₁ z₂ hz₁ hz₂ => simp [map_add, hz₁, hz₂]
  let _ := actionComodule act
  let _ : TauCeti.Comodule K T W :=
    { coact := coactW
      lTensor_counit_comp_coact := by
        ext w; apply hsub_rTensor_inj; simp only [LinearMap.comp_apply, hswap, hcoactW]
        exact LinearMap.congr_fun
          (TauCeti.Comodule.lTensor_counit_comp_coact (R := K) (C := T) (M := U)) w.1
      coassoc := by
        ext w; apply hsub_rTensor_inj
        have hL : ∀ z : W ⊗[K] T,
            LinearMap.rTensor (T ⊗[K] T) W.subtype
              ((TensorProduct.assoc K W T T).toLinearMap (LinearMap.rTensor T coactW z)) =
            (TensorProduct.assoc K U T T).toLinearMap
              (LinearMap.rTensor T (actionCoactAlgHom act).toLinearMap
                (LinearMap.rTensor T W.subtype z)) := fun z => by
          induction z using TensorProduct.inductionOn with
          | tmul a t =>
            rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
              AlgHom.toLinearMap_apply, Submodule.coe_subtype, ← hcoactW a]
            generalize coactW a = z'; induction z' using TensorProduct.inductionOn with
            | tmul a' t' => rfl
            | add w₁ w₂ hw₁ hw₂ => simp only [TensorProduct.add_tmul, map_add, hw₁, hw₂]
          | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
        simp only [LinearMap.comp_apply, hL, hswap, hcoactW]
        exact LinearMap.congr_fun (TauCeti.Comodule.coassoc (R := K) (C := T) (M := U)) w.1 }
  let π := eT.toBialgHom.toCoalgHom
  let b_raw := (TauCeti.DiagonalizableGroup.isInternal_weightSpace W π).collectedBasis
    (fun m => Module.Basis.ofVectorSpace K (TauCeti.DiagonalizableGroup.weightSpace W π m))
  let I_raw := (m : Multiplicative M) ×
    Module.Basis.ofVectorSpaceIndex K (TauCeti.DiagonalizableGroup.weightSpace W π m)
  have : Finite I_raw := Module.Finite.finite_basis b_raw
  let _ : Fintype I_raw := Fintype.ofFinite I_raw
  let eIdx : Fin k ≃ I_raw :=
    (finCongr (eVW.finrank_eq.trans (Module.finrank_eq_card_basis b_raw))).trans
      (Fintype.equivFin I_raw).symm
  let w : Module.Basis (Fin k) K W := b_raw.reindex eIdx.symm
  let χ : Fin k → M := fun j => Multiplicative.toAdd (eIdx j).1
  let v : Module.Basis (Fin k) K V := w.map eVW.symm
  let eU : U ≃ₐc[K] SymmetricAlgebra K (Fin k → K) :=
    e₀.trans (symBialgEquivOfLinearEquiv v.equivFun)
  have heU_symm_ι : ∀ j : Fin k,
      eU.symm (SymmetricAlgebra.ι K (Fin k → K) (Pi.single j (1 : K))) = (w j).1 := fun j => by
    have hvj : v.equivFun (v j) = Pi.single j (1 : K) := by ext i; simp [Pi.single_apply, eq_comm]
    have h1 : eU (w j).1 = SymmetricAlgebra.ι K (Fin k → K) (Pi.single j (1 : K)) := by
      rw [(congrArg Subtype.val (eVW.apply_symm_apply (w j))).symm]
      change symBialgEquivOfLinearEquiv v.equivFun
        (e₀ (e₀.symm (SymmetricAlgebra.ι K V (v j)))) = _
      rw [e₀.apply_symm_apply]
      change SymmetricAlgebra.lift _ (SymmetricAlgebra.ι K V (v j)) = _; simp [hvj]
    rw [← h1, eU.symm_apply_apply]
  have hcoact_wj : ∀ j : Fin k,
      actionCoactAlgHom act (w j).1 =
        (w j).1 ⊗ₜ[K] eT.symm (MonoidAlgebra.single (Multiplicative.ofAdd (χ j)) (1 : K)) :=
    fun j => by
      have hw_wt : w j ∈ TauCeti.DiagonalizableGroup.weightSpace W π (Multiplicative.ofAdd (χ j)) :=
        by
          rw [show w j = b_raw (eIdx j) by simp [w], DirectSum.IsInternal.collectedBasis_coe]
          exact (Module.Basis.ofVectorSpace K _ (eIdx j).2).2
      have h2 : LinearMap.lTensor U π.toLinearMap (actionCoactAlgHom act (w j).1) =
          (w j).1 ⊗ₜ[K] MonoidAlgebra.single (Multiplicative.ofAdd (χ j)) (1 : K) := by
        rw [← hcoactW (w j), ← hswap π.toLinearMap (coactW (w j))]
        have h1 : LinearMap.lTensor W π.toLinearMap (coactW (w j)) =
            w j ⊗ₜ[K] MonoidAlgebra.single (Multiplicative.ofAdd (χ j)) (1 : K) :=
          (TauCeti.DiagonalizableGroup.mem_weightSpace (R := K)).mp hw_wt
        rw [h1]; rfl
      have h3 := congrArg (LinearMap.lTensor U eT.symm.toLinearMap) h2
      have hid : eT.symm.toLinearMap.comp π.toLinearMap = LinearMap.id :=
        LinearMap.ext fun t => eT.symm_apply_apply t
      rw [← LinearMap.lTensor_comp_apply, hid, LinearMap.lTensor_id, LinearMap.id_apply,
        LinearMap.lTensor_tmul] at h3
      exact h3
  refine ⟨eU, χ, fun j => ?_, fun j => ?_⟩
  · rw [heU_symm_ι j]; apply (Algebra.TensorProduct.comm K T U).injective
    rw [← actionCoactAlgHom_apply, hcoact_wj j, Algebra.TensorProduct.comm_tmul]
  · dsimp only
    let eUMv : U ≃ₐ[K] MvPolynomial (Fin k) K :=
      eU.toAlgEquiv.trans (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin k)))
    have hsymm_X : eUMv.symm (MvPolynomial.X j) = (w j).1 := by
      change eU.symm ((SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin k))).symm
        (MvPolynomial.X j)) = (w j).1
      rw [SymmetricAlgebra.equivMvPolynomial_symm_X, Pi.basisFun_apply, heU_symm_ι j]
    rw [hsymm_X, hcoact_wj j, Algebra.TensorProduct.map_tmul, ← hsymm_X]
    change eUMv (eUMv.symm (MvPolynomial.X j)) ⊗ₜ[K]
      eT (eT.symm (MonoidAlgebra.single (Multiplicative.ofAdd (χ j)) (1 : K))) = _
    simp

end TorusDiagonalization

end Papers.arxiv_2510_16638
