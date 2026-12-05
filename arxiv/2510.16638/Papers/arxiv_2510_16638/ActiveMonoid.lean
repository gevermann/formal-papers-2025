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

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Papers.arxiv_2510_16638.AffineMonoid
public import Papers.arxiv_2510_16638.Defs
public import Papers.arxiv_2510_16638.DemazureRoots
public import Papers.arxiv_2510_16638.RootMonoid
public import Papers.arxiv_2510_16638.SemidirectProduct
public import Papers.arxiv_2510_16638.ToricConeRecovery
public import Papers.arxiv_2510_16638.ToricMonoidOpenBridge
public import Papers.arxiv_2510_16638.UnipotentLieExp

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.FreeModule.PID
import PaperLib.AlgebraicGeometry.Toric.NormalSeparated
import Papers.arxiv_2510_16638.ActiveTorusAction
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Unipotent
import TauCeti.Algebra.AlgebraicGroup.Unipotent.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Product

/-!
# Active Monoids and Classification Theorem

Formalization of Section 5 and Theorem 1.2 of Nistiuk and Zaitseva, *Root monoids and active
algebraic groups* (`arXiv:2510.16638`), on canonical `TauCeti.Algebra.AlgebraicGroup`,
`TauCeti.Toric`, and `Mathlib` carriers under standard Lean axioms:

- **Definition 5.1 & Remark 5.2**: `IsActiveSemidirect`, `isActiveSemidirect_iff_linearIndependent`,
  `remark_5_2_dim_le`, `rootMonoidUnitAction`, `rootMonoid_unitGroup_active_iff`.
- **Lemma 5.4**: `lemma_5_4_isLieAbelian` ($\mathrm{Lie}(U)$ abelian, $U$
  cocommutative, $U \cong \mathbb{G}_a^k$).
- **Proposition 5.3**: `prop_5_3_active_monoid_is_toric`.
- **Theorem 5.5 / Theorem 1.2 & Remark 5.6**:
  `theorem_5_5_active_monoid_classification`, `remark_5_6_exists_active_monoid`, and the
  non-degenerate witness `active_monoid_nonvacuous_witness`.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.Toric
open scoped TensorProduct

namespace Papers.arxiv_2510_16638

universe u

/-! ### Part 1: Definition 5.1 & Remark 5.2 -/

section ActiveSemidirect

/-- **Definition 5.1**: An internal semidirect product $G = U \leftthreetimes T$ is *active* if
$\dim T + \dim \mathrm{Im}\,\psi = \dim G$. -/
abbrev IsActiveSemidirect {K : Type u} [Field K] {U T : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action (CommHopfAlgCat.grpObj T) (CommHopfAlgCat.grpObj U)) : Prop :=
  IsActiveSemidirectGroup act

/-- Post-diagonalization activity criterion (Section 5): an internal semidirect product
$U \leftthreetimes T$ with diagonal torus weights $\chi : \iota \to M$ is active if and only if
the characters $\chi_i$ are $\mathbb{Z}$-linearly independent. -/
theorem isActiveSemidirect_iff_linearIndependent {K : Type u} [Field K]
    {ι : Type*} [Finite ι] {M : Type u} [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] {U T : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action (CommHopfAlgCat.grpObj T) (CommHopfAlgCat.grpObj U))
    (eU : U ≃ₐ[K] MvPolynomial ι K) (eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative M)) (χ : ι → M)
    (hwt : ∀ i : ι, Algebra.TensorProduct.map eU.toAlgHom eT.toAlgEquiv.toAlgHom
        (actionCoactAlgHom act (eU.symm (MvPolynomial.X i))) =
      MvPolynomial.X i ⊗ₜ[K] MonoidAlgebra.single (Multiplicative.ofAdd (χ i)) (1 : K)) :
    IsActiveSemidirect act ↔ LinearIndependent ℤ χ :=
  isActiveSemidirectGroup_iff_linearIndependent act eU eT χ hwt

/-- **Remark 5.2**: For any finite-type active semidirect product $G = U \leftthreetimes T$ over
an algebraically closed field $K$ with $T$ an algebraic torus, $\dim U \le \dim T$. -/
theorem remark_5_2_dim_le {K : Type u} [Field K] [IsAlgClosed K]
    {U T : CommHopfAlgCat.{u} K} [Algebra.FiniteType K U] [Algebra.FiniteType K T]
    (hT : TauCeti.torusCommHopfAlgProperty K (TauCeti.FiniteTypeCommHopfAlgCat.of K T))
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) (hact : IsActiveSemidirect act) :
    ringKrullDim U ≤ ringKrullDim T :=
  remark_5_2_dim_le_of_isActiveSemidirectGroup hT act hact

end ActiveSemidirect

/-! ### Part 2: Root Monoid Unit Group and Activity Criterion -/

section RootGroupBridge

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
variable {hi : IsIntegralLattice i} {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ}
variable {hτ : τ.IsFaceOf σ} {e₁ e₂ : ToricRay τ → (N →+ ℤ)}

/-- Canonical additive equivalence between `dualSemigroupPerp hi τ τ` and
`conePerpLattice hi hτ`. -/
noncomputable def dualSemigroupPerpEquivConePerpLattice (hi : IsIntegralLattice i)
    {τ : PointedCone ℝ V} (hτ : IsToricCone i τ) :
    dualSemigroupPerp hi τ τ ≃+ conePerpLattice hi hτ where
  toFun u := ⟨u.1.1, mem_conePerpLattice_iff.mpr
    ((mem_dualSemigroupPerp_iff_forall_ray hτ (PointedCone.IsFaceOf.refl τ) u.1).mp u.2)⟩
  invFun m := ⟨⟨m.1, conePerpLattice_mem_dualSemigroup m⟩, conePerpLattice_mem_dualSemigroupPerp m⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem dualSemigroupPerpEquivConePerpLattice_coe (hi : IsIntegralLattice i)
    {τ : PointedCone ℝ V} (hτ : IsToricCone i τ) (u : dualSemigroupPerp hi τ τ) :
    ((dualSemigroupPerpEquivConePerpLattice hi hτ u : conePerpLattice hi hτ) : N →+ ℤ) =
      u.1.1 := by rfl

@[simp]
theorem dualSemigroupPerpEquivConePerpLattice_symm_coe (hi : IsIntegralLattice i)
    {τ : PointedCone ℝ V} (hτ : IsToricCone i τ) (m : conePerpLattice hi hτ) :
    (((dualSemigroupPerpEquivConePerpLattice hi hτ).symm m : dualSemigroupPerp hi τ τ).1 :
      N →+ ℤ) = m.1 := by rfl

/-- The difference character $e_2^{(\rho)} - e_1^{(\rho)}$ viewed in `conePerpLattice`. -/
noncomputable def rootCharDiffPerp (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    (ρ : ToricRay τ) : conePerpLattice hi (hσ.of_isFaceOf hτ) :=
  dualSemigroupPerpEquivConePerpLattice hi (hσ.of_isFaceOf hτ) (rootCharDiff hcomp ρ)

theorem rootCharDiffPerp_coe (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) (ρ : ToricRay τ) :
    ((rootCharDiffPerp hcomp ρ : conePerpLattice hi (hσ.of_isFaceOf hτ)) : N →+ ℤ) =
      e₂ ρ - e₁ ρ :=
  rootCharDiff_coe hcomp ρ

private noncomputable def semidirectProductEquivSemidirectGroup {K : Type*} [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) :
    (Multiplicative (ToricRay τ → K) ⋊[rootTorusAction K hi τ (rootCharDiff hcomp)]
      (Multiplicative (dualSemigroupPerp hi τ τ) →* Kˣ)) ≃*
    SemidirectGroup K (ToricRay τ) (conePerpLattice hi (hσ.of_isFaceOf hτ))
      (rootCharDiffPerp hcomp) :=
  let eL := dualSemigroupPerpEquivConePerpLattice hi (hσ.of_isFaceOf hτ)
  let eM := AddEquiv.toMultiplicative eL
  { toFun := fun g => ⟨Multiplicative.toAdd g.left, g.right.comp eM.symm.toMonoidHom⟩
    invFun := fun g => ⟨Multiplicative.ofAdd g.alpha, g.torus.comp eM.toMonoidHom⟩
    left_inv := fun g => SemidirectProduct.ext (by simp) (by ext u; simp [eM])
    right_inv := fun g => SemidirectGroup.ext rfl (MonoidHom.ext fun m => by simp [eM])
    map_mul' := fun g h => SemidirectGroup.ext (funext fun ρ => by
      rw [SemidirectGroup.mul_alpha]
      simp only [SemidirectProduct.mul_left, toAdd_mul, Pi.add_apply, rootTorusAction_apply,
        MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [show eM.symm (Multiplicative.ofAdd (rootCharDiffPerp hcomp ρ)) =
          Multiplicative.ofAdd (rootCharDiff hcomp ρ) by
        change Multiplicative.ofAdd (eL.symm (eL (rootCharDiff hcomp ρ))) = _
        rw [eL.symm_apply_apply]]) (MonoidHom.ext fun _ => rfl) }

/-- Group isomorphism identifying `RootFaceGroup K hcomp` ($X_\tau(K)$) with `SemidirectGroup`
for the difference characters $\chi_\rho = e_2^{(\rho)} - e_1^{(\rho)} \in M(\tau)$. -/
noncomputable def rootFaceGroup_equiv_semidirectGroup (K : Type*) [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    RootFaceGroup K hcomp ≃*
      SemidirectGroup K (ToricRay τ) (conePerpLattice hi (hσ.of_isFaceOf hτ))
        (rootCharDiffPerp hcomp) :=
  (rootFaceGroup_mulEquiv K hcomp).trans (semidirectProductEquivSemidirectGroup hcomp)

/-- Group isomorphism identifying the unit group `(RootMonoidPoint K hcomp)ˣ` of a root monoid
over a field $K$ with `SemidirectGroup` for $\chi_\rho = e_2^{(\rho)} - e_1^{(\rho)}$. -/
noncomputable def rootUnitGroup_equiv_semidirectGroup (K : Type*) [Field K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    (RootMonoidPoint K hcomp)ˣ ≃*
      SemidirectGroup K (ToricRay τ) (conePerpLattice hi (hσ.of_isFaceOf hτ))
        (rootCharDiffPerp hcomp) :=
  (rootUnitGroup_mulEquiv K hcomp).trans (semidirectProductEquivSemidirectGroup hcomp)

private noncomputable def negFstSection (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    (ρ : ToricRay τ) : dualSemigroup hi τ :=
  ⟨-e₁ ρ, (mem_dualSemigroup_iff_primitiveGenerator hi (hσ.of_isFaceOf hτ) (-e₁ ρ)).mpr fun ρ' =>
    by by_cases h : ρ = ρ'
       · subst h; simp [hcomp.pairing_fst_self ρ]
       · simp [hcomp.pairing_fst_ne ρ ρ' (Ne.symm h)]⟩

private noncomputable def negSndSection (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂)
    (ρ : ToricRay τ) : dualSemigroup hi τ :=
  ⟨-e₂ ρ, (mem_dualSemigroup_iff_primitiveGenerator hi (hσ.of_isFaceOf hτ) (-e₂ ρ)).mpr fun ρ' =>
    by by_cases h : ρ = ρ'
       · subst h; simp [hcomp.pairing_snd_self ρ]
       · simp [hcomp.pairing_snd_ne ρ ρ' (Ne.symm h)]⟩

private theorem negFstSection_isDual (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) :
    IsDualRaySection hi (hσ.of_isFaceOf hτ) (negFstSection hcomp) :=
  (isDualRaySection_iff (hi := hi) (hτ := hσ.of_isFaceOf hτ)).mpr
    ⟨fun ρ => by simp [negFstSection, hcomp.pairing_fst_self ρ],
     fun ρ ρ' hne => by simp [negFstSection, hcomp.pairing_fst_ne ρ ρ' hne]⟩

private theorem negSndSection_isDual (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) :
    IsDualRaySection hi (hσ.of_isFaceOf hτ) (negSndSection hcomp) :=
  (isDualRaySection_iff (hi := hi) (hτ := hσ.of_isFaceOf hτ)).mpr
    ⟨fun ρ => by simp [negSndSection, hcomp.pairing_snd_self ρ],
     fun ρ ρ' hne => by simp [negSndSection, hcomp.pairing_snd_ne ρ ρ' hne]⟩

/-- Restricting a compatible family of Demazure roots $\{e_1^{(\rho)}, e_2^{(\rho)}\}$ from $\sigma$
to its face $\tau \preceq \sigma$ yields a compatible root family on $\tau$. -/
theorem compatibleRootFamily_of_face (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) :
    IsCompatibleRootFamily hi (hσ.of_isFaceOf hτ) (PointedCone.IsFaceOf.refl τ) e₁ e₂ := by
  have h := compatibleRootFamily_of_dualPair (hσ.of_isFaceOf hτ)
    (negFstSection_isDual hcomp) (negSndSection_isDual hcomp)
  rwa [show (fun ρ : ToricRay τ => -(negFstSection hcomp ρ).1) = e₁ from
      funext fun ρ => by simp [negFstSection],
    show (fun ρ : ToricRay τ => -(negSndSection hcomp ρ).1) = e₂ from
      funext fun ρ => by simp [negSndSection]] at h

private theorem rootComulAlgHom_face_eq_semidirect (K : Type*) [CommRing K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    rootComulAlgHom K (compatibleRootFamily_of_face hcomp) =
      semidirectComulAlgHom K (hσ.of_isFaceOf hτ)
        (negFstSection_isDual hcomp) (negSndSection_isDual hcomp) :=
  toricRing_algHom_ext fun u => by
    rw [prop_3_2_comult (hσ.of_isFaceOf hτ) (negFstSection_isDual hcomp)
      (negSndSection_isDual hcomp) u, rootComulAlgHom_charMonomial, rootComulLinear_charMonomial]
    refine Finset.sum_congr rfl fun c hc => congrArg (_ • ·) (congrArg₂ (· ⊗ₜ[K] ·)
      (congrArg (charMonomial K) (Subtype.ext (AddMonoidHom.ext fun n => by
        rw [rootShiftSnd_coe (compatibleRootFamily_of_face hcomp) hc,
          rootShiftSnd_coe (compatibleRootFamily_of_dualPair (hσ.of_isFaceOf hτ)
            (negFstSection_isDual hcomp) (negSndSection_isDual hcomp)) hc]; simp [negSndSection])))
      (congrArg (charMonomial K) (Subtype.ext (AddMonoidHom.ext fun n => by
        rw [rootShiftFstCompl_coe (compatibleRootFamily_of_face hcomp) hc,
          rootShiftFstCompl_coe (compatibleRootFamily_of_dualPair (hσ.of_isFaceOf hτ)
            (negFstSection_isDual hcomp) (negSndSection_isDual hcomp)) hc]; simp [negFstSection]))))

end RootGroupBridge

section RootGroupHopf

variable {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
variable {hi : IsIntegralLattice i} {σ τ : PointedCone ℝ V} {hσ : IsToricCone i σ}
variable {hτ : τ.IsFaceOf σ} {e₁ e₂ : ToricRay τ → (N →+ ℤ)}

/-- The algebraic unit group of a root monoid, modeled as the canonical internal semidirect
product action of $T = \mathrm{Spec}\,K[M(\tau)]$ on $\mathbb{G}_a^{\mathrm{Ray}(\tau)}$ with
weights $\chi_\rho = e_2^{(\rho)} - e_1^{(\rho)}$. -/
noncomputable def rootMonoidUnitAction (K : Type u) [Field K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    TauCeti.GrpObj.Action
      (CommHopfAlgCat.of K (MonoidAlgebra K
        (Multiplicative (conePerpLattice hi (hσ.of_isFaceOf hτ))))).grpObj
      (CommHopfAlgCat.of K (SymmetricAlgebra K (ToricRay τ → K))).grpObj :=
  gaSemidirectAction.{u, u, u} K (ToricRay τ) (conePerpLattice hi (hσ.of_isFaceOf hτ))
    (rootCharDiffPerp hcomp)

private noncomputable def rootMonoidUnitAction_bialgEquiv_aux (K : Type u) [Field K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    let χ : ToricRay τ → conePerpLattice hi (hσ.of_isFaceOf hτ) := fun ρ =>
      ⟨(negFstSection hcomp ρ).1 - (negSndSection hcomp ρ).1,
        alpha_sub_beta_mem_perp (hσ.of_isFaceOf hτ) (negFstSection_isDual hcomp)
          (negSndSection_isDual hcomp) ρ⟩
    (rootMonoidUnitAction K hcomp).coordinateHopfAlgebra ≃ₐc[K]
      (gaSemidirectAction.{u, u, u} K (ToricRay τ)
        (conePerpLattice hi (hσ.of_isFaceOf hτ)) χ).coordinateHopfAlgebra := by
  classical
  intro χ
  refine coordHopf_bialgEquiv_of_equiv (rootMonoidUnitAction K hcomp)
    (gaSemidirectAction.{u, u, u} K (ToricRay τ) (conePerpLattice hi (hσ.of_isFaceOf hτ)) χ)
    (BialgEquiv.refl K _) (BialgEquiv.refl K _) fun u => DFunLike.congr_fun
      (show (Algebra.TensorProduct.map (AlgHom.id K _) (AlgHom.id K _)).comp
            (rootMonoidUnitAction K hcomp).hom.unop.hom =
          (gaSemidirectAction.{u, u, u} K (ToricRay τ)
            (conePerpLattice hi (hσ.of_isFaceOf hτ)) χ).hom.unop.hom from
        SymmetricAlgebra.algHom_ext <| (Pi.basisFun K (ToricRay τ)).ext fun ρ => by
          simp only [Pi.basisFun_apply]
          change Algebra.TensorProduct.map (AlgHom.id K _) (AlgHom.id K _)
              ((gaSemidirectAction.{u, u, u} K (ToricRay τ) _ (rootCharDiffPerp hcomp)).hom.unop.hom
                (SymmetricAlgebra.ι K (ToricRay τ → K) (Pi.single ρ (1 : K)))) =
            (gaSemidirectAction.{u, u, u} K (ToricRay τ) _ χ).hom.unop.hom
              (SymmetricAlgebra.ι K (ToricRay τ → K) (Pi.single ρ (1 : K)))
          rw [gaSemidirectAction_hom_ι, gaSemidirectAction_hom_ι, Algebra.TensorProduct.map_tmul,
            AlgHom.id_apply, AlgHom.id_apply, show χ ρ = rootCharDiffPerp hcomp ρ from
              Subtype.ext <| AddMonoidHom.ext fun n => by
                rw [rootCharDiffPerp_coe]
                simp only [χ, negFstSection, negSndSection, AddMonoidHom.sub_apply,
                  AddMonoidHom.neg_apply]; ring]) u

/-- Explicit $K$-algebra isomorphism between the coordinate Hopf algebra of the algebraic unit
group `rootMonoidUnitAction K hcomp` and `ToricRing K hi τ`. -/
noncomputable def rootMonoidUnitAction_coordHopfEquiv (K : Type u) [Field K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    (rootMonoidUnitAction K hcomp).coordinateHopfAlgebra ≃ₐ[K] ToricRing K hi τ :=
  (rootMonoidUnitAction_bialgEquiv_aux K hcomp).toAlgEquiv.trans
    (semidirectCoordHopfEquivToricRing.{u, u} K (hσ.of_isFaceOf hτ)
      (negFstSection_isDual hcomp) (negSndSection_isDual hcomp))

/-- `rootMonoidUnitAction_coordHopfEquiv` intertwines the Hopf comultiplication with
`rootComulAlgHom` on the face $\tau$. -/
theorem rootMonoidUnitAction_coordHopfEquiv_comul (K : Type u) [Field K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    let e := rootMonoidUnitAction_coordHopfEquiv K hcomp
    (rootComulAlgHom K (compatibleRootFamily_of_face hcomp)).comp e.toAlgHom =
      (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom).comp
        (Bialgebra.comulAlgHom K (rootMonoidUnitAction K hcomp).coordinateHopfAlgebra) := by
  intro e; let e₁ := rootMonoidUnitAction_bialgEquiv_aux K hcomp
  let e₂ := semidirectCoordHopfEquivToricRing.{u, u} K (hσ.of_isFaceOf hτ)
    (negFstSection_isDual hcomp) (negSndSection_isDual hcomp)
  rw [rootComulAlgHom_face_eq_semidirect K hcomp]
  change (semidirectComulAlgHom K (hσ.of_isFaceOf hτ) (negFstSection_isDual hcomp)
      (negSndSection_isDual hcomp)).comp (e₂.toAlgHom.comp e₁.toAlgEquiv.toAlgHom) = _
  rw [← AlgHom.comp_assoc, semidirectCoordHopfEquivToricRing_comul.{u, u}, AlgHom.comp_assoc,
    show (Bialgebra.comulAlgHom K _).comp e₁.toAlgEquiv.toAlgHom =
      (Algebra.TensorProduct.map e₁.toAlgEquiv.toAlgHom e₁.toAlgEquiv.toAlgHom).comp
        (Bialgebra.comulAlgHom K (rootMonoidUnitAction K hcomp).coordinateHopfAlgebra) from
      AlgHom.ext fun x => (LinearMap.congr_fun e₁.map_comp_comul x).symm,
    ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp]; rfl

/-- `rootMonoidUnitAction_coordHopfEquiv` intertwines the Hopf counit with
`distinguishedPoint K hi τ τ le_rfl`. -/
theorem rootMonoidUnitAction_coordHopfEquiv_counit (K : Type u) [Field K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    let e := rootMonoidUnitAction_coordHopfEquiv K hcomp
    (distinguishedPoint K hi τ τ le_rfl).comp e.toAlgHom =
      Bialgebra.counitAlgHom K (rootMonoidUnitAction K hcomp).coordinateHopfAlgebra := by
  intro e; let e₁ := rootMonoidUnitAction_bialgEquiv_aux K hcomp
  let e₂ := semidirectCoordHopfEquivToricRing.{u, u} K (hσ.of_isFaceOf hτ)
    (negFstSection_isDual hcomp) (negSndSection_isDual hcomp)
  change (distinguishedPoint K hi τ τ le_rfl).comp (e₂.toAlgHom.comp e₁.toAlgEquiv.toAlgHom) = _
  rw [← AlgHom.comp_assoc, semidirectCoordHopfEquivToricRing_counit.{u, u},
    show (Bialgebra.counitAlgHom K _).comp e₁.toAlgEquiv.toAlgHom =
      Bialgebra.counitAlgHom K (rootMonoidUnitAction K hcomp).coordinateHopfAlgebra from
      AlgHom.ext fun x => LinearMap.congr_fun e₁.counit_comp x]

private theorem free_finite_conePerpLattice {N' V' : Type*} [AddCommGroup N'] [AddCommGroup V']
    [Module ℝ V'] {i' : N' →+ V'} (hi' : IsIntegralLattice i') {τ' : PointedCone ℝ V'}
    (hτ' : IsToricCone i' τ') :
    Module.Free ℤ (conePerpLattice hi' hτ') ∧ Module.Finite ℤ (conePerpLattice hi' hτ') := by
  have := hi'.free; have := hi'.finite
  let eDual : (N' →+ ℤ) ≃ₗ[ℤ] Module.Dual ℤ N' :=
    { toFun := AddMonoidHom.toIntLinearMap, invFun := LinearMap.toAddMonoidHom,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have : Module.Finite ℤ (N' →+ ℤ) := Module.Finite.equiv eDual.symm
  have : Module.Free ℤ (N' →+ ℤ) := Module.Free.of_equiv eDual.symm
  have : Module.Finite ℤ (conePerpLattice hi' hτ') :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (conePerpLattice hi' hτ').toIntSubmodule)
  have : Module.IsTorsionFree ℤ (conePerpLattice hi' hτ') :=
    inferInstanceAs (Module.IsTorsionFree ℤ (conePerpLattice hi' hτ').toIntSubmodule)
  exact ⟨Module.free_of_finite_type_torsion_free', inferInstance⟩

private theorem gaSemidirectAction_coact_weight {K : Type u} [Field K]
    {I : Type u} [Fintype I] {M : Type u} [AddCommGroup M] (χ : I → M) (r : I) :
    let eU := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K I)
    Algebra.TensorProduct.map eU.toAlgHom (BialgEquiv.refl K _).toAlgEquiv.toAlgHom
        (actionCoactAlgHom (gaSemidirectAction.{u, u, u} K I M χ) (eU.symm (MvPolynomial.X r))) =
      MvPolynomial.X r ⊗ₜ[K] MonoidAlgebra.single (Multiplicative.ofAdd (χ r)) (1 : K) := by
  intro eU; rw [actionCoactAlgHom_apply]; exact gaSemidirectAction_weight.{u, u, u} K I M χ r

/-- **Second part of Theorem 5.5 / Theorem 1.2**: The algebraic unit group
`rootMonoidUnitAction K hcomp` of a root monoid attached to a compatible family
$\{e_1^{(\rho)}, e_2^{(\rho)}\}$ is active if and only if the differences
$e_2^{(\rho)} - e_1^{(\rho)}$ are $\mathbb{Z}$-linearly independent. -/
theorem rootMonoid_unitGroup_active_iff {K : Type u} [Field K]
    (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂) [Fintype (ToricRay τ)] :
    IsActiveSemidirect (rootMonoidUnitAction K hcomp) ↔
      LinearIndependent ℤ (fun ρ : ToricRay τ => e₂ ρ - e₁ ρ) := by
  have ⟨_, _⟩ := free_finite_conePerpLattice hi (hσ.of_isFaceOf hτ)
  have hact_iff := isActiveSemidirect_iff_linearIndependent (rootMonoidUnitAction K hcomp)
    (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (ToricRay τ)))
    (BialgEquiv.refl K _) (rootCharDiffPerp hcomp)
    (gaSemidirectAction_coact_weight (rootCharDiffPerp hcomp))
  let incl := (conePerpLattice hi (hσ.of_isFaceOf hτ)).subtype.toIntLinearMap
  rw [hact_iff, show (fun ρ : ToricRay τ => e₂ ρ - e₁ ρ) = incl ∘ rootCharDiffPerp hcomp from
      funext fun ρ => (rootCharDiffPerp_coe hcomp ρ).symm,
    LinearMap.linearIndependent_iff incl (LinearMap.ker_eq_bot.mpr Subtype.val_injective)]

end RootGroupHopf

/-! ### Part 3: Lemma 5.4 (Abelian Unipotent Radical) -/

section CommutativeUnipotentRadical

private theorem exists_torus_ne_of_ne {K M : Type*} [Field K] [CharZero K] [AddCommGroup M]
    [Module.Free ℤ M] {m₁ m₂ : M} (hne : m₁ ≠ m₂) :
    ∃ t : Multiplicative M →* Kˣ,
      t (Multiplicative.ofAdd m₁) ≠ t (Multiplicative.ofAdd m₂) := by
  let b := Module.Free.chooseBasis ℤ M
  have hex : ∃ k, b.repr m₁ k ≠ b.repr m₂ k := by
    by_contra hall; push Not at hall; exact hne (b.repr.injective (Finsupp.ext hall))
  rcases hex with ⟨k, hk⟩; let u2 : Kˣ := Units.mk0 (2 : K) two_ne_zero
  let t : Multiplicative M →* Kˣ :=
    { toFun := fun x => u2 ^ (b.repr (Multiplicative.toAdd x) k), map_one' := by simp
      map_mul' := fun x y => by
        change u2 ^ (b.repr (Multiplicative.toAdd x + Multiplicative.toAdd y) k) = _
        rw [map_add, Finsupp.add_apply, zpow_add] }
  have hnat : ∀ n : ℕ, u2 ^ (n : ℤ) = 1 → n = 0 := fun n hn => by
    have h2 : 2 ^ n = 1 := Nat.cast_injective
      (by simpa [u2, zpow_natCast] using congrArg Units.val hn : ((2 ^ n : ℕ) : K) = ((1 : ℕ) : K))
    by_contra hne0
    have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (Nat.pos_of_ne_zero hne0); omega
  refine ⟨t, fun heq => hk (sub_eq_zero.mp ?_)⟩
  change u2 ^ (b.repr m₁ k) = u2 ^ (b.repr m₂ k) at heq
  have h1 : u2 ^ (b.repr m₁ k - b.repr m₂ k) = 1 := by rw [zpow_sub, mul_inv_eq_one.mpr heq]
  rcases Int.natAbs_eq (b.repr m₁ k - b.repr m₂ k) with hpos | hneg
  · have := hnat _ (by rwa [← hpos]); omega
  · have := hnat _ (by
      have h : (u2 ^ (b.repr m₁ k - b.repr m₂ k))⁻¹ = 1 := by rw [h1, inv_one]
      rwa [← zpow_neg, hneg, neg_neg] at h); omega

private theorem isLieAbelian_of_diagonal_linearIndependent {K ι M 𝔲 : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module.Free ℤ M] [LieRing 𝔲] [LieAlgebra K 𝔲]
    (e : Module.Basis ι K 𝔲) (χ : ι → M) (Ad : (Multiplicative M →* Kˣ) → (𝔲 ≃ₗ⁅K⁆ 𝔲))
    (hdiag : ∀ (t : Multiplicative M →* Kˣ) (i : ι),
      Ad t (e i) = (t (Multiplicative.ofAdd (χ i)) : K) • e i)
    (hχ : LinearIndependent ℤ χ) : IsLieAbelian 𝔲 := by
  classical
  have hne_add : ∀ i j r : ι, χ i + χ j ≠ χ r := fun i j r heq => by
    let f : ι →₀ ℤ := Finsupp.single i 1 + Finsupp.single j 1 - Finsupp.single r 1
    have hf0 : f = 0 := hχ <| by
      simp only [f, map_sub, map_add, Finsupp.linearCombination_single, one_smul, heq, sub_self,
        map_zero]
    have hfi := congrArg (fun g : ι →₀ ℤ => g i) hf0
    have hfj := congrArg (fun g : ι →₀ ℤ => g j) hf0
    simp only [f, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply,
      Finsupp.zero_apply] at hfi hfj
    by_cases hij : j = i <;> by_cases hir : r = i <;> by_cases hjr : r = j <;> simp_all
  have hbasis : ∀ i j : ι, ⁅e i, e j⁆ = 0 := fun i j => e.repr.injective <| by
    ext r; simp only [map_zero, Finsupp.zero_apply]
    obtain ⟨t, ht⟩ := exists_torus_ne_of_ne (K := K) (hne_add i j r)
    have hL : e.repr (Ad t ⁅e i, e j⁆) r =
        (t (Multiplicative.ofAdd (χ i + χ j)) : K) * e.repr ⁅e i, e j⁆ r := by
      rw [(Ad t).map_lie, hdiag t i, hdiag t j, smul_lie, lie_smul, smul_smul,
        ofAdd_add, map_mul, Units.val_mul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hR : e.repr (Ad t ⁅e i, e j⁆) r =
        e.repr ⁅e i, e j⁆ r * (t (Multiplicative.ofAdd (χ r)) : K) := by
      conv_lhs => rw [← e.linearCombination_repr ⁅e i, e j⁆]
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum,
        show (∑ s ∈ (e.repr ⁅e i, e j⁆).support, e.repr (Ad t (e.repr ⁅e i, e j⁆ s • e s))) r =
          ∑ s ∈ (e.repr ⁅e i, e j⁆).support, e.repr (Ad t (e.repr ⁅e i, e j⁆ s • e s)) r from
          map_sum (Finsupp.applyAddHom r) _ _]
      by_cases hr : r ∈ (e.repr ⁅e i, e j⁆).support
      · rw [Finset.sum_eq_single r (fun s _ hsr => by
            rw [map_smul, hdiag t s, smul_smul]; simp [Finsupp.single_eq_of_ne hsr.symm])
          (fun h => absurd hr h), map_smul, hdiag t r, smul_smul]; simp
      · rw [Finset.sum_eq_zero fun s hs => by
          rw [map_smul, hdiag t s, smul_smul]
          simp [Finsupp.single_eq_of_ne (fun h : r = s => hr (h ▸ hs))]]
        simp [Finsupp.notMem_support_iff.mp hr]
    exact (mul_eq_zero.mp (by linear_combination hL.symm.trans hR :
      ((t (Multiplicative.ofAdd (χ i + χ j)) : K) - (t (Multiplicative.ofAdd (χ r)) : K)) *
        e.repr ⁅e i, e j⁆ r = 0)).resolve_left (sub_ne_zero.mpr fun h => ht (Units.ext h))
  refine ⟨fun x y => ?_⟩
  rw [← e.linearCombination_repr x, ← e.linearCombination_repr y, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, ← neg_eq_zero, lie_skew]
  change (LieAlgebra.ad K 𝔲 _) (∑ i ∈ (e.repr x).support, (e.repr x) i • e i) = 0
  rw [map_sum]; refine Finset.sum_eq_zero fun i _ => ?_
  change ⁅∑ j ∈ (e.repr y).support, (e.repr y) j • e j, (e.repr x) i • e i⁆ = 0
  rw [← neg_eq_zero, lie_skew]
  change (LieAlgebra.ad K 𝔲 _) (∑ j ∈ (e.repr y).support, (e.repr y) j • e j) = 0
  rw [map_sum]; exact Finset.sum_eq_zero fun j _ => by
    change ⁅(e.repr x) i • e i, (e.repr y) j • e j⁆ = 0
    rw [smul_lie, lie_smul, hbasis i j, smul_zero, smul_zero]

/-- **Lemma 5.4**: Let $G = U \leftthreetimes T$ be an active semidirect
product of a finite-type unipotent algebraic group $U$ and an algebraic torus $T$ over an
algebraically closed field $K$ of characteristic zero. Then $\mathrm{Lie}(U)$ is abelian, $U$ is
commutative (cocommutative coordinate Hopf algebra), and $U \cong \mathbb{G}_a^k$ as algebraic
groups. -/
theorem lemma_5_4_isLieAbelian {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    (T U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K T] [Algebra.FiniteType K U]
    (hT : TauCeti.torusCommHopfAlgProperty K (TauCeti.FiniteTypeCommHopfAlgCat.of K T))
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U)
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) (hact : IsActiveSemidirect act) :
    IsLieAbelian (Derivation K U (TauCeti.Bialgebra.CounitAlgebra K U K)) ∧
    Coalgebra.IsCocomm K U ∧
    Nonempty (U ≃ₐc[K] SymmetricAlgebra K
      (Fin (Module.finrank K (TauCeti.Bialgebra.CotangentSpace K U)) → K)) := by
  obtain ⟨r, eT, eU, χ, e, hcoact, _, hlie⟩ := lemma_3_1_diagonalization T U hT hU act
  have : Module.Free ℤ (ULift.{u, 0} (Fin r) →₀ ℤ) :=
    Module.Free.finsupp ℤ ℤ (ULift.{u, 0} (Fin r))
  have : Module.Finite ℤ (ULift.{u, 0} (Fin r) →₀ ℤ) := Module.Finite.finsupp
  have hab : IsLieAbelian (Derivation K U (TauCeti.Bialgebra.CounitAlgebra K U K)) :=
    isLieAbelian_of_diagonal_linearIndependent e χ
      (fun t => actionPointLieEquiv act
        (WithConv.toConv ((TauCeti.DiagonalizableGroup.point t).comp eT.toAlgEquiv.toAlgHom)))
      hlie ((isActiveSemidirect_iff_linearIndependent act eU eT χ hcoact).mp hact)
  exact ⟨hab, isCocomm_of_isLieAbelian U hU hab, exists_bialgEquiv_ga_of_isLieAbelian U hU hab⟩

end CommutativeUnipotentRadical

/-! ### Part 4: Proposition 5.3 & Theorem 5.5 / Theorem 1.2 -/

section ActiveMonoidClassification

private noncomputable def monoidAlgebraBialgEquivOfAddEquiv (K : Type*) [CommRing K]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] (e : M₁ ≃+ M₂) :
    MonoidAlgebra K (Multiplicative M₁) ≃ₐc[K] MonoidAlgebra K (Multiplicative M₂) :=
  let eAlg := MonoidAlgebra.domCongr K K e.toMultiplicative
  BialgEquiv.ofAlgEquiv eAlg
    (MonoidAlgebra.algHom_ext (fun g => by
      change Coalgebra.counit (R := K) (eAlg (MonoidAlgebra.single g (1 : K))) = _
      rw [show eAlg (MonoidAlgebra.single g (1 : K)) =
        MonoidAlgebra.single (e.toMultiplicative g) (1 : K) from
          MonoidAlgebra.domCongr_single e.toMultiplicative g 1]; simp) (by ext))
    (MonoidAlgebra.algHom_ext (fun g => by
      change TensorProduct.map eAlg.toLinearMap eAlg.toLinearMap
          (Coalgebra.comul (R := K) (MonoidAlgebra.single g (1 : K))) =
        Coalgebra.comul (R := K) (eAlg (MonoidAlgebra.single g (1 : K)))
      rw [show eAlg (MonoidAlgebra.single g (1 : K)) =
        MonoidAlgebra.single (e.toMultiplicative g) (1 : K) from
          MonoidAlgebra.domCongr_single e.toMultiplicative g 1]; simp [eAlg]) (by ext))

private theorem monoidAlgebraBialgEquivOfAddEquiv_single (K : Type*) [CommRing K]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] (e : M₁ ≃+ M₂) (m : M₁) :
    monoidAlgebraBialgEquivOfAddEquiv K e
        (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : K)) =
      MonoidAlgebra.single (Multiplicative.ofAdd (e m)) (1 : K) :=
  MonoidAlgebra.domCongr_single (R := K) (A := K) e.toMultiplicative (Multiplicative.ofAdd m) 1

private noncomputable def uliftFinsuppEquivFinFun (r : ℕ) :
    (ULift.{u, 0} (Fin r) →₀ ℤ) ≃+ (Fin r → ℤ) where
  toFun f s := f (ULift.up s)
  invFun v := Finsupp.equivFunOnFinite.symm fun s : ULift.{u, 0} (Fin r) => v s.down
  left_inv f := by ext ⟨s⟩; simp
  right_inv v := by ext s; simp
  map_add' _ _ := rfl

private theorem isIntegrallyClosed_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) [IsIntegrallyClosed R] : IsIntegrallyClosed S := by
  let eF : FractionRing R ≃+* FractionRing S := IsFractionRing.ringEquivOfRingEquiv e
  refine (isIntegrallyClosed_iff (FractionRing S)).mpr ?_; intro x ⟨p, hmon, heval⟩
  have hcomm : ∀ r : R, eF (algebraMap R (FractionRing R) r) =
      algebraMap S (FractionRing S) (e r) := fun r => IsLocalization.ringEquivOfRingEquiv_eq _ r
  have hintR : IsIntegral R (eF.symm x) := ⟨p.map e.symm.toRingHom, hmon.map e.symm.toRingHom, by
    rw [Polynomial.eval₂_map, show (algebraMap R (FractionRing R)).comp e.symm.toRingHom =
        eF.symm.toRingHom.comp (algebraMap S (FractionRing S)) from RingHom.ext fun s =>
          eF.injective (by simp [hcomm])]
    change Polynomial.eval₂ (eF.symm.toRingHom.comp (algebraMap S (FractionRing S)))
      (eF.symm.toRingHom x) p = 0
    rw [← Polynomial.hom_eval₂, heval, map_zero]⟩
  obtain ⟨r, hr⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R) (K := FractionRing R)).mp hintR
  exact ⟨e r, by rw [← hcomm r, hr, RingEquiv.apply_symm_apply]⟩

private theorem tensorProduct_map_injective_of_field {K A B : Type*} [Field K]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] (f : A →ₐ[K] B)
    (hf : Function.Injective f) : Function.Injective (Algebra.TensorProduct.map f f) := by
  obtain ⟨r, hr⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  intro x y hxy; have h := congrArg (TensorProduct.map r r) hxy
  change (TensorProduct.map r r ∘ₗ TensorProduct.map f.toLinearMap f.toLinearMap) x =
    (TensorProduct.map r r ∘ₗ TensorProduct.map f.toLinearMap f.toLinearMap) y at h
  rwa [← TensorProduct.map_comp, hr, TensorProduct.map_id, LinearMap.id_apply,
    LinearMap.id_apply] at h

private theorem counit_eq_of_comul_counit_right {K A B : Type*} [CommRing K]
    [CommRing A] [Bialgebra K A] [CommRing B] [Algebra K B]
    (eA : A ≃ₐ[K] B) (ΔB : B →ₐ[K] B ⊗[K] B) (εB : B →ₐ[K] K)
    (hcomul : ΔB.comp eA.toAlgHom =
      (Algebra.TensorProduct.map eA.toAlgHom eA.toAlgHom).comp (Bialgebra.comulAlgHom K A))
    (hright : (Algebra.TensorProduct.rid K K B).toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id K B) εB).comp ΔB) = AlgHom.id K B) :
    εB.comp eA.toAlgHom = Bialgebra.counitAlgHom K A := by
  let ε₁ := εB.comp eA.toAlgHom; let ε₂ := Bialgebra.counitAlgHom K A
  have hrightA : ∀ a : A,
      TensorProduct.rid K A (ε₁.toLinearMap.lTensor A (Coalgebra.comul (R := K) a)) = a := fun a =>
    eA.injective <| by
      have h1 := AlgHom.congr_fun hright (eA a); have h2 := AlgHom.congr_fun hcomul a
      simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgHom.id_apply,
        Bialgebra.comulAlgHom_apply] at h1 h2; rw [h2] at h1
      refine (?_ : eA _ = _).trans h1; generalize Coalgebra.comul (R := K) a = z
      induction z using TensorProduct.inductionOn with
      | tmul _ _ => simp [ε₁, Algebra.smul_def] | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  ext a
  have h1 : ε₁ a = TensorProduct.lid K K
      (TensorProduct.map ε₂.toLinearMap ε₁.toLinearMap (Coalgebra.comul (R := K) a)) := by
    conv_lhs => rw [← (by simp [ε₂] :
      TensorProduct.lid K A (ε₂.toLinearMap.rTensor A (Coalgebra.comul (R := K) a)) = a)]
    generalize Coalgebra.comul (R := K) a = z
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [Algebra.smul_def] | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  have h2 : ε₂ a = TensorProduct.rid K K
      (TensorProduct.map ε₂.toLinearMap ε₁.toLinearMap (Coalgebra.comul (R := K) a)) := by
    conv_lhs => rw [← hrightA a]
    generalize Coalgebra.comul (R := K) a = z
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [Algebra.smul_def] | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  exact h1.trans ((by
    generalize TensorProduct.map ε₂.toLinearMap ε₁.toLinearMap (Coalgebra.comul (R := K) a) = w
    induction w using TensorProduct.inductionOn with
    | tmul _ _ => simp [mul_comm] | add _ _ h₁ h₂ => simp [map_add, h₁, h₂] :
    TensorProduct.lid K K _ = TensorProduct.rid K K _).trans h2.symm)

private theorem active_semidirect_ulift_diagonalization {K : Type u} [Field K] [IsAlgClosed K]
    [CharZero K] (T U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K T] [Algebra.FiniteType K U]
    (hT : TauCeti.torusCommHopfAlgProperty K (TauCeti.FiniteTypeCommHopfAlgCat.of K T))
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U)
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) (hact : IsActiveSemidirect act) :
    let k := Module.finrank K (TauCeti.Bialgebra.CotangentSpace K U)
    ∃ (r : ℕ) (eT₀ : T ≃ₐc[K] MonoidAlgebra K (Multiplicative (ULift.{u, 0} (Fin r) →₀ ℤ)))
      (eU : U ≃ₐc[K] SymmetricAlgebra K (Fin k → K))
      (χ₀ : Fin k → (ULift.{u, 0} (Fin r) →₀ ℤ)),
      LinearIndependent ℤ χ₀ ∧
      ∀ j : Fin k,
        act.hom.unop.hom (eU.symm (SymmetricAlgebra.ι K (Fin k → K) (Pi.single j (1 : K)))) =
          eT₀.symm (MonoidAlgebra.single (Multiplicative.ofAdd (χ₀ j)) (1 : K)) ⊗ₜ[K]
            eU.symm (SymmetricAlgebra.ι K (Fin k → K) (Pi.single j (1 : K))) := by
  intro k; have hab := (lemma_5_4_isLieAbelian T U hT hU act hact).1
  obtain ⟨r, eT₀, _, _, _, _, _, _⟩ := lemma_3_1_diagonalization T U hT hU act
  obtain ⟨eU, χ₀, hact₀, hcoact₀⟩ :=
    unipotent_torus_diagonalization_bialg_of_isLieAbelian T U hU act hab eT₀
  have : Module.Free ℤ (ULift.{u, 0} (Fin r) →₀ ℤ) :=
    Module.Free.finsupp ℤ ℤ (ULift.{u, 0} (Fin r))
  have : Module.Finite ℤ (ULift.{u, 0} (Fin r) →₀ ℤ) := Module.Finite.finsupp
  let eUMv := eU.toAlgEquiv.trans (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin k)))
  exact ⟨r, eT₀, eU, χ₀, (isActiveSemidirect_iff_linearIndependent act eUMv eT₀ χ₀ hcoact₀).mp hact,
    hact₀⟩

private theorem isOpenImmersion_range_of_equiv {K A B C : Type u} [Field K]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    (φ : A →ₐ[K] B) (eG : B ≃ₐ[K] C) (hφ_inj : Function.Injective φ)
    (hopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom))) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (eG.toAlgHom.comp φ).range.val.toRingHom)) := by
  let j := eG.toAlgHom.comp φ; let eA' := AlgEquiv.ofInjective j (eG.injective.comp hφ_inj)
  have hfactor : CommRingCat.ofHom j.range.val.toRingHom =
      CommRingCat.ofHom eA'.symm.toRingEquiv.toRingHom ≫
        CommRingCat.ofHom φ.toRingHom ≫ CommRingCat.ofHom eG.toRingEquiv.toRingHom := by
    ext x; rcases x with ⟨_, ⟨a, rfl⟩⟩
    change j a = eG (φ (eA'.symm (eA' a))); rw [AlgEquiv.symm_apply_apply]; rfl
  have : IsIso (CommRingCat.ofHom eG.toRingEquiv.toRingHom) :=
    ⟨CommRingCat.ofHom eG.symm.toRingEquiv.toRingHom,
      CommRingCat.hom_ext <| RingHom.ext eG.symm_apply_apply,
      CommRingCat.hom_ext <| RingHom.ext eG.apply_symm_apply⟩
  have : IsIso (CommRingCat.ofHom eA'.symm.toRingEquiv.toRingHom) :=
    ⟨CommRingCat.ofHom eA'.toRingEquiv.toRingHom,
      CommRingCat.hom_ext <| RingHom.ext eA'.apply_symm_apply,
      CommRingCat.hom_ext <| RingHom.ext eA'.symm_apply_apply⟩
  rw [hfactor, Spec.map_comp, Spec.map_comp, Category.assoc]; infer_instance

private theorem active_monoid_toric_pipeline_aux {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {k r : ℕ} {T U : CommHopfAlgCat.{u} K} {act : TauCeti.GrpObj.Action T.grpObj U.grpObj}
    {A : Type u} [CommRing A] [Bialgebra K A] [Algebra.FiniteType K A]
    [IsDomain A] [IsIntegrallyClosed A] (φ : A →ₐc[K] act.coordinateHopfAlgebra)
    (hopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.toAlgHom.toRingHom)))
    (eU : U ≃ₐc[K] SymmetricAlgebra K (Fin k → K))
    (eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative (Fin r → ℤ)))
    {χ : Fin k → (Fin r → ℤ)} (hχ : LinearIndependent ℤ χ)
    (hwt : ∀ j : Fin k,
      act.hom.unop.hom (eU.symm (SymmetricAlgebra.ι K (Fin k → K) (Pi.single j (1 : K)))) =
        eT.symm (MonoidAlgebra.single (Multiplicative.ofAdd (χ j)) (1 : K)) ⊗ₜ[K]
          eU.symm (SymmetricAlgebra.ι K (Fin k → K) (Pi.single j (1 : K)))) :
    let ιT := (act.coordinateInr.hom.comp φ).mapDomain
    ∃ (σ : PointedCone ℝ (Fin (k + r) → ℝ)) (_ : IsToricCone (stdLatticeMap (k + r)) σ)
      (hτ_face : (stdOrthantFaceCone k r).IsFaceOf σ)
      (eA : A ≃ₐ[K] ToricRing K (stdIntegralLattice (k + r)) σ)
      (eG : act.coordinateHopfAlgebra ≃ₐ[K]
        ToricRing K (stdIntegralLattice (k + r)) (stdOrthantFaceCone k r)),
      eG.toAlgHom.comp φ.toAlgHom =
        (AddMonoidAlgebra.mapDomainAlgHom K K
          (AddSubmonoid.inclusion
            (dualSemigroup_anti (stdIntegralLattice (k + r)) hτ_face.le))).comp eA.toAlgHom ∧
      (semidirectComulAlgHom K (stdOrthantFaceCone_isRegularCone k r).toIsToricCone
        (stdDualRayA_isDual k r) (stdDualRayB_isDual k r χ)).comp
          (eG.toAlgHom.comp φ.toAlgHom) =
        (Algebra.TensorProduct.map (eG.toAlgHom.comp φ.toAlgHom) (eG.toAlgHom.comp φ.toAlgHom)).comp
          (Bialgebra.comulAlgHom K A) ∧
      (∀ (t₁ t₂ : WithConv (T →ₐ[K] K)) (x : ToricPoint K (stdIntegralLattice (k + r)) σ),
        ((ιT t₁ * WithConv.toConv (x.comp eA.toAlgHom) * ιT t₂⁻¹).ofConv).comp eA.symm.toAlgHom =
          torusActPoint (stdThetaHom eT χ (t₁, t₂)) x) := by
  classical
  intro ιT
  obtain ⟨eG, heG_comul, hπS_perp, hπS_ray⟩ := stdSemidirectToricEquiv act eU eT χ hwt
  let hi := stdIntegralLattice (k + r); let τ := stdOrthantFaceCone k r
  let hτ := (stdOrthantFaceCone_isRegularCone k r).toIsToricCone
  let ΔS := semidirectComulAlgHom K hτ (stdDualRayA_isDual k r) (stdDualRayB_isDual k r χ)
  let j := eG.toAlgHom.comp φ.toAlgHom; let A' := j.range
  have : Nontrivial act.coordinateHopfAlgebra := eG.symm.injective.nontrivial
  have hφ_inj := injective_of_isOpenImmersion_specMap φ.toAlgHom.toRingHom hopen
  let eA' := AlgEquiv.ofInjective j (eG.injective.comp hφ_inj)
  have hft' : Algebra.FiniteType K A' := Algebra.FiniteType.equiv ‹Algebra.FiniteType K A› eA'
  have hnorm' : IsIntegrallyClosed A' := isIntegrallyClosed_of_ringEquiv eA'.toRingEquiv
  have hcomul_j : ΔS.comp j = (Algebra.TensorProduct.map j j).comp (Bialgebra.comulAlgHom K A) := by
    have h2 : (Bialgebra.comulAlgHom K _).comp φ.toAlgHom =
        (Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom).comp (Bialgebra.comulAlgHom K A) :=
      AlgHom.ext fun a => (LinearMap.congr_fun (CoalgHomClass.map_comp_comul φ) a).symm
    change ΔS.comp (eG.toAlgHom.comp φ.toAlgHom) = _
    rw [← AlgHom.comp_assoc, heG_comul, AlgHom.comp_assoc, h2, ← AlgHom.comp_assoc,
      ← Algebra.TensorProduct.map_comp]
  let πS : ToricRing K hi τ →ₐ[K] MonoidAlgebra K (Multiplicative (Fin r → ℤ)) :=
    eT.toAlgEquiv.toAlgHom.comp (act.coordinateInr.hom.toAlgHom.comp eG.symm.toAlgHom)
  let L_A : WithConv (T →ₐ[K] K) → (A →ₐ[K] A) := fun t =>
    (Algebra.TensorProduct.lid K A).toAlgHom.comp
      ((Algebra.TensorProduct.map (ιT t).ofConv (.id K A)).comp (Bialgebra.comulAlgHom K A))
  let R_A : WithConv (T →ₐ[K] K) → (A →ₐ[K] A) := fun t =>
    (Algebra.TensorProduct.rid K K A).toAlgHom.comp
      ((Algebra.TensorProduct.map (.id K A) (ιT t⁻¹).ofConv).comp (Bialgebra.comulAlgHom K A))
  have hLR_j : ∀ t₁ t₂ : WithConv (T →ₐ[K] K),
      j.comp ((R_A t₂).comp (L_A t₁)) = (torusActAlgHom (stdThetaHom eT χ (t₁, t₂))).comp j := by
    intro t₁ t₂
    let f₁ : ToricRing K hi τ →ₐ[K] K := t₁.ofConv.comp (eT.symm.toAlgEquiv.toAlgHom.comp πS)
    let f₂ : ToricRing K hi τ →ₐ[K] K := (t₂⁻¹).ofConv.comp (eT.symm.toAlgEquiv.toAlgHom.comp πS)
    let L_G : ToricRing K hi τ →ₐ[K] ToricRing K hi τ :=
      (Algebra.TensorProduct.lid K _).toAlgHom.comp
        ((Algebra.TensorProduct.map f₁ (.id K _)).comp ΔS)
    let R_G : ToricRing K hi τ →ₐ[K] ToricRing K hi τ :=
      (Algebra.TensorProduct.rid K K _).toAlgHom.comp
        ((Algebra.TensorProduct.map (.id K _) f₂).comp ΔS)
    have hf_j : ∀ (t : WithConv (T →ₐ[K] K)) (b : A),
        t.ofConv (eT.symm (πS (j b))) = (ιT t).ofConv b := fun t b => by
      change t.ofConv (eT.symm (eT.toAlgEquiv (act.coordinateInr.hom (eG.symm (eG (φ b)))))) = _
      rw [eG.symm_apply_apply]; change t.ofConv (eT.symm (eT _)) = _
      rw [eT.symm_apply_apply]; simp [ιT, BialgHom.mapDomain_apply]
    have hL_comm : j.comp (L_A t₁) = L_G.comp j := AlgHom.ext fun a => by
      change j ((Algebra.TensorProduct.lid K A)
        ((Algebra.TensorProduct.map (ιT t₁).ofConv (.id K A))
        (Coalgebra.comul (R := K) a))) =
        (Algebra.TensorProduct.lid K _) ((Algebra.TensorProduct.map f₁ (.id K _)) (ΔS (j a)))
      have hc := AlgHom.congr_fun hcomul_j a
      simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply] at hc
      rw [hc]; generalize Coalgebra.comul (R := K) a = z
      induction z using TensorProduct.inductionOn with
      | tmul b₁ b₂ => simp [f₁, hf_j] | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    have hR_comm : j.comp (R_A t₂) = R_G.comp j := AlgHom.ext fun a => by
      change j ((Algebra.TensorProduct.rid K K A)
        ((Algebra.TensorProduct.map (.id K A) (ιT t₂⁻¹).ofConv) (Coalgebra.comul (R := K) a))) =
        (Algebra.TensorProduct.rid K K _) ((Algebra.TensorProduct.map (.id K _) f₂) (ΔS (j a)))
      have hc := AlgHom.congr_fun hcomul_j a
      simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply] at hc
      rw [hc]; generalize Coalgebra.comul (R := K) a = z
      induction z using TensorProduct.inductionOn with
      | tmul b₁ b₂ => simp [f₂, hf_j] | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    have hf₂_val : ∀ v : Fin r → ℤ,
        (t₂⁻¹).ofConv (eT.symm (MonoidAlgebra.single (Multiplicative.ofAdd v) (1 : K))) =
          ((evalTorusOfBialgEquiv eT t₂ (Multiplicative.ofAdd v))⁻¹ : Kˣ) := fun v =>
      (evalTorusOfBialgEquiv_val eT t₂⁻¹ (Multiplicative.ofAdd v)).symm.trans <|
        congrArg (fun ψ : Multiplicative (Fin r → ℤ) →* Kˣ => (ψ (Multiplicative.ofAdd v) : K))
          (map_inv (evalTorusOfBialgEquiv eT) t₂)
    have hπS_perp' : ∀ m : conePerpLattice hi hτ,
        πS (charMonomial K ⟨m.1, conePerpLattice_mem_dualSemigroup m⟩) =
          MonoidAlgebra.single (Multiplicative.ofAdd (stdOrthantFacePerpEquiv k r m)) (1 : K) :=
      hπS_perp
    have hπS_ray' : ∀ ρ : ToricRay τ,
        πS (charMonomial K (stdDualRayA k r ρ)) = 0 := hπS_ray
    have hf₁_ray : ∀ ρ : ToricRay τ, f₁ (charMonomial K (stdDualRayA k r ρ)) = 0 := fun ρ => by
      simp [f₁, hπS_ray']
    have hf₂_ray : ∀ ρ : ToricRay τ, f₂ (charMonomial K (stdDualRayA k r ρ)) = 0 := fun ρ => by
      simp [f₂, hπS_ray']
    have hf₁_perp : ∀ m : conePerpLattice hi hτ,
        f₁ (charMonomial K ⟨m.1, conePerpLattice_mem_dualSemigroup m⟩) =
          (evalTorusOfBialgEquiv eT t₁
            (Multiplicative.ofAdd (stdOrthantFacePerpEquiv k r m)) : K) := fun m => by
      simp only [f₁, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, hπS_perp',
        evalTorusOfBialgEquiv_val]
      rfl
    have hf₂_perp : ∀ m : conePerpLattice hi hτ,
        f₂ (charMonomial K ⟨m.1, conePerpLattice_mem_dualSemigroup m⟩) =
          ((evalTorusOfBialgEquiv eT t₂
            (Multiplicative.ofAdd (stdOrthantFacePerpEquiv k r m)))⁻¹ : Kˣ) := fun m => by
      simp only [f₂, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, hπS_perp']
      exact hf₂_val (stdOrthantFacePerpEquiv k r m)
    have hRL_ray : ∀ ρ : ToricRay τ,
        R_G (L_G (charMonomial K (stdDualRayA k r ρ))) =
          torusActAlgHom (stdThetaHom eT χ (t₁, t₂)) (charMonomial K (stdDualRayA k r ρ)) :=
      fun ρ => by
        let χρ : conePerpLattice hi hτ :=
          ⟨(stdDualRayA k r ρ).1 - (stdDualRayB k r χ ρ).1,
           alpha_sub_beta_mem_perp hτ (stdDualRayA_isDual k r) (stdDualRayB_isDual k r χ) ρ⟩
        have hL : L_G (charMonomial K (stdDualRayA k r ρ)) =
            (evalTorusOfBialgEquiv eT t₁
              (Multiplicative.ofAdd (χ (stdOrthantFaceRayEquiv k r ρ))) : K) •
              charMonomial K (stdDualRayA k r ρ) := by
          simp only [L_G, ΔS, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
            semidirectComulAlgHom_section, map_add, Algebra.TensorProduct.map_tmul,
            AlgHom.id_apply, hf₁_ray, Algebra.TensorProduct.lid_tmul, zero_smul, zero_add]
          rw [hf₁_perp χρ, stdDualRay_diff_perpEquiv]
        have hR : R_G (charMonomial K (stdDualRayA k r ρ)) =
            charMonomial K (stdDualRayA k r ρ) := by
          simp [R_G, ΔS, semidirectComulAlgHom_section, hf₂_ray]
        rw [hL, map_smul, hR, torusActAlgHom_charMonomial]
        congr 1
        rw [stdThetaHom_apply, toAdd_ofAdd, stdWtL_ray, stdWtR_ray, ofAdd_zero, map_one, inv_one,
          mul_one]
    have hRL_perp : ∀ m : conePerpLattice hi hτ,
        R_G (L_G (charMonomial K ⟨m.1, conePerpLattice_mem_dualSemigroup m⟩)) =
          torusActAlgHom (stdThetaHom eT χ (t₁, t₂))
            (charMonomial K ⟨m.1, conePerpLattice_mem_dualSemigroup m⟩) := fun m => by
      simp only [L_G, R_G, ΔS, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
        semidirectComulAlgHom_mem_perp, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        hf₁_perp, hf₂_perp, Algebra.TensorProduct.lid_tmul, Algebra.TensorProduct.rid_tmul,
        map_smul, smul_smul, torusActAlgHom_charMonomial]
      congr 1
      rw [stdThetaHom_apply, toAdd_ofAdd, stdWtL_perp, stdWtR_perp, Units.val_mul]
    have hRL_eq : R_G.comp L_G = torusActAlgHom (stdThetaHom eT χ (t₁, t₂)) :=
      toricRing_algHom_ext fun u => by
        conv_lhs => rw [dualSemigroup_decompose (stdDualRayA_isDual k r) u]
        conv_rhs => rw [dualSemigroup_decompose (stdDualRayA_isDual k r) u]
        have hsum : ∀ s : Finset (ToricRay τ),
            charMonomial K (∑ ρ ∈ s, (u.1 (primitiveGenerator hi hτ ρ)).toNat •
              stdDualRayA k r ρ) =
              ∏ ρ ∈ s, charMonomial K (stdDualRayA k r ρ) ^
                (u.1 (primitiveGenerator hi hτ ρ)).toNat := fun s => by
          induction s using Finset.induction_on with
          | empty => simp [charMonomial_zero]
          | @insert ρ s hρ ih =>
            rw [Finset.sum_insert hρ, Finset.prod_insert hρ, charMonomial_add, charMonomial_nsmul,
              ih]
        rw [charMonomial_add, hsum, map_mul, map_mul, map_prod, map_prod, AlgHom.comp_apply,
          hRL_perp]
        congr 1; exact Finset.prod_congr rfl fun ρ _ => by
          rw [map_pow, map_pow, AlgHom.comp_apply]; exact congrArg (· ^ _) (hRL_ray ρ)
    rw [← AlgHom.comp_assoc, hR_comm, AlgHom.comp_assoc, hL_comm, ← AlgHom.comp_assoc, hRL_eq]
  have hgrad : ∀ f ∈ A', ∀ u, AddMonoidAlgebra.single u (f.coeff u) ∈ A' :=
    graded_of_torusAct_invariant A' fun τ₀ f hf => by
      rcases hf with ⟨a, rfl⟩
      obtain ⟨⟨t₁, t₂⟩, rfl⟩ := stdThetaHom_surjective eT hχ τ₀
      exact ⟨R_A t₂ (L_A t₁ a), AlgHom.congr_fun (hLR_j t₁ t₂) a⟩
  have hopen_loc := exists_isLocalization_away_of_isOpenImmersion_toricRing hi hτ A' hgrad
    (isOpenImmersion_range_of_equiv φ.toAlgHom eG hφ_inj hopen)
  obtain ⟨σ, hσ, hτ_face, _, hA'_eq⟩ := toric_cone_of_graded_loc_subalgebra hτ A' hft' hnorm'
    hgrad hopen_loc
  let incl : ToricRing K hi σ →ₐ[K] ToricRing K hi τ :=
    AddMonoidAlgebra.mapDomainAlgHom K K (AddSubmonoid.inclusion (dualSemigroup_anti hi hτ_face.le))
  have hincl_inj := AddMonoidAlgebra.mapDomain_injective (R := K)
    (AddSubmonoid.inclusion_injective (dualSemigroup_anti hi hτ_face.le))
  let eA := eA'.trans ((Subalgebra.equivOfEq incl.range A' hA'_eq.symm).symm.trans
    (AlgEquiv.ofInjective incl hincl_inj).symm)
  have hcomm : j = incl.comp eA.toAlgHom := AlgHom.ext fun a => by
    change j a = incl ((AlgEquiv.ofInjective incl hincl_inj).symm ⟨j a, hA'_eq ▸ ⟨a, rfl⟩⟩)
    exact (congrArg Subtype.val
      ((AlgEquiv.ofInjective incl hincl_inj).apply_symm_apply ⟨j a, hA'_eq ▸ ⟨a, rfl⟩⟩)).symm
  refine ⟨σ, hσ, hτ_face, eA, eG, hcomm, hcomul_j, fun t₁ t₂ x => toricRing_algHom_ext fun u => ?_⟩
  let a : A := eA.symm (charMonomial K u); let xA := WithConv.toConv (x.comp eA.toAlgHom)
  have hmulL : ∀ (y : WithConv (A →ₐ[K] K)) (b : A), (ιT t₁ * y).ofConv b = y.ofConv (L_A t₁ b) :=
    fun y b => by
      rw [AlgHom.convMul_apply]
      change _ = y.ofConv ((Algebra.TensorProduct.lid K A)
        ((Algebra.TensorProduct.map (ιT t₁).ofConv (.id K A)) (Coalgebra.comul (R := K) b)))
      generalize Coalgebra.comul (R := K) b = z
      induction z using TensorProduct.inductionOn with
      | tmul c₁ c₂ => simp [Algebra.smul_def]
      | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  have hmulR : ∀ (y : WithConv (A →ₐ[K] K)) (b : A), (y * ιT t₂⁻¹).ofConv b = y.ofConv (R_A t₂ b) :=
    fun y b => by
      rw [AlgHom.convMul_apply]
      change _ = y.ofConv ((Algebra.TensorProduct.rid K K A)
        ((Algebra.TensorProduct.map (.id K A) (ιT t₂⁻¹).ofConv) (Coalgebra.comul (R := K) b)))
      generalize Coalgebra.comul (R := K) b = z
      induction z using TensorProduct.inductionOn with
      | tmul c₁ c₂ => simp [Algebra.smul_def, mul_comm]
      | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  have heA_LR : eA (R_A t₂ (L_A t₁ a)) =
      (stdThetaHom eT χ (t₁, t₂) (Multiplicative.ofAdd u.1) : K) • charMonomial K u :=
        hincl_inj <| by
    have h1 := AlgHom.congr_fun (hLR_j t₁ t₂) a
    have hja : j a = charMonomial K ⟨u.1, dualSemigroup_anti hi hτ_face.le u.2⟩ := by
      rw [AlgHom.congr_fun hcomm a]; change incl (eA (eA.symm (charMonomial K u))) = _
      rw [eA.apply_symm_apply]; simp [incl, charMonomial_def]; rfl
    have hjb : incl (eA (R_A t₂ (L_A t₁ a))) = j (R_A t₂ (L_A t₁ a)) :=
      (AlgHom.congr_fun hcomm (R_A t₂ (L_A t₁ a))).symm
    change incl (eA (R_A t₂ (L_A t₁ a))) = _
    rw [hjb]; change (j.comp ((R_A t₂).comp (L_A t₁))) a = _
    rw [h1, AlgHom.comp_apply, hja, torusActAlgHom_charMonomial]
    simp [charMonomial_def, AddMonoidAlgebra.smul_single]; rfl
  change ((ιT t₁ * xA * ιT t₂⁻¹).ofConv) a =
    torusActPoint (stdThetaHom eT χ (t₁, t₂)) x (charMonomial K u)
  rw [mul_assoc, hmulL, hmulR, torusActPoint_charMonomial]
  change x (eA (R_A t₂ (L_A t₁ a))) = _; rw [heA_LR, map_smul, smul_eq_mul]

private theorem active_monoid_toric_pipeline {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    (T U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K T] [Algebra.FiniteType K U]
    (hT : TauCeti.torusCommHopfAlgProperty K (TauCeti.FiniteTypeCommHopfAlgCat.of K T))
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U)
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) (hact : IsActiveSemidirect act)
    (A : Type u) [CommRing A] [Bialgebra K A] [Algebra.FiniteType K A]
    [IsDomain A] [IsIntegrallyClosed A] (φ : A →ₐc[K] act.coordinateHopfAlgebra)
    (hopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.toAlgHom.toRingHom))) :
    let k := Module.finrank K (TauCeti.Bialgebra.CotangentSpace K U)
    let ιT := (act.coordinateInr.hom.comp φ).mapDomain
    ∃ (r : ℕ) (χ : Fin k → (Fin r → ℤ)) (σ : PointedCone ℝ (Fin (k + r) → ℝ))
      (_ : IsToricCone (stdLatticeMap (k + r)) σ) (hτ_face : (stdOrthantFaceCone k r).IsFaceOf σ)
      (eA : A ≃ₐ[K] ToricRing K (stdIntegralLattice (k + r)) σ)
      (eG : act.coordinateHopfAlgebra ≃ₐ[K]
        ToricRing K (stdIntegralLattice (k + r)) (stdOrthantFaceCone k r))
      (θHom : WithConv (T →ₐ[K] K) × WithConv (T →ₐ[K] K) →* LatticeTorus K (Fin (k + r) → ℤ)),
      LinearIndependent ℤ χ ∧ Function.Surjective θHom ∧
      eG.toAlgHom.comp φ.toAlgHom = (AddMonoidAlgebra.mapDomainAlgHom K K
        (AddSubmonoid.inclusion (dualSemigroup_anti (stdIntegralLattice (k + r)) hτ_face.le))).comp
          eA.toAlgHom ∧
      (semidirectComulAlgHom K (stdOrthantFaceCone_isRegularCone k r).toIsToricCone
        (stdDualRayA_isDual k r) (stdDualRayB_isDual k r χ)).comp (eG.toAlgHom.comp φ.toAlgHom) =
        (Algebra.TensorProduct.map (eG.toAlgHom.comp φ.toAlgHom) (eG.toAlgHom.comp φ.toAlgHom)).comp
          (Bialgebra.comulAlgHom K A) ∧
      (∀ (t₁ t₂ : WithConv (T →ₐ[K] K)) (x : ToricPoint K (stdIntegralLattice (k + r)) σ),
        ((ιT t₁ * WithConv.toConv (x.comp eA.toAlgHom) * ιT t₂⁻¹).ofConv).comp eA.symm.toAlgHom =
          torusActPoint (θHom (t₁, t₂)) x) := by
  intro k ιT
  obtain ⟨r, eT₀, eU, χ₀, hχ₀, hact₀⟩ := active_semidirect_ulift_diagonalization T U hT hU act hact
  let eM := uliftFinsuppEquivFinFun.{u} r
  let eT := eT₀.trans (monoidAlgebraBialgEquivOfAddEquiv K eM)
  let χ : Fin k → (Fin r → ℤ) := fun j => eM (χ₀ j)
  have hχ := (LinearMap.linearIndependent_iff eM.toAddMonoidHom.toIntLinearMap
    (LinearMap.ker_eq_bot.mpr eM.injective)).mpr hχ₀
  have hwt : ∀ j : Fin k,
      act.hom.unop.hom (eU.symm (SymmetricAlgebra.ι K (Fin k → K) (Pi.single j (1 : K)))) =
        eT.symm (MonoidAlgebra.single (Multiplicative.ofAdd (χ j)) (1 : K)) ⊗ₜ[K]
          eU.symm (SymmetricAlgebra.ι K (Fin k → K) (Pi.single j (1 : K))) := fun j => by
    rw [hact₀ j]; congr 1; apply EquivLike.injective eT; rw [BialgEquiv.apply_symm_apply]
    change monoidAlgebraBialgEquivOfAddEquiv K eM (eT₀ (eT₀.symm _)) = _
    rw [BialgEquiv.apply_symm_apply]; exact monoidAlgebraBialgEquivOfAddEquiv_single K eM (χ₀ j)
  obtain ⟨σ, hσ, hτ_face, eA, eG, hcomm, hcomul_j, hequiv⟩ :=
    active_monoid_toric_pipeline_aux φ hopen eU eT hχ hwt
  exact ⟨r, χ, σ, hσ, hτ_face, eA, eG, stdThetaHom eT χ, hχ, stdThetaHom_surjective eT hχ,
    hcomm, hcomul_j, hequiv⟩

/-- **Proposition 5.3**: Let $X = \mathrm{Spec}\,A$ be a normal irreducible
finite-type affine algebraic monoid over an algebraically closed field $K$ of characteristic zero
whose open unit group $G$ is an active semidirect product $U \leftthreetimes T$. Then $X$ is an
affine toric variety $X_\sigma$ with respect to the acting torus $\mathbb{T} = \mathrm{Im}\,\theta$
generated by the left-right $(T \times T)$-multiplication action $(t_1, t_2) \cdot x =
t_1 x t_2^{-1}$, and $G \cong X_\tau$ is a $\mathbb{T}$-invariant open subvariety. -/
theorem prop_5_3_active_monoid_is_toric {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    (T U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K T] [Algebra.FiniteType K U]
    (hT : TauCeti.torusCommHopfAlgProperty K (TauCeti.FiniteTypeCommHopfAlgCat.of K T))
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U)
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) (hact : IsActiveSemidirect act)
    (A : Type u) [CommRing A] [Bialgebra K A] [Algebra.FiniteType K A]
    [IsDomain A] [IsIntegrallyClosed A] (φ : A →ₐc[K] act.coordinateHopfAlgebra)
    (hopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.toAlgHom.toRingHom))) :
    let k := Module.finrank K (TauCeti.Bialgebra.CotangentSpace K U)
    let ιT : WithConv (T →ₐ[K] K) →* WithConv (A →ₐ[K] K) :=
      (act.coordinateInr.hom.comp φ).mapDomain
    ∃ (r : ℕ) (σ : PointedCone ℝ (Fin (k + r) → ℝ))
      (_ : IsToricCone (stdLatticeMap (k + r)) σ)
      (hτ_face : (stdOrthantFaceCone k r).IsFaceOf σ)
      (eA : A ≃ₐ[K] ToricRing K (stdIntegralLattice (k + r)) σ)
      (eG : act.coordinateHopfAlgebra ≃ₐ[K]
        ToricRing K (stdIntegralLattice (k + r)) (stdOrthantFaceCone k r))
      (θHom : WithConv (T →ₐ[K] K) × WithConv (T →ₐ[K] K) →*
        LatticeTorus K (Fin (k + r) → ℤ)),
      Function.Surjective θHom ∧
      (∀ (t₁ t₂ : WithConv (T →ₐ[K] K))
          (x : ToricPoint K (stdIntegralLattice (k + r)) σ),
        ((ιT t₁ * WithConv.toConv (x.comp eA.toAlgHom) * ιT t₂⁻¹).ofConv).comp eA.symm.toAlgHom =
          torusActPoint (θHom (t₁, t₂)) x) ∧
      eG.toAlgHom.comp φ.toAlgHom =
        (AddMonoidAlgebra.mapDomainAlgHom K K
          (AddSubmonoid.inclusion
            (dualSemigroup_anti (stdIntegralLattice (k + r)) hτ_face.le))).comp eA.toAlgHom ∧
      (∀ (t₁ t₂ : WithConv (T →ₐ[K] K))
          (g : WithConv (act.coordinateHopfAlgebra →ₐ[K] K)),
        ιT t₁ * φ.mapDomain g * ιT t₂⁻¹ =
          φ.mapDomain
            (act.coordinateInr.hom.mapDomain t₁ * g * act.coordinateInr.hom.mapDomain t₂⁻¹)) ∧
      (∀ (t : LatticeTorus K (Fin (k + r) → ℤ))
          (x : ToricPoint K (stdIntegralLattice (k + r)) σ),
        x ∈ faceOpenSubset K (stdIntegralLattice (k + r)) σ (stdOrthantFaceCone k r) →
        torusActPoint t x ∈
          faceOpenSubset K (stdIntegralLattice (k + r)) σ (stdOrthantFaceCone k r)) := by
  intro k ιT
  obtain ⟨r, _, σ, hσ, hτ_face, eA, eG, θHom, _, hsurj, hcomm, _, hequiv⟩ :=
    active_monoid_toric_pipeline T U hT hU act hact A φ hopen
  refine ⟨r, σ, hσ, hτ_face, eA, eG, θHom, hsurj, hequiv, hcomm, fun t₁ t₂ g => ?_,
    fun t x hx => ?_⟩
  · rw [map_mul, map_mul]
    have hcomp : ∀ t : WithConv (T →ₐ[K] K),
        φ.mapDomain (act.coordinateInr.hom.mapDomain t) = ιT t :=
      fun t => WithConv.ofConv_injective <| AlgHom.ext fun a => by
        simp [ιT, BialgHom.mapDomain_apply]
    rw [hcomp, hcomp]
  · rw [mem_faceOpenSubset_iff] at hx ⊢
    intro u hu; rw [torusActPoint_charMonomial]; exact mul_ne_zero (Units.ne_zero _) (hx u hu)

private theorem stdDualRay_diff_linearIndependent {k r : ℕ} {χ : Fin k → (Fin r → ℤ)}
    (hχ : LinearIndependent ℤ χ) :
    LinearIndependent ℤ (fun ρ : ToricRay (stdOrthantFaceCone k r) =>
      -(stdDualRayB k r χ ρ).1 - -(stdDualRayA k r ρ).1) := by
  let hi := stdIntegralLattice (k + r); let τ := stdOrthantFaceCone k r
  let hτ := (stdOrthantFaceCone_isRegularCone k r).toIsToricCone
  let χ₂ : ToricRay τ → conePerpLattice hi hτ := fun ρ =>
    ⟨(stdDualRayA k r ρ).1 - (stdDualRayB k r χ ρ).1,
     alpha_sub_beta_mem_perp hτ (stdDualRayA_isDual k r) (stdDualRayB_isDual k r χ) ρ⟩
  have hli₂ : LinearIndependent ℤ χ₂ := by
    let eP := (stdOrthantFacePerpEquiv k r).toAddMonoidHom.toIntLinearMap
    rw [← LinearMap.linearIndependent_iff eP
      (LinearMap.ker_eq_bot.mpr (stdOrthantFacePerpEquiv k r).injective)]
    simpa [Function.comp_def, eP, χ₂, stdDualRay_diff_perpEquiv] using
      hχ.comp (stdOrthantFaceRayEquiv k r) (stdOrthantFaceRayEquiv k r).injective
  let incl := (conePerpLattice hi hτ).subtype.toIntLinearMap
  rw [show (fun ρ : ToricRay τ => -(stdDualRayB k r χ ρ).1 - -(stdDualRayA k r ρ).1) = incl ∘ χ₂
      from funext fun ρ => AddMonoidHom.ext fun n => by
        change -(stdDualRayB k r χ ρ).1 n - -(stdDualRayA k r ρ).1 n =
          (stdDualRayA k r ρ).1 n - (stdDualRayB k r χ ρ).1 n; ring,
    LinearMap.linearIndependent_iff incl (LinearMap.ker_eq_bot.mpr Subtype.val_injective)]
  exact hli₂

/-- **Theorem 5.5 & Theorem 1.2**: Every normal irreducible finite-type affine
algebraic monoid $X = \mathrm{Spec}\,A$ over an algebraically closed field $K$ of characteristic
zero whose open unit group is an active semidirect product $G = U \leftthreetimes T$ is isomorphic
as an affine algebraic monoid (intertwining both comultiplication and counit) to a root monoid
on an affine toric variety $X_\sigma$ with regular face $\tau \preceq \sigma$ and compatible
Demazure roots $\{e_1^{(\rho)}, e_2^{(\rho)}\}$ whose differences $e_2^{(\rho)} - e_1^{(\rho)}$ are
$\mathbb{Z}$-linearly independent. -/
theorem theorem_5_5_active_monoid_classification {K : Type u} [Field K] [IsAlgClosed K]
    [CharZero K]
    (T U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K T] [Algebra.FiniteType K U]
    (hT : TauCeti.torusCommHopfAlgProperty K (TauCeti.FiniteTypeCommHopfAlgCat.of K T))
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U)
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) (hact : IsActiveSemidirect act)
    (A : Type u) [CommRing A] [Bialgebra K A] [Algebra.FiniteType K A]
    [IsDomain A] [IsIntegrallyClosed A] (φ : A →ₐc[K] act.coordinateHopfAlgebra)
    (hopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.toAlgHom.toRingHom))) :
    let k := Module.finrank K (TauCeti.Bialgebra.CotangentSpace K U)
    ∃ (r : ℕ) (σ : PointedCone ℝ (Fin (k + r) → ℝ))
      (hσ : IsToricCone (stdLatticeMap (k + r)) σ)
      (hτ_face : (stdOrthantFaceCone k r).IsFaceOf σ)
      (e₁ e₂ : ToricRay (stdOrthantFaceCone k r) → ((Fin (k + r) → ℤ) →+ ℤ))
      (hcomp : IsCompatibleRootFamily (stdIntegralLattice (k + r)) hσ hτ_face e₁ e₂)
      (eA : A ≃ₐ[K] ToricRing K (stdIntegralLattice (k + r)) σ),
      (rootComulAlgHom K hcomp).comp eA.toAlgHom =
        (Algebra.TensorProduct.map eA.toAlgHom eA.toAlgHom).comp
          (Bialgebra.comulAlgHom K A) ∧
      (distinguishedPoint K (stdIntegralLattice (k + r)) σ
          (stdOrthantFaceCone k r) hτ_face.le).comp eA.toAlgHom =
        Bialgebra.counitAlgHom K A ∧
      LinearIndependent ℤ (fun ρ : ToricRay (stdOrthantFaceCone k r) => e₂ ρ - e₁ ρ) := by
  intro k
  obtain ⟨r, χ, σ, hσ, hτ_face, eA, _, _, hχ, _, hcomm, hcomul_j, _⟩ :=
    active_monoid_toric_pipeline T U hT hU act hact A φ hopen
  rw [hcomm] at hcomul_j
  let hi := stdIntegralLattice (k + r); let τ := stdOrthantFaceCone k r
  let incl : ToricRing K hi σ →ₐ[K] ToricRing K hi τ :=
    AddMonoidAlgebra.mapDomainAlgHom K K (AddSubmonoid.inclusion (dualSemigroup_anti hi hτ_face.le))
  have hincl_inj := AddMonoidAlgebra.mapDomain_injective (R := K)
    (AddSubmonoid.inclusion_injective (dualSemigroup_anti hi hτ_face.le))
  have hcomp := isCompatibleRootFamily_of_comul_closed hσ hτ_face (stdDualRayA_isDual k r)
    (stdDualRayB_isDual k r χ) fun u => by
      let a := eA.symm (charMonomial K u); have h1 := AlgHom.congr_fun hcomul_j a
      simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, Bialgebra.comulAlgHom_apply] at h1
      rw [eA.apply_symm_apply] at h1
      exact ⟨Algebra.TensorProduct.map eA.toAlgHom eA.toAlgHom (Coalgebra.comul (R := K) a),
        (AlgHom.congr_fun (Algebra.TensorProduct.map_comp incl eA.toAlgHom incl eA.toAlgHom)
          (Coalgebra.comul (R := K) a)).symm.trans h1.symm⟩
  have hroot_eq := rootComulAlgHom_eq_semidirectComulAlgHom (K := K) hσ hτ_face
    (stdDualRayA_isDual k r) (stdDualRayB_isDual k r χ) hcomp
  have hcomul : (rootComulAlgHom K hcomp).comp eA.toAlgHom =
      (Algebra.TensorProduct.map eA.toAlgHom eA.toAlgHom).comp (Bialgebra.comulAlgHom K A) :=
    AlgHom.ext fun a => tensorProduct_map_injective_of_field incl hincl_inj <| by
      have hL := AlgHom.congr_fun hroot_eq (eA a); have hR := AlgHom.congr_fun hcomul_j a
      have hM := AlgHom.congr_fun (Algebra.TensorProduct.map_comp incl eA.toAlgHom incl eA.toAlgHom)
        (Coalgebra.comul (R := K) a)
      simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, Bialgebra.comulAlgHom_apply]
        at hL hR hM ⊢; exact hL.trans (hR.trans hM)
  have hr := rootComul_counit_right K hcomp
  rw [show rootCounit K hτ_face = distinguishedPoint K hi σ τ hτ_face.le from
    AlgHom.ext fun _ => by rw [rootCounit_def]] at hr
  exact ⟨r, σ, hσ, hτ_face, fun ρ => -(stdDualRayA k r ρ).1, fun ρ => -(stdDualRayB k r χ ρ).1,
    hcomp, eA, hcomul, counit_eq_of_comul_counit_right eA (rootComulAlgHom K hcomp)
      (distinguishedPoint K hi σ τ hτ_face.le) hcomul hr,
    stdDualRay_diff_linearIndependent hχ⟩

end ActiveMonoidClassification

/-! ### Part 5: Remark 5.6 (Existence of Active Root Monoids) -/

section Remark56

private noncomputable def symBialgEquivOfLinearEquiv {K : Type*} [CommRing K]
    {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V ≃ₗ[K] W) : SymmetricAlgebra K V ≃ₐc[K] SymmetricAlgebra K W :=
  let eAlg : SymmetricAlgebra K V ≃ₐ[K] SymmetricAlgebra K W := AlgEquiv.ofAlgHom
    (SymmetricAlgebra.lift ((SymmetricAlgebra.ι K W).comp f.toLinearMap))
    (SymmetricAlgebra.lift ((SymmetricAlgebra.ι K V).comp f.symm.toLinearMap))
    (by apply SymmetricAlgebra.algHom_ext; ext x; simp)
    (by apply SymmetricAlgebra.algHom_ext; ext x; simp)
  BialgEquiv.ofAlgEquiv eAlg
    (by apply SymmetricAlgebra.algHom_ext; ext x; simp [eAlg, SymmetricAlgebra.algebraMapInv_ι])
    (by apply SymmetricAlgebra.algHom_ext; ext x
        simp [eAlg, Bialgebra.comulAlgHom_apply, SymmetricAlgebra.comul_ι])

/-- **Remark 5.6**: For any active semidirect product $G = U \leftthreetimes T$ over an
algebraically closed field $K$ of characteristic zero and any toric cone $\sigma$ with a regular
face $\tau \preceq \sigma$ matching the dimensions $\dim U = |\mathrm{Ray}(\tau)|$ and
$\dim T = \mathrm{rank}\,M(\tau)$, there exists a compatible root family on $(\sigma, \tau)$
defining an active root monoid whose algebraic unit group is isomorphic to $G$ as a Hopf algebra
and whose comultiplication and counit on $X_\tau$ intertwine those of $G$. -/
theorem remark_5_6_exists_active_monoid {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    (T U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K T] [Algebra.FiniteType K U]
    (hT : TauCeti.torusCommHopfAlgProperty K (TauCeti.FiniteTypeCommHopfAlgCat.of K T))
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U)
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj) (hact : IsActiveSemidirect act)
    {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    {hi : IsIntegralLattice i} {σ τ : PointedCone ℝ V} (hσ : IsToricCone i σ)
    (hτ : τ.IsFaceOf σ) (hτreg : IsRegularCone i τ) [Fintype (ToricRay τ)]
    (hk : Fintype.card (ToricRay τ) = Module.finrank K (TauCeti.Bialgebra.CotangentSpace K U))
    (hr : ringKrullDim T =
      (Module.finrank ℤ (conePerpLattice hi (hσ.of_isFaceOf hτ)) : WithBot ℕ∞)) :
    ∃ (e₁ e₂ : ToricRay τ → (N →+ ℤ)) (hcomp : IsCompatibleRootFamily hi hσ hτ e₁ e₂),
      LinearIndependent ℤ (fun ρ : ToricRay τ => e₂ ρ - e₁ ρ) ∧
      IsActiveSemidirect (rootMonoidUnitAction K hcomp) ∧
      Nonempty (act.coordinateHopfAlgebra ≃ₐc[K]
        (rootMonoidUnitAction K hcomp).coordinateHopfAlgebra) ∧
      ∃ eU : act.coordinateHopfAlgebra ≃ₐ[K] ToricRing K hi τ,
        (rootComulAlgHom K (compatibleRootFamily_of_face hcomp)).comp eU.toAlgHom =
          (Algebra.TensorProduct.map eU.toAlgHom eU.toAlgHom).comp
            (Bialgebra.comulAlgHom K act.coordinateHopfAlgebra) ∧
        (distinguishedPoint K hi τ τ le_rfl).comp eU.toAlgHom =
          Bialgebra.counitAlgHom K act.coordinateHopfAlgebra := by
  classical
  let k := Module.finrank K (TauCeti.Bialgebra.CotangentSpace K U)
  obtain ⟨r, eT₀, eU₀, χ₀, hχ₀, hact₀⟩ := active_semidirect_ulift_diagonalization T U hT hU act hact
  have : Module.Free ℤ (ULift.{u, 0} (Fin r) →₀ ℤ) :=
    Module.Free.finsupp ℤ ℤ (ULift.{u, 0} (Fin r))
  have : Module.Finite ℤ (ULift.{u, 0} (Fin r) →₀ ℤ) := Module.Finite.finsupp
  have ⟨_, _⟩ := free_finite_conePerpLattice hi (hσ.of_isFaceOf hτ)
  have hr_eq : r = Module.finrank ℤ (conePerpLattice hi (hσ.of_isFaceOf hτ)) := by
    have hdimT : ringKrullDim T = (r : WithBot ℕ∞) := by
      rw [ringKrullDim_eq_of_ringEquiv eT₀.toAlgEquiv.toRingEquiv, ringKrullDim_monoidAlgebra_free,
        Module.finrank_finsupp_self, Fintype.card_ulift, Fintype.card_fin]
    exact_mod_cast hdimT.symm.trans hr
  let bPerp := Module.Free.chooseBasis ℤ (conePerpLattice hi (hσ.of_isFaceOf hτ))
  let _ := Fintype.ofFinite
    (Module.Free.ChooseBasisIndex ℤ (conePerpLattice hi (hσ.of_isFaceOf hτ)))
  let eM := (Finsupp.domCongr (Equiv.ulift.trans ((finCongr (hr_eq.trans
    (Module.finrank_eq_card_basis bPerp))).trans (Fintype.equivFin _).symm))).trans
    bPerp.repr.symm.toAddEquiv
  let eI : ToricRay τ ≃ Fin k := (Fintype.equivFin (ToricRay τ)).trans (finCongr hk)
  let χ : ToricRay τ → conePerpLattice hi (hσ.of_isFaceOf hτ) := fun ρ => eM (χ₀ (eI ρ))
  have hχ : LinearIndependent ℤ χ :=
    ((LinearMap.linearIndependent_iff eM.toAddMonoidHom.toIntLinearMap
      (LinearMap.ker_eq_bot.mpr eM.injective)).mpr hχ₀).comp eI eI.injective
  let eL := dualSemigroupPerpEquivConePerpLattice hi (hσ.of_isFaceOf hτ)
  obtain ⟨e₁, e₂, hcomp, hchar, _⟩ :=
    prop_4_5_exists_root_monoid K hσ hτ hτreg (fun ρ => eL.symm (χ ρ))
  have hperp : rootCharDiffPerp hcomp = χ := by
    ext ρ n; simpa [rootCharDiffPerp, eL] using
      congrArg (fun f : ToricRay τ → dualSemigroupPerp hi τ τ => (f ρ).1.1 n) hchar
  have hli : LinearIndependent ℤ (fun ρ : ToricRay τ => e₂ ρ - e₁ ρ) := by
    let incl := (conePerpLattice hi (hσ.of_isFaceOf hτ)).subtype.toIntLinearMap
    rw [show (fun ρ : ToricRay τ => e₂ ρ - e₁ ρ) = incl ∘ rootCharDiffPerp hcomp from
        funext fun ρ => (rootCharDiffPerp_coe hcomp ρ).symm,
      LinearMap.linearIndependent_iff incl (LinearMap.ker_eq_bot.mpr Subtype.val_injective), hperp]
    exact hχ
  let eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative (conePerpLattice hi (hσ.of_isFaceOf hτ))) :=
    eT₀.trans (monoidAlgebraBialgEquivOfAddEquiv K eM)
  let eU' : U ≃ₐc[K] SymmetricAlgebra K (ToricRay τ → K) :=
    eU₀.trans (symBialgEquivOfLinearEquiv (LinearEquiv.funCongrLeft K K eI))
  have hbasis : ∀ ρ : ToricRay τ,
      Algebra.TensorProduct.map eT.toAlgEquiv.toAlgHom eU'.toAlgEquiv.toAlgHom
          (act.hom.unop.hom (eU'.symm (SymmetricAlgebra.ι K (ToricRay τ → K) (Pi.single ρ 1)))) =
        (rootMonoidUnitAction K hcomp).hom.unop.hom
          (SymmetricAlgebra.ι K (ToricRay τ → K) (Pi.single ρ 1)) := fun ρ => by
    have hsingle : (LinearEquiv.funCongrLeft K K eI).symm (Pi.single ρ (1 : K)) =
        Pi.single (eI ρ) (1 : K) := funext fun j => by
      change (Pi.single ρ (1 : K) : ToricRay τ → K) (eI.symm j) = _
      by_cases hj : eI.symm j = ρ
      · subst hj; simp
      · have hj' : j ≠ eI ρ := fun h => hj (by rw [h, Equiv.symm_apply_apply]); simp [hj, hj']
    have heU'_symm : eU'.symm (SymmetricAlgebra.ι K (ToricRay τ → K) (Pi.single ρ (1 : K))) =
        eU₀.symm (SymmetricAlgebra.ι K (Fin k → K) (Pi.single (eI ρ) (1 : K))) := by
      apply EquivLike.injective eU'; rw [BialgEquiv.apply_symm_apply]
      change _ = symBialgEquivOfLinearEquiv (LinearEquiv.funCongrLeft K K eI) (eU₀ (eU₀.symm _))
      rw [BialgEquiv.apply_symm_apply]
      change _ = SymmetricAlgebra.lift
        ((SymmetricAlgebra.ι K (ToricRay τ → K)).comp (LinearEquiv.funCongrLeft K K eI).toLinearMap)
        (SymmetricAlgebra.ι K (Fin k → K) (Pi.single (eI ρ) 1))
      rw [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, ← hsingle]
      exact congrArg (SymmetricAlgebra.ι K (ToricRay τ → K))
        ((LinearEquiv.funCongrLeft K K eI).apply_symm_apply _).symm
    have heT_symm : eT (eT₀.symm (MonoidAlgebra.single (Multiplicative.ofAdd (χ₀ (eI ρ))) 1)) =
        MonoidAlgebra.single (Multiplicative.ofAdd (rootCharDiffPerp hcomp ρ)) (1 : K) := by
      change monoidAlgebraBialgEquivOfAddEquiv K eM (eT₀ (eT₀.symm _)) = _
      rw [BialgEquiv.apply_symm_apply, monoidAlgebraBialgEquivOfAddEquiv_single, hperp]
    rw [heU'_symm, hact₀ (eI ρ), Algebra.TensorProduct.map_tmul]
    change eT (eT₀.symm _) ⊗ₜ[K] eU' (eU₀.symm _) = _
    rw [heT_symm, ← heU'_symm, BialgEquiv.apply_symm_apply]
    exact (gaSemidirectAction_hom_ι.{u, u, u} K (ToricRay τ) _ (rootCharDiffPerp hcomp) ρ).symm
  let eCoord := coordHopf_bialgEquiv_of_equiv act (rootMonoidUnitAction K hcomp) eU' eT fun u => by
    obtain ⟨v, rfl⟩ := eU'.symm.surjective u
    have hv := DFunLike.congr_fun
      (show (Algebra.TensorProduct.map eT.toAlgEquiv.toAlgHom eU'.toAlgEquiv.toAlgHom).comp
            (act.hom.unop.hom.comp eU'.symm.toAlgEquiv.toAlgHom) =
          (rootMonoidUnitAction K hcomp).hom.unop.hom from
        SymmetricAlgebra.algHom_ext <| (Pi.basisFun K (ToricRay τ)).ext fun ρ => by
          rw [Pi.basisFun_apply]; exact hbasis ρ) v
    change Algebra.TensorProduct.map eT.toAlgEquiv.toAlgHom eU'.toAlgEquiv.toAlgHom
        (act.hom.unop.hom (eU'.symm v)) =
      (rootMonoidUnitAction K hcomp).hom.unop.hom (eU' (eU'.symm v))
    rw [BialgEquiv.apply_symm_apply]; exact hv
  let eToric := eCoord.toAlgEquiv.trans (rootMonoidUnitAction_coordHopfEquiv K hcomp)
  refine ⟨e₁, e₂, hcomp, hli, (rootMonoid_unitGroup_active_iff hcomp).mpr hli, ⟨eCoord⟩, eToric,
    ?_, ?_⟩
  · change (rootComulAlgHom K _).comp
      ((rootMonoidUnitAction_coordHopfEquiv K hcomp).toAlgHom.comp eCoord.toAlgEquiv.toAlgHom) = _
    rw [← AlgHom.comp_assoc, rootMonoidUnitAction_coordHopfEquiv_comul K hcomp, AlgHom.comp_assoc,
      show (Bialgebra.comulAlgHom K _).comp eCoord.toAlgEquiv.toAlgHom =
        (Algebra.TensorProduct.map eCoord.toAlgEquiv.toAlgHom eCoord.toAlgEquiv.toAlgHom).comp
          (Bialgebra.comulAlgHom K act.coordinateHopfAlgebra) from
        AlgHom.ext fun x => (LinearMap.congr_fun eCoord.map_comp_comul x).symm,
      ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp]; rfl
  · change (distinguishedPoint K hi τ τ le_rfl).comp
      ((rootMonoidUnitAction_coordHopfEquiv K hcomp).toAlgHom.comp eCoord.toAlgEquiv.toAlgHom) = _
    rw [← AlgHom.comp_assoc, rootMonoidUnitAction_coordHopfEquiv_counit K hcomp,
      show (Bialgebra.counitAlgHom K _).comp eCoord.toAlgEquiv.toAlgHom =
        Bialgebra.counitAlgHom K act.coordinateHopfAlgebra from
        AlgHom.ext fun x => LinearMap.congr_fun eCoord.counit_comp x]

end Remark56

/-! ### Part 6: Non-Degenerate Joint-Hypothesis Witness -/

section NonVacuity

private noncomputable def ga2BialgHomFromTensor (K : Type u) [Field K] :
    (SymmetricAlgebra K K ⊗[K] SymmetricAlgebra K K) →ₐc[K] SymmetricAlgebra K (Fin 2 → K) := by
  let f₀ := SymmetricAlgebra.lift
    ((SymmetricAlgebra.ι K (Fin 2 → K)).comp (LinearMap.single K (fun _ : Fin 2 => K) 0))
  let f₁ := SymmetricAlgebra.lift
    ((SymmetricAlgebra.ι K (Fin 2 → K)).comp (LinearMap.single K (fun _ : Fin 2 => K) 1))
  let f := Algebra.TensorProduct.lift f₀ f₁ (fun _ _ => Commute.all _ _)
  refine BialgHom.ofAlgHom f (Algebra.TensorProduct.ext ?_ ?_) (Algebra.TensorProduct.ext ?_ ?_)
  · apply SymmetricAlgebra.algHom_ext; ext; simp [f, f₀, SymmetricAlgebra.algebraMapInv_ι]
  · apply SymmetricAlgebra.algHom_ext; ext; simp [f, f₁, SymmetricAlgebra.algebraMapInv_ι]
  · apply SymmetricAlgebra.algHom_ext; ext
    simp [f, f₀, SymmetricAlgebra.comul_ι, TensorProduct.add_tmul, Algebra.TensorProduct.one_def]
  · apply SymmetricAlgebra.algHom_ext; ext
    simp [f, f₁, SymmetricAlgebra.comul_ι, TensorProduct.tmul_add, Algebra.TensorProduct.one_def]

/-- Unconditional non-degenerate 4-dimensional witness over $\overline{\mathbb{Q}}$
($U = \mathbb{G}_a^2$, $T = \mathbb{G}_m^2$, $G = U \leftthreetimes_{\chi} T$ with
$\chi_i = e_i$, $X = G$), jointly satisfying all hypotheses of `IsActiveSemidirect`,
`remark_5_2_dim_le`, `lemma_5_4_isLieAbelian`, `prop_5_3_active_monoid_is_toric`, and
`theorem_5_5_active_monoid_classification`. -/
theorem active_monoid_nonvacuous_witness :
    let K := AlgebraicClosure ℚ
    let χ : Fin 2 → (Fin 2 → ℤ) := fun i => Pi.single i (1 : ℤ)
    let T : CommHopfAlgCat.{0} K :=
      CommHopfAlgCat.of K (MonoidAlgebra K (Multiplicative (Fin 2 → ℤ)))
    let U : CommHopfAlgCat.{0} K := CommHopfAlgCat.of K (SymmetricAlgebra K (Fin 2 → K))
    let act := gaSemidirectAction.{0, 0, 0} K (Fin 2) (Fin 2 → ℤ) χ
    let A := act.coordinateHopfAlgebra
    ∃ (_ : Algebra.FiniteType K T) (_ : Algebra.FiniteType K U)
      (_ : Algebra.FiniteType K A) (_ : IsDomain A) (_ : IsIntegrallyClosed A),
      TauCeti.torusCommHopfAlgProperty K (TauCeti.FiniteTypeCommHopfAlgCat.of K T) ∧
      TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U ∧
      IsActiveSemidirect act ∧
      IsOpenImmersion (Spec.map (CommRingCat.ofHom (BialgHom.id K A).toAlgHom.toRingHom)) ∧
      ringKrullDim U = (2 : WithBot ℕ∞) ∧ ringKrullDim T = (2 : WithBot ℕ∞) ∧
      ringKrullDim A = (4 : WithBot ℕ∞) ∧ χ 0 ≠ 0 ∧ χ 1 ≠ 0 ∧ χ 0 ≠ χ 1 := by
  intro K χ T U act A
  let eU := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin 2))
  let eH := gaSemidirectCoordEquivStdToricRing K 2 2 χ
  let eT := monoidAlgebraBialgEquivOfAddEquiv K (uliftFinsuppEquivFinFun.{0} 2).symm
  have hftU : Algebra.FiniteType K U := Algebra.FiniteType.equiv inferInstance eU.symm
  have hftS : Algebra.FiniteType K (MonoidAlgebra K (Multiplicative (ULift.{0, 0} (Fin 2) →₀ ℤ))) :=
    (TauCeti.DiagonalizableGroup.coordinateRing K
      (TauCeti.SplitTorus.characterGroup (ULift.{0, 0} (Fin 2)))).finiteType
  have hftT : Algebra.FiniteType K T := Algebra.FiniteType.equiv hftS eT.toAlgEquiv.symm
  have hftA : Algebra.FiniteType K A := Algebra.FiniteType.equiv
    (IsLatticeRational.finiteType_addMonoidAlgebra_dualSemigroup K
      (stdOrthantFaceCone_isRegularCone 2 2).toIsToricCone.rational (stdIntegralLattice 4)) eH.symm
  have hdomA : IsDomain A := eH.toRingEquiv.toMulEquiv.isDomain_iff.mpr inferInstance
  have hnormA : IsIntegrallyClosed A := isIntegrallyClosed_of_ringEquiv eH.symm.toRingEquiv
  have hT := TauCeti.splitTorusCommHopfAlgProperty.torus K (TauCeti.FiniteTypeCommHopfAlgCat.of K T)
    ((TauCeti.splitTorusCommHopfAlgProperty_iff K _).mpr ⟨2, ⟨{
      hom := TauCeti.FiniteTypeCommHopfAlgCat.ofHom eT.symm.toBialgHom
      inv := TauCeti.FiniteTypeCommHopfAlgCat.ofHom eT.toBialgHom
      hom_inv_id := by
        ext g x; exact congrArg (fun p : MonoidAlgebra K _ => p.coeff x)
          (eT.apply_symm_apply (MonoidAlgebra.single g (1 : K)))
      inv_hom_id := by
        ext g x; exact congrArg (fun p : MonoidAlgebra K _ => p.coeff x)
          (eT.symm_apply_apply (MonoidAlgebra.single g (1 : K))) }⟩⟩)
  have hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U := by
    have h1 :=
      TauCeti.AdditiveGroup.geometricallyUnipotentPointsCommHopfAlgProperty_coordinateHopfAlgebra K
    let g : SymmetricAlgebra K (Fin 2 → K) →ₐ[K] (SymmetricAlgebra K K ⊗[K] SymmetricAlgebra K K) :=
      SymmetricAlgebra.lift
        { toFun := fun v => SymmetricAlgebra.ι K K (v 0) ⊗ₜ[K] 1 +
          1 ⊗ₜ[K] SymmetricAlgebra.ι K K (v 1)
          map_add' := fun _ _ => by simp only [Pi.add_apply, map_add, TensorProduct.add_tmul,
            TensorProduct.tmul_add]; abel
          map_smul' := fun _ _ => by simp only [Pi.smul_apply, map_smul, TensorProduct.smul_tmul',
            TensorProduct.tmul_smul, smul_add, RingHom.id_apply] }
    exact TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty_of_surjective K
      (CommHopfAlgCat.ofHom (ga2BialgHomFromTensor K))
      (fun y => ⟨g y, AlgHom.congr_fun
        (show (ga2BialgHomFromTensor K).toAlgHom.comp g = AlgHom.id K _ from
          SymmetricAlgebra.algHom_ext <| (Pi.basisFun K (Fin 2)).ext fun i => by
            fin_cases i <;> simp [g, ga2BialgHomFromTensor, Pi.basisFun_apply]) y⟩)
      (TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty.tensorProduct K _ _ h1 h1)
  have hact : IsActiveSemidirect act :=
    (isActiveSemidirect_iff_linearIndependent act eU (BialgEquiv.refl K _) χ
      (gaSemidirectAction_coact_weight χ)).mpr (by
        convert (Pi.basisFun ℤ (Fin 2)).linearIndependent; ext i j; simp [χ, Pi.basisFun_apply])
  have hopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom (BialgHom.id K A).toAlgHom.toRingHom))
    :=
    by rw [show CommRingCat.ofHom (BialgHom.id K A).toAlgHom.toRingHom = 𝟙 (CommRingCat.of A) from
      rfl, Spec.map_id]; infer_instance
  have hdimU : ringKrullDim U = (2 : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv eU.toRingEquiv, ringKrullDim_mvPolynomial_fin]; norm_cast
  have hdimT : ringKrullDim T = (2 : WithBot ℕ∞) := by
    rw [ringKrullDim_monoidAlgebra_free (K := K) (M :=
      Fin 2 → ℤ), Module.finrank_fin_fun]; norm_cast
  have hdimA : ringKrullDim A = (4 : WithBot ℕ∞) := by
    rw [ringKrullDim_coordinateHopfAlgebra act, hdimU, hdimT]; norm_cast
  refine ⟨hftT, hftU, hftA, hdomA, hnormA, hT, hU, hact, hopen, hdimU, hdimT, hdimA,
    fun h => by simpa [χ] using congrFun h 0, fun h => by simpa [χ] using congrFun h 1,
    fun h => by simpa [χ] using congrFun h 0⟩

end NonVacuity

end Papers.arxiv_2510_16638
