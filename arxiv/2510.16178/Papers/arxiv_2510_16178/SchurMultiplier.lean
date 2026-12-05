module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliana Silva Canella, Norai Romeu Rocco,
   "The Non-Abelian Tensor Square of Finite Metacyclic Groups", arXiv:2510.16178,
   https://arxiv.org/abs/2510.16178. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GroupAction.CrossedModule.Basic
public import PaperLib.GroupTheory.GroupExtension.GaneaSequence
public import Papers.arxiv_2510_16178.NuGroup
public import TauCeti.GroupTheory.GroupExtension.UniversalCentralExtension

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Group

/-!
# Exterior Squares, Miller's Central Cover Theorem, and Schur Multiplier Isomorphism

This module formalizes in Lean with standard axioms the isomorphism between the non-abelian
exterior square $G \wedge G$ and Miller's central cover $[F, F] / [F, R]$ of any free
presentation $1 \to R \to F \twoheadrightarrow G$, together with the identification
$\mu(G) / \Delta(G) \simeq_* M(G)$ (`Group.SchurMultiplier G` and `groupHomology.H2`) from
Section 1 and Equation `(eq:mu)` of Canella and Rocco (`arXiv:2510.16178`).

## Main declarations

- `Papers.arxiv_2510_16178.exteriorMulEquivCanonical`: canonical isomorphism between the paper's
  `NonabelianExteriorSquare G` and `PaperLib`'s `_root_.NonabelianExteriorSquare G`.
- `Papers.arxiv_2510_16178.freeGroup_commutatorHom_injective` and
  `Papers.arxiv_2510_16178.freeGroupExteriorMulEquivCommutator`: for any free group $F$,
  $F \wedge F \simeq_* [F, F]$.
- `Papers.arxiv_2510_16178.canonicalExteriorMulEquivCentralCover` and
  `Papers.arxiv_2510_16178.exteriorMulEquivCentralCover`: Miller's theorem
  $G \wedge G \simeq_* \pi.\mathrm{CentralCover}$ for any free presentation
  $\pi : F \twoheadrightarrow G$.
- `Papers.arxiv_2510_16178.muQuotDeltaMulEquivHopf`,
  `Papers.arxiv_2510_16178.muQuotDeltaMulEquivSchurMultiplier`, and
  `Papers.arxiv_2510_16178.muQuotDeltaMulEquivH2`: Rocco's homological isomorphism
  $\mu(G) / \Delta(G) \simeq_* M(G) \simeq H_2(G; \mathbb{Z})$.

## Source correspondence

- Section 1 (162–168) and Section 3 (, 263–273): `exteriorMulEquivCanonical`,
  `canonicalExteriorMulEquivCentralCover`, `exteriorMulEquivCentralCover`,
  `muQuotDeltaMulEquivHopf`, `muQuotDeltaMulEquivSchurMultiplier`, `muQuotDeltaMulEquivH2`.

## Formalization Notes

None.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2510_16178

/-! ### 1. Equivalence with Canonical Non-Abelian Exterior Square -/

section CanonicalBridge

variable {G : Type*} [Group G]

private lemma isCrossedAlternating_wmul_inv :
    _root_.IsCrossedAlternating (fun g h : G ↦ NonabelianExteriorSquare.wmul g⁻¹ h⁻¹) := by
  refine ⟨fun g₁ g₂ h ↦ ?_, fun g h₁ h₂ ↦ ?_, fun g ↦ NonabelianExteriorSquare.wmul_self g⁻¹⟩
  · dsimp only
    rw [mul_inv_rev, NonabelianExteriorSquare.wmul_mul_left]
    simp [rconj_def, mul_assoc]
  · dsimp only
    rw [mul_inv_rev, NonabelianExteriorSquare.wmul_mul_right]
    simp [rconj_def, mul_assoc]

private lemma isRightBiderivation_wedge_inv :
    IsRightBiderivation (fun g h : G ↦ _root_.NonabelianExteriorSquare.wedge g⁻¹ h⁻¹) := by
  refine ⟨fun a a₁ b ↦ ?_, fun a b b₁ ↦ ?_⟩
  · dsimp only
    rw [mul_inv_rev, _root_.NonabelianExteriorSquare.wedge_mul_left]
    simp [rconj_def, mul_assoc]
  · dsimp only
    rw [mul_inv_rev, _root_.NonabelianExteriorSquare.wedge_mul_right]
    simp [rconj_def, mul_assoc]

/-- Canonical isomorphism identifying `NonabelianExteriorSquare G` (with right-commutator
convention `wmul g h ↦ ⁅g⁻¹, h⁻¹⁆`) and `_root_.NonabelianExteriorSquare G`. -/
def exteriorMulEquivCanonical :
    NonabelianExteriorSquare G ≃* _root_.NonabelianExteriorSquare G where
  toFun := NonabelianExteriorSquare.lift
    (fun g h ↦ _root_.NonabelianExteriorSquare.wedge g⁻¹ h⁻¹)
    isRightBiderivation_wedge_inv (fun g ↦ _root_.NonabelianExteriorSquare.wedge_self g⁻¹)
  invFun := _root_.NonabelianExteriorSquare.lift
    (fun g h ↦ NonabelianExteriorSquare.wmul g⁻¹ h⁻¹) isCrossedAlternating_wmul_inv
  map_mul' := map_mul _
  left_inv x := DFunLike.congr_fun
    (by ext g h; simp : ((_root_.NonabelianExteriorSquare.lift
      (fun g h : G ↦ NonabelianExteriorSquare.wmul g⁻¹ h⁻¹) isCrossedAlternating_wmul_inv).comp
      (NonabelianExteriorSquare.lift (fun g h : G ↦ _root_.NonabelianExteriorSquare.wedge g⁻¹ h⁻¹)
        isRightBiderivation_wedge_inv (fun g ↦ _root_.NonabelianExteriorSquare.wedge_self g⁻¹))) =
      MonoidHom.id (NonabelianExteriorSquare G)) x
  right_inv y := DFunLike.congr_fun
    (by ext g h; simp : ((NonabelianExteriorSquare.lift
      (fun g h : G ↦ _root_.NonabelianExteriorSquare.wedge g⁻¹ h⁻¹) isRightBiderivation_wedge_inv
      (fun g ↦ _root_.NonabelianExteriorSquare.wedge_self g⁻¹)).comp
      (_root_.NonabelianExteriorSquare.lift
        (fun g h : G ↦ NonabelianExteriorSquare.wmul g⁻¹ h⁻¹) isCrossedAlternating_wmul_inv)) =
      MonoidHom.id (_root_.NonabelianExteriorSquare G)) y

@[simp]
theorem exteriorMulEquivCanonical_wmul (g h : G) :
    exteriorMulEquivCanonical (NonabelianExteriorSquare.wmul g h) =
      _root_.NonabelianExteriorSquare.wedge g⁻¹ h⁻¹ :=
  NonabelianExteriorSquare.lift_wmul _ isRightBiderivation_wedge_inv
    (fun g ↦ _root_.NonabelianExteriorSquare.wedge_self g⁻¹) g h

@[simp]
theorem exteriorMulEquivCanonical_symm_wedge (g h : G) :
    exteriorMulEquivCanonical.symm (_root_.NonabelianExteriorSquare.wedge g h) =
      NonabelianExteriorSquare.wmul g⁻¹ h⁻¹ :=
  _root_.NonabelianExteriorSquare.lift_wedge _ isCrossedAlternating_wmul_inv g h

/-- Compatibility of `exteriorMulEquivCanonical` with the commutator homomorphisms onto `G`. -/
@[simp]
theorem canonical_commutatorHom_exteriorMulEquivCanonical (x : NonabelianExteriorSquare G) :
    _root_.NonabelianExteriorSquare.commutatorHom (exteriorMulEquivCanonical x) =
      NonabelianExteriorSquare.commHom x := by
  suffices hhom : _root_.NonabelianExteriorSquare.commutatorHom.comp
      exteriorMulEquivCanonical.toMonoidHom = NonabelianExteriorSquare.commHom from
    DFunLike.congr_fun hhom x
  ext g h
  simp [rcomm_eq_commutatorElement]

end CanonicalBridge

/-! ### 2. Exterior Square of a Free Group and Miller's Central Cover Theorem -/

section FreeGroupExterior

private lemma smul_wedge {G : Type*} [Group G] (g x y : G) :
    g • _root_.NonabelianExteriorSquare.wedge x y =
      _root_.NonabelianExteriorSquare.wedge (g * x * g⁻¹) (g * y * g⁻¹) :=
  _root_.NonabelianExteriorSquare.conjAut_apply_wedge g x y

private lemma wedge_commutatorHom_wedge {G : Type*} [Group G] (b c x : G) :
    _root_.NonabelianExteriorSquare.wedge ⁅b, c⁆ x =
      _root_.NonabelianExteriorSquare.wedge b c *
        (x • (_root_.NonabelianExteriorSquare.wedge b c)⁻¹) := by
  let e := exteriorMulEquivCanonical (G := G)
  let q := upsilonQuotDeltaMulEquivExterior (G := G)
  have hr : (nuComm x⁻¹ (rcomm c⁻¹ b⁻¹))⁻¹ =
      (nuComm c⁻¹ b⁻¹)⁻¹ * nuComm (rconj c⁻¹ x⁻¹) (rconj b⁻¹ x⁻¹) := by
    rw [nuComm_rcomm_right', inv_inv, rcomm_eq_inv_mul_rconj, rconj_nuComm_inl,
      show rconj c⁻¹ x⁻¹ = x * c⁻¹ * x⁻¹ by simp [rconj_def],
      show rconj b⁻¹ x⁻¹ = x * b⁻¹ * x⁻¹ by simp [rconj_def]]
  have hmem : nuComm x⁻¹ (rcomm c⁻¹ b⁻¹) * nuComm (rcomm c⁻¹ b⁻¹) x⁻¹ ∈ deltaSubgroup G :=
    nuComm_mul_nuComm_swap_mem_deltaSubgroup _ _
  have heq_sub :
      (⟨(nuComm x⁻¹ (rcomm c⁻¹ b⁻¹))⁻¹,
        Subgroup.inv_mem _ (nuComm_mem_upsilonSubgroup _ _)⟩ : upsilonSubgroup G) =
      ⟨(nuComm c⁻¹ b⁻¹)⁻¹ * nuComm (rconj c⁻¹ x⁻¹) (rconj b⁻¹ x⁻¹),
        Subgroup.mul_mem _ (Subgroup.inv_mem _ (nuComm_mem_upsilonSubgroup _ _))
          (nuComm_mem_upsilonSubgroup _ _)⟩ := Subtype.ext hr
  have hq : QuotientGroup.mk (s := (deltaSubgroup G).subgroupOf (upsilonSubgroup G))
      ⟨nuComm (rcomm c⁻¹ b⁻¹) x⁻¹, nuComm_mem_upsilonSubgroup _ _⟩ =
      QuotientGroup.mk
        (⟨nuComm c⁻¹ b⁻¹, nuComm_mem_upsilonSubgroup _ _⟩⁻¹ *
          ⟨nuComm (rconj c⁻¹ x⁻¹) (rconj b⁻¹ x⁻¹), nuComm_mem_upsilonSubgroup _ _⟩) := by
    rw [show (⟨nuComm c⁻¹ b⁻¹, nuComm_mem_upsilonSubgroup _ _⟩⁻¹ *
        ⟨nuComm (rconj c⁻¹ x⁻¹) (rconj b⁻¹ x⁻¹), nuComm_mem_upsilonSubgroup _ _⟩ :
        upsilonSubgroup G) =
      ⟨(nuComm c⁻¹ b⁻¹)⁻¹ * nuComm (rconj c⁻¹ x⁻¹) (rconj b⁻¹ x⁻¹),
        Subgroup.mul_mem _ (Subgroup.inv_mem _ (nuComm_mem_upsilonSubgroup _ _))
          (nuComm_mem_upsilonSubgroup _ _)⟩ from rfl, ← heq_sub]
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
    change (nuComm (rcomm c⁻¹ b⁻¹) x⁻¹)⁻¹ * (nuComm x⁻¹ (rcomm c⁻¹ b⁻¹))⁻¹ ∈ deltaSubgroup G
    rw [← mul_inv_rev]
    exact Subgroup.inv_mem _ hmem
  have he := congrArg (fun u ↦ e (q u)) hq
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv, map_mul, map_inv] at he
  simp only [q, e, upsilonQuotDeltaMulEquivExterior_mk_nuComm, exteriorMulEquivCanonical_wmul,
    inv_inv] at he
  have hL : (rcomm c⁻¹ b⁻¹)⁻¹ = ⁅b, c⁆ := by
    rw [rcomm_eq_commutatorElement, inv_inv, inv_inv, commutatorElement_inv]
  have hconj1 : (rconj c⁻¹ x⁻¹)⁻¹ = x * c * x⁻¹ := by simp [rconj_def, mul_assoc]
  have hconj2 : (rconj b⁻¹ x⁻¹)⁻¹ = x * b * x⁻¹ := by simp [rconj_def, mul_assoc]
  have hinv_bc : (_root_.NonabelianExteriorSquare.wedge c b)⁻¹ =
      _root_.NonabelianExteriorSquare.wedge b c :=
    _root_.NonabelianExteriorSquare.inv_wedge c b
  rw [hL, hconj1, hconj2, ← smul_wedge, hinv_bc,
    ← _root_.NonabelianExteriorSquare.inv_wedge b c] at he
  exact he

private lemma wedge_commutatorHom_eq {G : Type*} [Group G]
    (t : _root_.NonabelianExteriorSquare G) (x : G) :
    _root_.NonabelianExteriorSquare.wedge (_root_.NonabelianExteriorSquare.commutatorHom t) x =
      t * (x • t⁻¹) := by
  let P : Subgroup (_root_.NonabelianExteriorSquare G) :=
    { carrier := {t | ∀ x : G,
        _root_.NonabelianExteriorSquare.wedge
          (_root_.NonabelianExteriorSquare.commutatorHom t) x = t * (x • t⁻¹)}
      one_mem' := fun x ↦ by simp
      mul_mem' := fun {t₁ t₂} ht₁ ht₂ x ↦ by
        rw [map_mul, _root_.NonabelianExteriorSquare.wedge_mul_left,
          ← smul_wedge, ht₂, ht₁,
          _root_.PaperLib.IsCrossedModule.peiffer_eq_conj
            (bdy := _root_.NonabelianExteriorSquare.commutatorHom (G := G)) t₁]
        simp only [MulAut.conj_apply, mul_inv_rev, smul_mul', mul_assoc]
        group
      inv_mem' := fun {t} ht x ↦ by
        rw [map_inv, _root_.NonabelianExteriorSquare.wedge_inv_left,
          ht ((_root_.NonabelianExteriorSquare.commutatorHom t)⁻¹ * x *
            _root_.NonabelianExteriorSquare.commutatorHom t),
          mul_inv_rev, inv_inv]
        have hact : ((_root_.NonabelianExteriorSquare.commutatorHom t)⁻¹ * x *
            _root_.NonabelianExteriorSquare.commutatorHom t) • t = t⁻¹ * (x • t) * t := by
          rw [mul_smul, mul_smul, _root_.PaperLib.IsCrossedModule.bdy_smul_self,
            _root_.PaperLib.IsCrossedModule.bdy_inv_smul]
        rw [smul_inv', inv_inv, hact]
        group }
  have htop : P = ⊤ := by
    rw [eq_top_iff]; intro s _
    refine QuotientGroup.induction_on s fun w ↦ ?_
    change _root_.NonabelianExteriorSquare.mkHom w ∈ P
    refine FreeGroup.induction_on w P.one_mem (fun ⟨b, c⟩ x ↦ ?_)
      (fun ⟨b, c⟩ ih ↦ by rw [map_inv]; exact P.inv_mem ih)
      (fun _ _ ih₁ ih₂ ↦ by rw [map_mul]; exact P.mul_mem ih₁ ih₂)
    change _root_.NonabelianExteriorSquare.wedge
      (_root_.NonabelianExteriorSquare.commutatorHom
        (_root_.NonabelianExteriorSquare.wedge b c)) x =
      _root_.NonabelianExteriorSquare.wedge b c *
        (x • (_root_.NonabelianExteriorSquare.wedge b c)⁻¹)
    rw [_root_.NonabelianExteriorSquare.commutatorHom_wedge]
    exact wedge_commutatorHom_wedge b c x
  exact (htop ▸ Subgroup.mem_top t : t ∈ P) x

private lemma wedge_mul_left_smul' {G : Type*} [Group G] (g₁ g₂ h : G) :
    _root_.NonabelianExteriorSquare.wedge (g₁ * g₂) h =
      (g₁ • _root_.NonabelianExteriorSquare.wedge g₂ h) *
        _root_.NonabelianExteriorSquare.wedge g₁ h := by
  rw [_root_.NonabelianExteriorSquare.wedge_mul_left, smul_wedge]

private lemma wedge_mul_right_smul' {G : Type*} [Group G] (g h₁ h₂ : G) :
    _root_.NonabelianExteriorSquare.wedge g (h₁ * h₂) =
      _root_.NonabelianExteriorSquare.wedge g h₁ *
        (h₁ • _root_.NonabelianExteriorSquare.wedge g h₂) := by
  rw [_root_.NonabelianExteriorSquare.wedge_mul_right, smul_wedge]

private structure FreeTower (n k : ℕ) where
  grp : Type
  [instGrp : Group grp]
  act : FreeGroup (Fin n) →* MulAut grp
  incl : _root_.NonabelianExteriorSquare (FreeGroup (Fin n)) →* grp
  proj : grp →* Multiplicative (Fin n → ℤ)
  incl_inj : Function.Injective incl
  incl_smul : ∀ g t, incl (g • t) = act g (incl t)
  peiffer : ∀ t y, incl t * y * (incl t)⁻¹ =
    act (_root_.NonabelianExteriorSquare.commutatorHom t) y
  proj_act : ∀ g y, proj (act g y) = proj y
  proj_incl : ∀ t, proj (incl t) = 1
  proj_ker_le : k ≤ n → proj.ker ≤ incl.range
  proj_ge : k ≤ n → ∀ y (j : Fin n), k ≤ j.1 → Multiplicative.toAdd (proj y) j = 0

attribute [local instance] FreeTower.instGrp

private def finGen (n k : ℕ) : FreeGroup (Fin n) :=
  if hk : k < n then FreeGroup.of ⟨k, hk⟩ else 1

private def freeTowerZero (n : ℕ) : FreeTower n 0 where
  grp := _root_.NonabelianExteriorSquare (FreeGroup (Fin n))
  act := _root_.NonabelianExteriorSquare.conjAut
  incl := MonoidHom.id _
  proj := 1
  incl_inj := Function.injective_id
  incl_smul := fun _ _ ↦ rfl
  peiffer := fun t y ↦ (_root_.PaperLib.IsCrossedModule.peiffer_eq_conj
    (bdy := _root_.NonabelianExteriorSquare.commutatorHom) t y).symm
  proj_act := fun _ _ ↦ rfl
  proj_incl := fun _ ↦ rfl
  proj_ker_le := fun _ x _ ↦ ⟨x, rfl⟩
  proj_ge := fun _ _ _ _ ↦ rfl

private def freeTowerDelta {n k : ℕ} (T : FreeTower n k) : Multiplicative ℤ →* MulAut T.grp :=
  zpowersHom (MulAut T.grp) (T.act (finGen n k))

private abbrev FreeTowerSuccGrp {n k : ℕ} (T : FreeTower n k) : Type :=
  T.grp ⋊[freeTowerDelta T] Multiplicative ℤ

private def freeTowerStepMap {n k : ℕ} (T : FreeTower n k) (g : FreeGroup (Fin n)) :
    Multiplicative ℤ →* FreeTowerSuccGrp T :=
  zpowersHom (FreeTowerSuccGrp T)
    ⟨T.incl (_root_.NonabelianExteriorSquare.wedge g (finGen n k)), Multiplicative.ofAdd 1⟩

private lemma freeTowerCompat {n k : ℕ} (T : FreeTower n k) (g : FreeGroup (Fin n))
    (m : Multiplicative ℤ) :
    ((SemidirectProduct.inl : T.grp →* FreeTowerSuccGrp T).comp
        (T.act g).toMonoidHom).comp (freeTowerDelta T m).toMonoidHom =
      (MulAut.conj (freeTowerStepMap T g m)).toMonoidHom.comp
        ((SemidirectProduct.inl : T.grp →* FreeTowerSuccGrp T).comp (T.act g).toMonoidHom) := by
  let stepIncl : T.grp →* FreeTowerSuccGrp T := SemidirectProduct.inl
  let stepMap := freeTowerStepMap T
  let δ := freeTowerDelta T
  let S : Subgroup (Multiplicative ℤ) :=
    { carrier := {m | ∀ y : T.grp,
        stepIncl (T.act g (δ m y)) = stepMap g m * stepIncl (T.act g y) * (stepMap g m)⁻¹}
      one_mem' := fun y ↦ by simp [stepMap, freeTowerStepMap]
      mul_mem' := fun {m₁ m₂} hm₁ hm₂ y ↦ by
        change stepIncl (T.act g (δ (m₁ * m₂) y)) =
          stepMap g (m₁ * m₂) * stepIncl (T.act g y) * (stepMap g (m₁ * m₂))⁻¹
        rw [map_mul δ m₁ m₂, MulAut.mul_apply, hm₁ (δ m₂ y), hm₂ y, map_mul (stepMap g) m₁ m₂]
        group
      inv_mem' := fun {m} hm y ↦ by
        change stepIncl (T.act g (δ m⁻¹ y)) =
          stepMap g m⁻¹ * stepIncl (T.act g y) * (stepMap g m⁻¹)⁻¹
        have hmy := hm (δ m⁻¹ y)
        rw [← MulAut.mul_apply (e₁ := δ m) (e₂ := δ m⁻¹), ← map_mul δ, mul_inv_cancel, map_one,
          MulAut.one_apply] at hmy
        rw [map_inv (stepMap g), hmy]
        group }
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ S := fun y ↦ by
    have hδ1 : δ (Multiplicative.ofAdd 1) y = T.act (finGen n k) y := by simp [δ, freeTowerDelta]
    have hsm1 : stepMap g (Multiplicative.ofAdd 1) =
        stepIncl (T.incl (_root_.NonabelianExteriorSquare.wedge g (finGen n k))) *
          SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
      simp [stepMap, freeTowerStepMap, stepIncl, SemidirectProduct.mk_eq_inl_mul_inr]
    have hconj_inr : SemidirectProduct.inr (Multiplicative.ofAdd 1) * stepIncl (T.act g y) *
        (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ =
        stepIncl (T.act (finGen n k) (T.act g y)) := by
      change SemidirectProduct.inr (Multiplicative.ofAdd 1) * SemidirectProduct.inl (T.act g y) *
          (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ =
        SemidirectProduct.inl (T.act (finGen n k) (T.act g y))
      rw [← map_inv SemidirectProduct.inr,
        ← SemidirectProduct.inl_aut (φ := freeTowerDelta T) (Multiplicative.ofAdd 1) (T.act g y)]
      simp [freeTowerDelta]
    rw [hsm1, mul_inv_rev,
      show stepIncl (T.incl (_root_.NonabelianExteriorSquare.wedge g (finGen n k))) *
          SemidirectProduct.inr (Multiplicative.ofAdd 1) * stepIncl (T.act g y) *
          ((SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ *
            (stepIncl (T.incl (_root_.NonabelianExteriorSquare.wedge g (finGen n k))))⁻¹) =
        stepIncl (T.incl (_root_.NonabelianExteriorSquare.wedge g (finGen n k))) *
          (SemidirectProduct.inr (Multiplicative.ofAdd 1) * stepIncl (T.act g y) *
            (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹) *
          (stepIncl (T.incl (_root_.NonabelianExteriorSquare.wedge g (finGen n k))))⁻¹ by group]
    rw [hconj_inr, ← map_inv stepIncl, ← map_mul stepIncl, ← map_mul stepIncl, T.peiffer,
      _root_.NonabelianExteriorSquare.commutatorHom_wedge, hδ1]
    congr 1
    simp only [← MulAut.mul_apply, ← map_mul]
    congr 2
    rw [commutatorElement_def]
    group
  have htop : S = ⊤ := by
    rw [eq_top_iff]; intro m _
    have hm : m ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ)) :=
      ⟨m.toAdd, by dsimp only; rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩
    rw [← Subgroup.zpowers_le] at h1
    exact h1 hm
  exact MonoidHom.ext fun y ↦ (htop ▸ Subgroup.mem_top m : m ∈ S) y

private def freeTowerEnd {n k : ℕ} (T : FreeTower n k) (g : FreeGroup (Fin n)) :
    FreeTowerSuccGrp T →* FreeTowerSuccGrp T :=
  SemidirectProduct.lift
    ((SemidirectProduct.inl : T.grp →* FreeTowerSuccGrp T).comp (T.act g).toMonoidHom)
    (freeTowerStepMap T g) (freeTowerCompat T g)

private lemma freeTowerEnd_one {n k : ℕ} (T : FreeTower n k) :
    freeTowerEnd T 1 = MonoidHom.id (FreeTowerSuccGrp T) := by
  refine SemidirectProduct.hom_ext ?_ ?_
  · exact MonoidHom.ext fun y ↦ by simp [freeTowerEnd]
  · refine MonoidHom.ext fun m ↦ ?_
    have hpow : ∀ z : ℤ, freeTowerStepMap T 1 (Multiplicative.ofAdd z) =
        SemidirectProduct.inr (Multiplicative.ofAdd z) := fun z ↦ by
      have hof : Multiplicative.ofAdd z = (Multiplicative.ofAdd (1 : ℤ)) ^ z := by
        rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
      rw [hof, map_zpow, map_zpow]
      congr 1
      simp [freeTowerStepMap]
    dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply, freeTowerEnd]
    rw [SemidirectProduct.lift_inr]
    exact (hpow m.toAdd).trans (by simp)

private lemma freeTowerEnd_comp {n k : ℕ} (T : FreeTower n k) (g₁ g₂ : FreeGroup (Fin n)) :
    (freeTowerEnd T g₁).comp (freeTowerEnd T g₂) = freeTowerEnd T (g₁ * g₂) := by
  let stepIncl : T.grp →* FreeTowerSuccGrp T := SemidirectProduct.inl
  let stepMap := freeTowerStepMap T
  refine SemidirectProduct.hom_ext ?_ ?_
  · exact MonoidHom.ext fun y ↦ by
      dsimp only [MonoidHom.comp_apply, freeTowerEnd]
      rw [SemidirectProduct.lift_inl]
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [SemidirectProduct.lift_inl, SemidirectProduct.lift_inl]
      simp
  · refine MonoidHom.ext fun m ↦ ?_
    have hm1 : (freeTowerEnd T g₁) (stepMap g₂ (Multiplicative.ofAdd 1)) =
        stepMap (g₁ * g₂) (Multiplicative.ofAdd 1) := by
      have hsm2 : stepMap g₂ (Multiplicative.ofAdd 1) =
          stepIncl (T.incl (_root_.NonabelianExteriorSquare.wedge g₂ (finGen n k))) *
            SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
        simp [stepMap, freeTowerStepMap, stepIncl, SemidirectProduct.mk_eq_inl_mul_inr]
      have hsm1 : stepMap g₁ (Multiplicative.ofAdd 1) =
          stepIncl (T.incl (_root_.NonabelianExteriorSquare.wedge g₁ (finGen n k))) *
            SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
        simp [stepMap, freeTowerStepMap, stepIncl, SemidirectProduct.mk_eq_inl_mul_inr]
      dsimp only [freeTowerEnd] at hsm2 ⊢
      rw [hsm2, map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr]
      change stepIncl (T.act g₁
          (T.incl (_root_.NonabelianExteriorSquare.wedge g₂ (finGen n k)))) *
        stepMap g₁ (Multiplicative.ofAdd 1) = _
      rw [hsm1, ← T.incl_smul, ← mul_assoc, ← map_mul stepIncl, ← map_mul T.incl,
        ← wedge_mul_left_smul', ← SemidirectProduct.mk_eq_inl_mul_inr]
      simp [stepMap, freeTowerStepMap]
    have hpow : ∀ z : ℤ,
        (freeTowerEnd T g₁) (freeTowerEnd T g₂ (SemidirectProduct.inr (Multiplicative.ofAdd z))) =
          freeTowerEnd T (g₁ * g₂) (SemidirectProduct.inr (Multiplicative.ofAdd z)) := fun z ↦ by
      have hz : (SemidirectProduct.inr (Multiplicative.ofAdd z) : FreeTowerSuccGrp T) =
          (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) : FreeTowerSuccGrp T) ^ z := by
        rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
      rw [hz, map_zpow, map_zpow, map_zpow]
      have he2 : freeTowerEnd T g₂ (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))) =
          stepMap g₂ (Multiplicative.ofAdd 1) := SemidirectProduct.lift_inr _ _ _ _
      have he12 : freeTowerEnd T (g₁ * g₂) (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))) =
          stepMap (g₁ * g₂) (Multiplicative.ofAdd 1) := SemidirectProduct.lift_inr _ _ _ _
      rw [he2, he12, hm1]
    dsimp only [MonoidHom.comp_apply]
    simpa only [ofAdd_toAdd] using hpow m.toAdd

private def freeTowerAct {n k : ℕ} (T : FreeTower n k) :
    FreeGroup (Fin n) →* MulAut (FreeTowerSuccGrp T) where
  toFun g :=
    { toFun := freeTowerEnd T g
      invFun := freeTowerEnd T g⁻¹
      map_mul' := map_mul (freeTowerEnd T g)
      left_inv := fun e ↦ DFunLike.congr_fun
        ((freeTowerEnd_comp T g⁻¹ g).trans (by rw [inv_mul_cancel, freeTowerEnd_one])) e
      right_inv := fun e ↦ DFunLike.congr_fun
        ((freeTowerEnd_comp T g g⁻¹).trans (by rw [mul_inv_cancel, freeTowerEnd_one])) e }
  map_one' := MulEquiv.ext fun e ↦ DFunLike.congr_fun (freeTowerEnd_one T) e
  map_mul' g₁ g₂ := MulEquiv.ext fun e ↦ DFunLike.congr_fun (freeTowerEnd_comp T g₁ g₂).symm e

private def freeTowerSingle {n k : ℕ} (m : Multiplicative ℤ) : Multiplicative (Fin n → ℤ) :=
  if hk : k < n then
    Multiplicative.ofAdd (m.toAdd • Pi.single (M := fun _ ↦ ℤ) ⟨k, hk⟩ (1 : ℤ))
  else 1

private def freeTowerSingleMon (n k : ℕ) : Multiplicative ℤ →* Multiplicative (Fin n → ℤ) where
  toFun := freeTowerSingle (n := n) (k := k)
  map_one' := by dsimp only [freeTowerSingle]; split_ifs <;> simp
  map_mul' m₁ m₂ := by
    dsimp only [freeTowerSingle]; split_ifs
    · rw [toAdd_mul, add_smul, ofAdd_add]
    · simp

private def freeTowerProj {n k : ℕ} (T : FreeTower n k) :
    FreeTowerSuccGrp T →* Multiplicative (Fin n → ℤ) :=
  SemidirectProduct.lift T.proj (freeTowerSingleMon n k) fun m ↦ MonoidHom.ext fun y ↦ by
    let P : Subgroup (Multiplicative ℤ) :=
      { carrier := {m | ∀ y : T.grp, T.proj (freeTowerDelta T m y) = T.proj y}
        one_mem' := fun y ↦ by simp
        mul_mem' := fun {m₁ m₂} hm₁ hm₂ y ↦ by
          change T.proj (freeTowerDelta T (m₁ * m₂) y) = T.proj y
          rw [map_mul, MulAut.mul_apply, hm₁, hm₂]
        inv_mem' := fun {m} hm y ↦ by
          change T.proj (freeTowerDelta T m⁻¹ y) = T.proj y
          have hmy := hm (freeTowerDelta T m⁻¹ y)
          rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at hmy
          exact hmy.symm }
    have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ P := fun y ↦ by
      simp [freeTowerDelta, T.proj_act]
    have htop : P = ⊤ := by
      rw [eq_top_iff]; intro m _
      have hm : m ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ)) :=
        ⟨m.toAdd, by dsimp only; rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩
      rw [← Subgroup.zpowers_le] at h1
      exact h1 hm
    simp [(htop ▸ Subgroup.mem_top m : m ∈ P) y, MulAut.conj_apply]

@[reducible]
private def freeTowerSucc {n k : ℕ} (T : FreeTower n k) : FreeTower n (k + 1) where
  grp := FreeTowerSuccGrp T
  act := freeTowerAct T
  incl := (SemidirectProduct.inl : T.grp →* FreeTowerSuccGrp T).comp T.incl
  proj := freeTowerProj T
  incl_inj := SemidirectProduct.inl_injective.comp T.incl_inj
  incl_smul g t := by
    change (SemidirectProduct.inl : T.grp →* FreeTowerSuccGrp T) (T.incl (g • t)) =
      freeTowerEnd T g (SemidirectProduct.inl (T.incl t))
    dsimp only [freeTowerEnd]
    rw [SemidirectProduct.lift_inl, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, T.incl_smul]
  peiffer t y := by
    let c := _root_.NonabelianExteriorSquare.commutatorHom t
    let stepIncl : T.grp →* FreeTowerSuccGrp T := SemidirectProduct.inl
    let P : Subgroup (FreeTowerSuccGrp T) :=
      { carrier := {y | stepIncl (T.incl t) * y * (stepIncl (T.incl t))⁻¹ = freeTowerEnd T c y}
        one_mem' := by simp
        mul_mem' := fun {y₁ y₂} hy₁ hy₂ ↦ by
          change stepIncl (T.incl t) * (y₁ * y₂) * (stepIncl (T.incl t))⁻¹ =
            freeTowerEnd T c (y₁ * y₂)
          rw [map_mul, ← hy₁, ← hy₂]
          group
        inv_mem' := fun {y} hy ↦ by
          change stepIncl (T.incl t) * y⁻¹ * (stepIncl (T.incl t))⁻¹ = freeTowerEnd T c y⁻¹
          rw [map_inv, ← hy]
          group }
    have hstep (a : T.grp) : stepIncl a ∈ P := by
      change stepIncl (T.incl t) * stepIncl a * (stepIncl (T.incl t))⁻¹ =
        freeTowerEnd T c (stepIncl a)
      rw [← map_inv stepIncl, ← map_mul stepIncl, ← map_mul stepIncl, T.peiffer]
      simp [freeTowerEnd, stepIncl, c]
    have hinr1 :
        (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) : FreeTowerSuccGrp T) ∈ P := by
      change stepIncl (T.incl t) * SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) *
          (stepIncl (T.incl t))⁻¹ =
        freeTowerEnd T c (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))
      have hconj_inr : (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) : FreeTowerSuccGrp T) *
          stepIncl (T.incl t)⁻¹ *
          (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) : FreeTowerSuccGrp T)⁻¹ =
            stepIncl (freeTowerDelta T (Multiplicative.ofAdd 1) (T.incl t)⁻¹) := by
        change SemidirectProduct.inr (Multiplicative.ofAdd 1) * SemidirectProduct.inl (T.incl t)⁻¹ *
            (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ =
          SemidirectProduct.inl (freeTowerDelta T (Multiplicative.ofAdd 1) (T.incl t)⁻¹)
        rw [← map_inv SemidirectProduct.inr]
        exact (SemidirectProduct.inl_aut (φ := freeTowerDelta T) (Multiplicative.ofAdd (1 : ℤ))
          (T.incl t)⁻¹).symm
      have hδ1 : freeTowerDelta T (Multiplicative.ofAdd 1) (T.incl t)⁻¹ =
          T.incl (finGen n k • t⁻¹) := by
        simp [freeTowerDelta, T.incl_smul]
      have hleft : stepIncl (T.incl t) * SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) *
          (stepIncl (T.incl t))⁻¹ =
          stepIncl (T.incl (_root_.NonabelianExteriorSquare.wedge c (finGen n k))) *
            SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) := by
        rw [wedge_commutatorHom_eq t (finGen n k), map_mul T.incl, map_mul stepIncl]
        calc stepIncl (T.incl t) * SemidirectProduct.inr (Multiplicative.ofAdd 1) *
              (stepIncl (T.incl t))⁻¹
            = stepIncl (T.incl t) *
                (SemidirectProduct.inr (Multiplicative.ofAdd 1) * stepIncl (T.incl t)⁻¹ *
                  (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹) *
                SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
                rw [map_inv stepIncl]; group
          _ = stepIncl (T.incl t) * stepIncl (T.incl (finGen n k • t⁻¹)) *
                SemidirectProduct.inr (Multiplicative.ofAdd 1) := by rw [hconj_inr, hδ1]
      rw [hleft, freeTowerEnd, SemidirectProduct.lift_inr]
      simp [freeTowerStepMap, stepIncl, SemidirectProduct.mk_eq_inl_mul_inr]
    have hpow : y.right = (Multiplicative.ofAdd (1 : ℤ)) ^ y.right.toAdd := by
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    have hy_eq : y = stepIncl y.left * SemidirectProduct.inr y.right := by
      rcases y with ⟨yl, yr⟩
      exact SemidirectProduct.mk_eq_inl_mul_inr yr yl
    rw [hy_eq, hpow, map_zpow]
    exact P.mul_mem (hstep y.left) (P.zpow_mem hinr1 _)
  proj_act g y := by
    suffices hhom : (freeTowerProj T).comp (freeTowerEnd T g) = freeTowerProj T from
      DFunLike.congr_fun hhom y
    refine SemidirectProduct.hom_ext ?_ ?_
    · refine MonoidHom.ext fun a ↦ ?_
      change freeTowerProj T (freeTowerEnd T g (SemidirectProduct.inl a)) =
        freeTowerProj T (SemidirectProduct.inl a)
      dsimp only [freeTowerProj, freeTowerEnd]
      rw [SemidirectProduct.lift_inl, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        SemidirectProduct.lift_inl, SemidirectProduct.lift_inl, T.proj_act]
    · refine MonoidHom.ext fun m ↦ ?_
      have h1 : freeTowerProj T
          (freeTowerEnd T g (SemidirectProduct.inr (Multiplicative.ofAdd 1))) =
          freeTowerSingleMon n k (Multiplicative.ofAdd 1) := by
        dsimp only [freeTowerProj, freeTowerEnd]
        rw [SemidirectProduct.lift_inr]
        simp [freeTowerStepMap, SemidirectProduct.mk_eq_inl_mul_inr, T.proj_incl]
      have hpow : ∀ z : ℤ, freeTowerProj T
          (freeTowerEnd T g (SemidirectProduct.inr (Multiplicative.ofAdd z))) =
          freeTowerSingleMon n k (Multiplicative.ofAdd z) := fun z ↦ by
        have hinr : (SemidirectProduct.inr (Multiplicative.ofAdd z) : FreeTowerSuccGrp T) =
            (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) : FreeTowerSuccGrp T) ^ z := by
          rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
        rw [hinr, map_zpow, map_zpow, h1, ← map_zpow]
        congr 1
        rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
      change freeTowerProj T (freeTowerEnd T g (SemidirectProduct.inr m)) =
        freeTowerProj T (SemidirectProduct.inr m)
      have hrhs : freeTowerProj T (SemidirectProduct.inr m) = freeTowerSingleMon n k m := by
        dsimp only [freeTowerProj]
        exact SemidirectProduct.lift_inr _ _ _ _
      rw [hrhs]
      have h := hpow m.toAdd
      rwa [ofAdd_toAdd] at h
  proj_incl t := by
    dsimp only [freeTowerProj, MonoidHom.comp_apply]
    rw [SemidirectProduct.lift_inl, T.proj_incl]
  proj_ker_le hk1 y hy := by
    have hk : k < n := hk1
    have hpy : T.proj y.left * freeTowerSingleMon n k y.right = 1 := by
      have hy' : freeTowerProj T (SemidirectProduct.inl y.left * SemidirectProduct.inr y.right) =
          1 := by
        rw [← SemidirectProduct.mk_eq_inl_mul_inr]
        exact hy
      dsimp only [freeTowerProj] at hy'
      rw [map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr] at hy'
      exact hy'
    have hk_coord := congrArg (fun u : Multiplicative (Fin n → ℤ) ↦ u.toAdd ⟨k, hk⟩) hpy
    have hzero : (T.proj y.left).toAdd ⟨k, hk⟩ = 0 := T.proj_ge (Nat.le_of_lt hk) _ _ le_rfl
    have hs_coord : (freeTowerSingleMon n k y.right).toAdd ⟨k, hk⟩ = y.right.toAdd := by
      change (freeTowerSingle (n := n) (k := k) y.right).toAdd ⟨k, hk⟩ = y.right.toAdd
      simp [freeTowerSingle, hk]
    rw [toAdd_mul, Pi.add_apply, hzero, zero_add, hs_coord, toAdd_one, Pi.zero_apply] at hk_coord
    have hm1 : y.right = 1 := Multiplicative.toAdd.injective (by simpa using hk_coord)
    rw [hm1, map_one, mul_one] at hpy
    obtain ⟨t, ht⟩ := T.proj_ker_le (Nat.le_of_lt hk) hpy
    exact ⟨t, SemidirectProduct.ext ht hm1.symm⟩
  proj_ge hk1 y j hj := by
    have hk : k < n := hk1
    have ha : (T.proj y.left).toAdd j = 0 := T.proj_ge (Nat.le_of_lt hk) y.left j (by omega)
    have hne : j ≠ ⟨k, hk⟩ := fun h ↦ by simp [h] at hj
    have hpy : freeTowerProj T y = T.proj y.left * freeTowerSingleMon n k y.right := by
      have hy_eq : y = SemidirectProduct.inl y.left * SemidirectProduct.inr y.right := by
        rcases y with ⟨yl, yr⟩
        exact SemidirectProduct.mk_eq_inl_mul_inr yr yl
      have h := congrArg (freeTowerProj T) hy_eq
      dsimp only [freeTowerProj] at h
      rw [map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr] at h
      exact h
    have hs_coord : (freeTowerSingleMon n k y.right).toAdd j = 0 := by
      change (freeTowerSingle (n := n) (k := k) y.right).toAdd j = 0
      simp [freeTowerSingle, hk, hne]
    rw [hpy, toAdd_mul, Pi.add_apply, ha, hs_coord, zero_add]

private lemma freeTowerSucc_act_inl {n k : ℕ} (T : FreeTower n k) (g : FreeGroup (Fin n))
    (y : T.grp) :
    (freeTowerSucc T).act g (SemidirectProduct.inl y : FreeTowerSuccGrp T) =
      SemidirectProduct.inl (T.act g y) :=
  SemidirectProduct.lift_inl
    ((SemidirectProduct.inl : T.grp →* FreeTowerSuccGrp T).comp (T.act g).toMonoidHom)
    (freeTowerStepMap T g) (freeTowerCompat T g) y

private lemma freeTowerSucc_act_inr_one {n k : ℕ} (T : FreeTower n k) (g : FreeGroup (Fin n)) :
    (freeTowerSucc T).act g
        (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) : FreeTowerSuccGrp T) =
      SemidirectProduct.inl (T.incl (_root_.NonabelianExteriorSquare.wedge g (finGen n k))) *
        SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) := by
  change freeTowerEnd T g (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))) = _
  dsimp only [freeTowerEnd]
  rw [SemidirectProduct.lift_inr]
  simp [freeTowerStepMap, SemidirectProduct.mk_eq_inl_mul_inr]

@[reducible]
private def freeTower (n : ℕ) : (k : ℕ) → FreeTower n k
  | 0 => freeTowerZero n
  | k + 1 => freeTowerSucc (freeTower n k)

private def freeTowerStep (n k : ℕ) : (freeTower n k).grp →* (freeTower n (k + 1)).grp :=
  SemidirectProduct.inl (N := (freeTower n k).grp) (G := Multiplicative ℤ)
    (φ := freeTowerDelta (freeTower n k))

private lemma freeTowerStep_incl {n k : ℕ}
    (t : _root_.NonabelianExteriorSquare (FreeGroup (Fin n))) :
    freeTowerStep n k ((freeTower n k).incl t) = (freeTower n (k + 1)).incl t :=
  rfl

private lemma freeTowerStep_act {n k : ℕ} (g : FreeGroup (Fin n)) (y : (freeTower n k).grp) :
    freeTowerStep n k ((freeTower n k).act g y) =
      (freeTower n (k + 1)).act g (freeTowerStep n k y) :=
  (freeTowerSucc_act_inl (freeTower n k) g y).symm

private def freeTowerGen (n : ℕ) (i : Fin n) : (k : ℕ) → (freeTower n k).grp
  | 0 => 1
  | k + 1 =>
    if k = i.1 then
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) :
        FreeTowerSuccGrp (freeTower n k))
    else freeTowerStep n k (freeTowerGen n i k)

private lemma freeTowerGen_succ_eq {n : ℕ} (i : Fin n) {k : ℕ} (hki : k = i.1) :
    freeTowerGen n i (k + 1) =
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) :
        FreeTowerSuccGrp (freeTower n k)) := by
  simp [freeTowerGen, hki]

private lemma freeTowerGen_succ_ne {n : ℕ} (i : Fin n) {k : ℕ} (hki : k ≠ i.1) :
    freeTowerGen n i (k + 1) = freeTowerStep n k (freeTowerGen n i k) := by
  rw [freeTowerGen, ite_eq_right_iff]
  exact fun h ↦ (hki h).elim

private lemma freeTowerGen_conj_incl {n : ℕ} (i : Fin n) {k : ℕ} (hk : i.1 < k)
    (t : _root_.NonabelianExteriorSquare (FreeGroup (Fin n))) :
    freeTowerGen n i k * (freeTower n k).incl t * (freeTowerGen n i k)⁻¹ =
      (freeTower n k).incl (FreeGroup.of i • t) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hki : k = i.1
    · rw [freeTowerGen_succ_eq i hki]
      have hfin : finGen n k = FreeGroup.of i := by
        simp only [finGen, show k < n by omega, ↓reduceDIte]
        exact congrArg FreeGroup.of (Fin.ext hki)
      have haut := SemidirectProduct.inl_aut (φ := freeTowerDelta (freeTower n k))
        (Multiplicative.ofAdd (1 : ℤ)) ((freeTower n k).incl t)
      change (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) :
            FreeTowerSuccGrp (freeTower n k)) *
          freeTowerStep n k ((freeTower n k).incl t) *
          (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) :
            FreeTowerSuccGrp (freeTower n k))⁻¹ =
        freeTowerStep n k ((freeTower n k).incl (FreeGroup.of i • t))
      simp only [freeTowerStep] at haut ⊢
      rw [← map_inv SemidirectProduct.inr, ← haut]
      simp only [freeTowerDelta, zpowersHom_apply, toAdd_ofAdd, zpow_one, hfin]
      rw [(freeTower n k).incl_smul]
      rfl
    · have hik : i.1 < k := by omega
      rw [freeTowerGen_succ_ne i hki, ← freeTowerStep_incl, ← map_inv (freeTowerStep n k),
        ← map_mul (freeTowerStep n k), ← map_mul (freeTowerStep n k), ih hik, freeTowerStep_incl]

private lemma freeTower_act_gen_mul_inv {n : ℕ} (g : FreeGroup (Fin n)) (i : Fin n) {k : ℕ}
    (hk : i.1 < k) :
    (freeTower n k).act g (freeTowerGen n i k) * (freeTowerGen n i k)⁻¹ =
      (freeTower n k).incl (_root_.NonabelianExteriorSquare.wedge g (FreeGroup.of i)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hki : k = i.1
    · rw [freeTowerGen_succ_eq i hki]
      have hfin : finGen n k = FreeGroup.of i := by
        simp only [finGen, show k < n by omega, ↓reduceDIte]
        exact congrArg FreeGroup.of (Fin.ext hki)
      change (freeTowerSucc (freeTower n k)).act g
            (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) :
              FreeTowerSuccGrp (freeTower n k)) *
          (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) :
            FreeTowerSuccGrp (freeTower n k))⁻¹ =
        freeTowerStep n k
          ((freeTower n k).incl (_root_.NonabelianExteriorSquare.wedge g (FreeGroup.of i)))
      rw [freeTowerSucc_act_inr_one, mul_inv_cancel_right, hfin]
      rfl
    · have hik : i.1 < k := by omega
      rw [freeTowerGen_succ_ne i hki, ← freeTowerStep_act, ← map_inv (freeTowerStep n k),
        ← map_mul (freeTowerStep n k), ih hik, freeTowerStep_incl]

private lemma commutatorElement_freeTowerGen {n : ℕ} (i j : Fin n) :
    ⁅freeTowerGen n i n, freeTowerGen n j n⁆ =
      (freeTower n n).incl
        (_root_.NonabelianExteriorSquare.wedge (FreeGroup.of i) (FreeGroup.of j)) := by
  suffices h : ∀ k : ℕ, i.1 < k → j.1 < k →
      ⁅freeTowerGen n i k, freeTowerGen n j k⁆ =
        (freeTower n k).incl
          (_root_.NonabelianExteriorSquare.wedge (FreeGroup.of i) (FreeGroup.of j)) from
    h n i.2 j.2
  intro k hi hj
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_trichotomy i.1 j.1 with hij | hij | hji
    · by_cases hkj : k = j.1
      · have hki : k ≠ i.1 := by omega
        rw [freeTowerGen_succ_ne i hki, freeTowerGen_succ_eq j hkj]
        have hfin : finGen n k = FreeGroup.of j := by
          simp only [finGen, show k < n by omega, ↓reduceDIte]
          exact congrArg FreeGroup.of (Fin.ext hkj)
        have hinj : i.1 < k := by omega
        have haut := SemidirectProduct.inl_aut
          (φ := freeTowerDelta (freeTower n k))
          (Multiplicative.ofAdd (1 : ℤ)) (freeTowerGen n i k)
        have hact : freeTowerStep n k ((freeTower n k).act (FreeGroup.of j) (freeTowerGen n i k)) *
            (freeTowerStep n k (freeTowerGen n i k))⁻¹ =
            (freeTower n (k + 1)).incl
              (_root_.NonabelianExteriorSquare.wedge (FreeGroup.of j) (FreeGroup.of i)) := by
          rw [← map_inv (freeTowerStep n k), ← map_mul (freeTowerStep n k),
            freeTower_act_gen_mul_inv (FreeGroup.of j) i hinj, freeTowerStep_incl]
        have hinv : ⁅freeTowerStep n k (freeTowerGen n i k),
              (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) :
                FreeTowerSuccGrp (freeTower n k))⁆⁻¹ =
            (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) :
                FreeTowerSuccGrp (freeTower n k)) *
              freeTowerStep n k (freeTowerGen n i k) *
              (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) :
                FreeTowerSuccGrp (freeTower n k))⁻¹ *
              (freeTowerStep n k (freeTowerGen n i k))⁻¹ := by
          rw [commutatorElement_def]; group
        simp only [freeTowerStep] at haut hinv hact
        rw [← map_inv SemidirectProduct.inr, ← haut] at hinv
        simp only [freeTowerDelta, zpowersHom_apply, toAdd_ofAdd, zpow_one, hfin] at hinv
        have hcomp : ⁅freeTowerStep n k (freeTowerGen n i k),
              (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) :
                FreeTowerSuccGrp (freeTower n k))⁆ =
            ((freeTower n (k + 1)).incl
              (_root_.NonabelianExteriorSquare.wedge (FreeGroup.of j) (FreeGroup.of i)))⁻¹ := by
          dsimp only [freeTowerSucc]
          rw [← inv_inj, inv_inv]
          exact hinv.trans hact
        rw [hcomp, ← map_inv (freeTower n (k + 1)).incl, _root_.NonabelianExteriorSquare.inv_wedge]
      · have hki : k ≠ i.1 := by omega
        rw [freeTowerGen_succ_ne i hki, freeTowerGen_succ_ne j hkj,
          ← map_commutatorElement (freeTowerStep n k), ih (by omega) (by omega),
          freeTowerStep_incl]
    · have hij' : i = j := Fin.ext hij
      subst hij'
      simp
    · by_cases hki : k = i.1
      · have hkj : k ≠ j.1 := by omega
        rw [← commutatorElement_inv (freeTowerGen n j (k + 1)) (freeTowerGen n i (k + 1)),
          freeTowerGen_succ_ne j hkj, freeTowerGen_succ_eq i hki]
        have hfin : finGen n k = FreeGroup.of i := by
          simp only [finGen, show k < n by omega, ↓reduceDIte]
          exact congrArg FreeGroup.of (Fin.ext hki)
        have hjnk : j.1 < k := by omega
        have haut := SemidirectProduct.inl_aut
          (φ := freeTowerDelta (freeTower n k))
          (Multiplicative.ofAdd (1 : ℤ)) (freeTowerGen n j k)
        have hact : freeTowerStep n k ((freeTower n k).act (FreeGroup.of i) (freeTowerGen n j k)) *
            (freeTowerStep n k (freeTowerGen n j k))⁻¹ =
            (freeTower n (k + 1)).incl
              (_root_.NonabelianExteriorSquare.wedge (FreeGroup.of i) (FreeGroup.of j)) := by
          rw [← map_inv (freeTowerStep n k), ← map_mul (freeTowerStep n k),
            freeTower_act_gen_mul_inv (FreeGroup.of i) j hjnk, freeTowerStep_incl]
        have hinv : ⁅freeTowerStep n k (freeTowerGen n j k),
              (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) :
                FreeTowerSuccGrp (freeTower n k))⁆⁻¹ =
            (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) :
                FreeTowerSuccGrp (freeTower n k)) *
              freeTowerStep n k (freeTowerGen n j k) *
              (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) :
                FreeTowerSuccGrp (freeTower n k))⁻¹ *
              (freeTowerStep n k (freeTowerGen n j k))⁻¹ := by
          rw [commutatorElement_def]; group
        simp only [freeTowerStep] at haut hinv
        rw [← map_inv SemidirectProduct.inr, ← haut] at hinv
        simp only [freeTowerDelta, zpowersHom_apply, toAdd_ofAdd, zpow_one, hfin] at hinv
        exact hinv.trans hact
      · have hkj : k ≠ j.1 := by omega
        rw [freeTowerGen_succ_ne i hki, freeTowerGen_succ_ne j hkj,
          ← map_commutatorElement (freeTowerStep n k), ih (by omega) (by omega),
          freeTowerStep_incl]

private lemma freeGroup_fin_commutatorHom_injective (n : ℕ) :
    Function.Injective
      (_root_.NonabelianExteriorSquare.commutatorHom (G := FreeGroup (Fin n))) := by
  let F := FreeGroup (Fin n)
  let T := freeTower n n
  let φ : F →* T.grp := FreeGroup.lift (fun i ↦ freeTowerGen n i n)
  have hφ_conj : ∀ (g : F) (t : _root_.NonabelianExteriorSquare F),
      φ g * T.incl t * (φ g)⁻¹ = T.incl (g • t) := by
    let P : Subgroup F :=
      { carrier := {g | ∀ t, φ g * T.incl t * (φ g)⁻¹ = T.incl (g • t)}
        one_mem' := fun t ↦ by simp
        mul_mem' := fun {g₁ g₂} hg₁ hg₂ t ↦ by
          change φ (g₁ * g₂) * T.incl t * (φ (g₁ * g₂))⁻¹ = T.incl ((g₁ * g₂) • t)
          rw [map_mul, mul_inv_rev]
          calc φ g₁ * φ g₂ * T.incl t * ((φ g₂)⁻¹ * (φ g₁)⁻¹)
              = φ g₁ * (φ g₂ * T.incl t * (φ g₂)⁻¹) * (φ g₁)⁻¹ := by group
            _ = φ g₁ * T.incl (g₂ • t) * (φ g₁)⁻¹ := by rw [hg₂]
            _ = T.incl ((g₁ * g₂) • t) := by rw [hg₁, mul_smul]
        inv_mem' := fun {g} hg t ↦ by
          change φ g⁻¹ * T.incl t * (φ g⁻¹)⁻¹ = T.incl (g⁻¹ • t)
          have h := hg (g⁻¹ • t)
          rw [← mul_smul, mul_inv_cancel, one_smul] at h
          rw [map_inv, inv_inv, ← h]; group }
    have htop : P = ⊤ := by
      rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩ t
      change FreeGroup.lift (fun j ↦ freeTowerGen n j n) (FreeGroup.of i) * T.incl t *
          ((FreeGroup.lift (fun j ↦ freeTowerGen n j n) (FreeGroup.of i)))⁻¹ =
        T.incl (FreeGroup.of i • t)
      rw [FreeGroup.lift_apply_of]
      exact freeTowerGen_conj_incl i i.2 t
    exact fun g t ↦ (htop ▸ Subgroup.mem_top g : g ∈ P) t
  have hφ_conj_inv : ∀ (g : F) (t : _root_.NonabelianExteriorSquare F),
      (φ g)⁻¹ * T.incl t * φ g = T.incl (g⁻¹ • t) := fun g t ↦ by
    simpa [map_inv, inv_inv] using hφ_conj g⁻¹ t
  have hcomm_eq : ∀ u v : F, φ ⁅u, v⁆ = T.incl (_root_.NonabelianExteriorSquare.wedge u v) := by
    have hgen : ∀ (u : F) (j : Fin n),
        φ ⁅u, FreeGroup.of j⁆ =
          T.incl (_root_.NonabelianExteriorSquare.wedge u (FreeGroup.of j)) := by
      intro u j
      let Q : Subgroup F :=
        { carrier := {u | φ ⁅u, FreeGroup.of j⁆ =
            T.incl (_root_.NonabelianExteriorSquare.wedge u (FreeGroup.of j))}
          one_mem' := by simp
          mul_mem' := fun {u₁ u₂} hu₁ hu₂ ↦ by
            change φ ⁅u₁ * u₂, FreeGroup.of j⁆ =
              T.incl (_root_.NonabelianExteriorSquare.wedge (u₁ * u₂) (FreeGroup.of j))
            have hdecomp : ⁅u₁ * u₂, FreeGroup.of j⁆ =
                (u₁ * ⁅u₂, FreeGroup.of j⁆ * u₁⁻¹) * ⁅u₁, FreeGroup.of j⁆ := by
              simp only [commutatorElement_def]; group
            rw [hdecomp, map_mul, map_mul, map_mul, map_inv, hu₂, hu₁, hφ_conj, ← map_mul T.incl,
              ← wedge_mul_left_smul']
          inv_mem' := fun {u} hu ↦ by
            change φ ⁅u⁻¹, FreeGroup.of j⁆ =
              T.incl (_root_.NonabelianExteriorSquare.wedge u⁻¹ (FreeGroup.of j))
            have hdecomp : ⁅u⁻¹, FreeGroup.of j⁆ = u⁻¹ * ⁅u, FreeGroup.of j⁆⁻¹ * u := by
              simp only [commutatorElement_def]; group
            rw [hdecomp, map_mul, map_mul, map_inv, map_inv, hu, ← map_inv T.incl,
              hφ_conj_inv, _root_.NonabelianExteriorSquare.wedge_inv_left, smul_inv',
              smul_wedge, inv_inv, show u⁻¹ * u * u = u by group] }
      have htop : Q = ⊤ := by
        rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        change φ ⁅FreeGroup.of i, FreeGroup.of j⁆ =
          T.incl (_root_.NonabelianExteriorSquare.wedge (FreeGroup.of i) (FreeGroup.of j))
        dsimp only [φ]
        rw [map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
        exact commutatorElement_freeTowerGen i j
      exact (htop ▸ Subgroup.mem_top u : u ∈ Q)
    intro u v
    let R : Subgroup F :=
      { carrier := {v | φ ⁅u, v⁆ = T.incl (_root_.NonabelianExteriorSquare.wedge u v)}
        one_mem' := by simp
        mul_mem' := fun {v₁ v₂} hv₁ hv₂ ↦ by
          change φ ⁅u, v₁ * v₂⁆ = T.incl (_root_.NonabelianExteriorSquare.wedge u (v₁ * v₂))
          have hdecomp : ⁅u, v₁ * v₂⁆ = ⁅u, v₁⁆ * (v₁ * ⁅u, v₂⁆ * v₁⁻¹) := by
            simp only [commutatorElement_def]; group
          rw [hdecomp, map_mul, map_mul, map_mul, map_inv, hv₁, hv₂, hφ_conj, ← map_mul T.incl,
            ← wedge_mul_right_smul']
        inv_mem' := fun {v} hv ↦ by
          change φ ⁅u, v⁻¹⁆ = T.incl (_root_.NonabelianExteriorSquare.wedge u v⁻¹)
          have hdecomp : ⁅u, v⁻¹⁆ = v⁻¹ * ⁅u, v⁆⁻¹ * v := by
            simp only [commutatorElement_def]; group
          rw [hdecomp, map_mul, map_mul, map_inv, map_inv, hv, ← map_inv T.incl,
            hφ_conj_inv, _root_.NonabelianExteriorSquare.wedge_inv_right, smul_inv',
            smul_wedge, inv_inv, show v⁻¹ * v * v = v by group] }
    have htop : R = ⊤ := by
      rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      exact hgen u j
    exact (htop ▸ Subgroup.mem_top v : v ∈ R)
  have hcomm_mem : ∀ c ∈ _root_.commutator F, φ c ∈ T.incl.range := fun c hc ↦ by
    refine T.proj_ker_le le_rfl (MonoidHom.mem_ker.mpr ?_)
    change (T.proj.comp φ) c = 1
    exact MonoidHom.mem_ker.mp ((Group.Abelianization.commutator_le_ker (T.proj.comp φ)) hc)
  let eIncl : _root_.NonabelianExteriorSquare F ≃* T.incl.range :=
    MulEquiv.ofBijective T.incl.rangeRestrict
      ⟨fun _ _ h ↦ T.incl_inj (congrArg Subtype.val h), fun ⟨_, t, rfl⟩ ↦ ⟨t, rfl⟩⟩
  let ψ : _root_.commutator F →* _root_.NonabelianExteriorSquare F :=
    eIncl.symm.toMonoidHom.comp
      ((φ.domRestrict (_root_.commutator F)).codRestrict T.incl.range
        fun c ↦ hcomm_mem c.1 c.2)
  have hψ_incl : ∀ c : _root_.commutator F, T.incl (ψ c) = φ c.1 := fun c ↦
    congrArg Subtype.val (eIncl.apply_symm_apply ⟨φ c.1, hcomm_mem c.1 c.2⟩)
  let bdySub : _root_.NonabelianExteriorSquare F →* _root_.commutator F :=
    _root_.NonabelianExteriorSquare.commutatorHom.codRestrict (_root_.commutator F) fun t ↦
      _root_.NonabelianExteriorSquare.range_commutatorHom (G := F) ▸ ⟨t, rfl⟩
  have hleft_inv : ψ.comp bdySub = MonoidHom.id (_root_.NonabelianExteriorSquare F) := by
    refine _root_.NonabelianExteriorSquare.hom_ext fun u v ↦ T.incl_inj ?_
    change T.incl (ψ (bdySub (_root_.NonabelianExteriorSquare.wedge u v))) =
      T.incl (_root_.NonabelianExteriorSquare.wedge u v)
    rw [hψ_incl]
    change φ (_root_.NonabelianExteriorSquare.commutatorHom
      (_root_.NonabelianExteriorSquare.wedge u v)) = _
    rw [_root_.NonabelianExteriorSquare.commutatorHom_wedge]
    exact hcomm_eq u v
  exact fun t₁ t₂ h ↦ by
    have hb : bdySub t₁ = bdySub t₂ := Subtype.ext h
    have hcomp := DFunLike.congr_fun hleft_inv
    simpa [MonoidHom.comp_apply] using (hcomp t₁).symm.trans ((congrArg ψ hb).trans (hcomp t₂))

private lemma lift_mk_eq_self_of_subset {α : Type*} [DecidableEq α] (S : Finset α)
    (e : S ≃ Fin S.card) (L : List (α × Bool)) (hL : ∀ p ∈ L, p.1 ∈ S) :
    let r : FreeGroup α →* FreeGroup (Fin S.card) :=
      FreeGroup.lift fun a ↦ if ha : a ∈ S then FreeGroup.of (e ⟨a, ha⟩) else 1
    let ι : FreeGroup (Fin S.card) →* FreeGroup α :=
      FreeGroup.lift fun k ↦ FreeGroup.of (e.symm k).1
    ι (r (FreeGroup.mk L)) = FreeGroup.mk L := by
  intro r ι
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨a, b⟩
    have ha : a ∈ S := hL (a, b) (by simp)
    have hL' : ∀ q ∈ L, q.1 ∈ S := fun q hq ↦ hL q (by simp [hq])
    have hstep : FreeGroup.mk ((a, b) :: L) =
        (Bool.recOn b (FreeGroup.of a)⁻¹ (FreeGroup.of a)) * FreeGroup.mk L := by
      cases b <;> rfl
    rw [hstep, map_mul, map_mul, ih hL']
    congr 1
    cases b <;> simp [r, ι, ha]

/-- For every type `α`, the commutator homomorphism `NonabelianExteriorSquare (FreeGroup α) →*
FreeGroup α` is injective. -/
theorem freeGroup_commutatorHom_injective {α : Type*} :
    Function.Injective (_root_.NonabelianExteriorSquare.commutatorHom (G := FreeGroup α)) := by
  classical
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro t ht
  rw [MonoidHom.mem_ker] at ht
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective _ t
  let L := z.out
  have hz_eq : FreeGroup.mk L = z := Quot.out_eq z
  let atomsOf (w : FreeGroup α) : Finset α := (w.out.map Prod.fst).toFinset
  let S : Finset α := L.foldr (fun p acc ↦ atomsOf p.1.1 ∪ atomsOf p.1.2 ∪ acc) ∅
  have hmem_fold : ∀ {L' : List ((FreeGroup α × FreeGroup α) × Bool)} {p}, p ∈ L' →
      atomsOf p.1.1 ∪ atomsOf p.1.2 ⊆
        L'.foldr (fun q acc ↦ atomsOf q.1.1 ∪ atomsOf q.1.2 ∪ acc) ∅ := by
    intro L' p hp
    induction L' with
    | nil => cases hp
    | cons q L'' ih =>
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact Finset.subset_union_left
      · exact (ih hp').trans Finset.subset_union_right
  let e : S ≃ Fin S.card := Finset.equivFin S
  let r : FreeGroup α →* FreeGroup (Fin S.card) :=
    FreeGroup.lift fun a ↦ if ha : a ∈ S then FreeGroup.of (e ⟨a, ha⟩) else 1
  let ι : FreeGroup (Fin S.card) →* FreeGroup α :=
    FreeGroup.lift fun k ↦ FreeGroup.of (e.symm k).1
  have hcomp : ∀ p ∈ L, ι (r p.1.1) = p.1.1 ∧ ι (r p.1.2) = p.1.2 := fun p hp ↦ by
    have hsub := hmem_fold hp
    refine ⟨?_, ?_⟩
    · rw [← Quot.out_eq p.1.1]
      exact lift_mk_eq_self_of_subset S e p.1.1.out fun x hx ↦ hsub <|
        Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
    · rw [← Quot.out_eq p.1.2]
      exact lift_mk_eq_self_of_subset S e p.1.2.out fun x hx ↦ hsub <|
        Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
  have ht_eq_list : ∀ L' : List ((FreeGroup α × FreeGroup α) × Bool),
      (∀ p ∈ L', ι (r p.1.1) = p.1.1 ∧ ι (r p.1.2) = p.1.2) →
      _root_.NonabelianExteriorSquare.map ι
          (_root_.NonabelianExteriorSquare.map r
            (_root_.NonabelianExteriorSquare.mkHom (FreeGroup.mk L'))) =
        _root_.NonabelianExteriorSquare.mkHom (FreeGroup.mk L') := by
    intro L' hL'
    induction L' with
    | nil =>
      change _root_.NonabelianExteriorSquare.map ι
          (_root_.NonabelianExteriorSquare.map r (_root_.NonabelianExteriorSquare.mkHom 1)) =
        _root_.NonabelianExteriorSquare.mkHom 1
      simp only [map_one]
    | cons p L'' ih =>
      rcases p with ⟨⟨u, v⟩, b⟩
      have hstep : _root_.NonabelianExteriorSquare.mkHom (FreeGroup.mk (((u, v), b) :: L'')) =
          (Bool.recOn b (_root_.NonabelianExteriorSquare.wedge u v)⁻¹
            (_root_.NonabelianExteriorSquare.wedge u v)) *
            _root_.NonabelianExteriorSquare.mkHom (FreeGroup.mk L'') := by
        cases b <;> rfl
      have hcomp_p := hL' ((u, v), b) (by simp)
      have hih := ih (fun q hq ↦ hL' q (by simp [hq]))
      rw [hstep, map_mul, map_mul, hih]
      congr 1
      cases b <;> simp [hcomp_p.1, hcomp_p.2]
  let t₀ := _root_.NonabelianExteriorSquare.mkHom (FreeGroup.mk L)
  have ht_eq : _root_.NonabelianExteriorSquare.map ι (_root_.NonabelianExteriorSquare.map r t₀) =
      t₀ := ht_eq_list L hcomp
  have ht₀ : _root_.NonabelianExteriorSquare.commutatorHom t₀ = 1 := by
    change _root_.NonabelianExteriorSquare.commutatorHom
      (_root_.NonabelianExteriorSquare.mkHom z) = 1 at ht
    dsimp only [t₀]
    rw [hz_eq]
    exact ht
  have hr_comm : _root_.NonabelianExteriorSquare.commutatorHom
      (_root_.NonabelianExteriorSquare.map r t₀) = 1 := by
    have hcm := DFunLike.congr_fun
      (_root_.NonabelianExteriorSquare.map_comp_commutatorHom r) t₀
    change r (_root_.NonabelianExteriorSquare.commutatorHom t₀) =
      _root_.NonabelianExteriorSquare.commutatorHom
        (_root_.NonabelianExteriorSquare.map r t₀) at hcm
    rw [← hcm, ht₀, map_one]
  have hr_one : _root_.NonabelianExteriorSquare.map r t₀ = 1 :=
    freeGroup_fin_commutatorHom_injective S.card (hr_comm.trans (map_one _).symm)
  have ht₀_one : t₀ = 1 := by
    rw [← ht_eq, hr_one, map_one]
  change QuotientGroup.mk' (nonabelianExteriorRelSubgroup (FreeGroup α)) z ∈ ⊥
  change QuotientGroup.mk' (nonabelianExteriorRelSubgroup (FreeGroup α)) z = 1
  rw [← hz_eq]
  exact ht₀_one

/-- Canonical isomorphism $F \wedge F \simeq_* [F, F]$ for any free group
$F = \mathrm{FreeGroup}\ \alpha$. -/
noncomputable def freeGroupExteriorMulEquivCommutator {α : Type*} :
    _root_.NonabelianExteriorSquare (FreeGroup α) ≃* _root_.commutator (FreeGroup α) :=
  MulEquiv.ofBijective
    ((_root_.NonabelianExteriorSquare.commutatorHom (G := FreeGroup α)).codRestrict
      (_root_.commutator (FreeGroup α))
      fun t ↦ _root_.NonabelianExteriorSquare.range_commutatorHom (G := FreeGroup α) ▸ ⟨t, rfl⟩)
    ⟨fun _ _ h ↦ freeGroup_commutatorHom_injective (congrArg Subtype.val h),
     fun ⟨c, hc⟩ ↦ by
       obtain ⟨t, rfl⟩ :=
         _root_.NonabelianExteriorSquare.range_commutatorHom (G := FreeGroup α) ▸ hc
       exact ⟨t, rfl⟩⟩

@[simp]
theorem freeGroupExteriorMulEquivCommutator_wedge {α : Type*} (u v : FreeGroup α) :
    (freeGroupExteriorMulEquivCommutator
      (_root_.NonabelianExteriorSquare.wedge u v) : FreeGroup α) = ⁅u, v⁆ :=
  _root_.NonabelianExteriorSquare.commutatorHom_wedge u v

@[simp]
theorem freeGroupExteriorMulEquivCommutator_symm_commutator {α : Type*} (u v : FreeGroup α) :
    freeGroupExteriorMulEquivCommutator.symm
      ⟨⁅u, v⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v)⟩ =
      _root_.NonabelianExteriorSquare.wedge u v :=
  freeGroupExteriorMulEquivCommutator.symm_apply_eq.mpr (Subtype.ext (by simp))

private lemma commutatorElement_mul_right_center {K : Type*} [Group K] {z : K}
    (hz : z ∈ Subgroup.center K) (x y : K) : ⁅x, y * z⁆ = ⁅x, y⁆ := by
  have hz' : z * x⁻¹ = x⁻¹ * z := (Subgroup.mem_center_iff.mp hz x⁻¹).symm
  simp only [commutatorElement_def, mul_inv_rev]
  calc x * (y * z) * x⁻¹ * (z⁻¹ * y⁻¹)
      = x * y * (z * x⁻¹) * z⁻¹ * y⁻¹ := by group
    _ = x * y * (x⁻¹ * z) * z⁻¹ * y⁻¹ := by rw [hz']
    _ = x * y * x⁻¹ * y⁻¹ := by group

private lemma commutatorElement_mul_left_center {K : Type*} [Group K] {z : K}
    (hz : z ∈ Subgroup.center K) (x y : K) : ⁅x * z, y⁆ = ⁅x, y⁆ := by
  rw [← commutatorElement_inv y (x * z), commutatorElement_mul_right_center hz y x,
    commutatorElement_inv]

private lemma centralCover_mk_commutator_eq_of_map_eq {F G : Type*} [Group F] [Group G]
    (π : F →* G) {a₁ a₂ b₁ b₂ : F} (ha : π a₁ = π a₂) (hb : π b₁ = π b₂) :
    MonoidHom.CentralCover.mk π
        ⟨⁅a₁, b₁⁆,
          Subgroup.commutator_mem_commutator (Subgroup.mem_top a₁) (Subgroup.mem_top b₁)⟩ =
      MonoidHom.CentralCover.mk π
        ⟨⁅a₂, b₂⁆,
          Subgroup.commutator_mem_commutator (Subgroup.mem_top a₂) (Subgroup.mem_top b₂)⟩ := by
  let N := ⁅(⊤ : Subgroup F), π.ker⁆
  have : N.Normal := Subgroup.commutator_normal ⊤ π.ker
  let q : F →* F ⧸ N := QuotientGroup.mk' N
  have hker_cent : ∀ r ∈ π.ker, q r ∈ Subgroup.center (F ⧸ N) := fun r hr ↦ by
    refine Subgroup.mem_center_iff.mpr fun x ↦ ?_
    obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective N x
    exact QuotientGroup.commute_mk_iff.mpr
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top f) hr)
  have hqa : q a₁ = q a₂ * q (a₂⁻¹ * a₁) := by rw [← map_mul]; simp
  have hqb : q b₁ = q b₂ * q (b₂⁻¹ * b₁) := by rw [← map_mul]; simp
  have hcomm : q ⁅a₁, b₁⁆ = q ⁅a₂, b₂⁆ := by
    rw [map_commutatorElement, map_commutatorElement, hqa, hqb,
      commutatorElement_mul_left_center (hker_cent _ (by simp [ha])),
      commutatorElement_mul_right_center (hker_cent _ (by simp [hb]))]
  have hmem : ⁅a₁, b₁⁆⁻¹ * ⁅a₂, b₂⁆ ∈ N := by
    have hqeq : (QuotientGroup.mk ⁅a₁, b₁⁆ : F ⧸ N) = QuotientGroup.mk ⁅a₂, b₂⁆ := hcomm
    exact QuotientGroup.eq.mp hqeq
  exact (MonoidHom.CentralCover.mk_eq_mk_iff π).mpr hmem

private noncomputable def canonicalExteriorToCentralCover {α G : Type*} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) :
    _root_.NonabelianExteriorSquare G →* π.CentralCover := by
  classical
  let s : G → FreeGroup α := Function.surjInv hπ
  have hs (g : G) : π (s g) = g := Function.surjInv_eq hπ g
  let f : G → G → π.CentralCover := fun g h ↦
    MonoidHom.CentralCover.mk π
      ⟨⁅s g, s h⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩
  have hf_alt : _root_.IsCrossedAlternating f := by
    refine ⟨fun g₁ g₂ h ↦ ?_, fun g h₁ h₂ ↦ ?_, fun g ↦ by simp [f]⟩
    · have h1 := centralCover_mk_commutator_eq_of_map_eq π (a₁ := s (g₁ * g₂))
        (a₂ := s g₁ * s g₂) (b₁ := s h) (b₂ := s h) (by simp [hs]) rfl
      have h2 := centralCover_mk_commutator_eq_of_map_eq π (a₁ := s (g₁ * g₂ * g₁⁻¹))
        (a₂ := s g₁ * s g₂ * (s g₁)⁻¹) (b₁ := s (g₁ * h * g₁⁻¹))
        (b₂ := s g₁ * s h * (s g₁)⁻¹) (by simp [hs]) (by simp [hs])
      have hmul : ⁅s g₁ * s g₂, s h⁆ =
          ⁅s g₁ * s g₂ * (s g₁)⁻¹, s g₁ * s h * (s g₁)⁻¹⁆ * ⁅s g₁, s h⁆ := by
        simp only [commutatorElement_def]; group
      dsimp only [f]
      rw [h1, h2, ← map_mul]
      exact congrArg (MonoidHom.CentralCover.mk π) (Subtype.ext hmul)
    · have h1 := centralCover_mk_commutator_eq_of_map_eq π (a₁ := s g) (a₂ := s g)
        (b₁ := s (h₁ * h₂)) (b₂ := s h₁ * s h₂) rfl (by simp [hs])
      have h2 := centralCover_mk_commutator_eq_of_map_eq π (a₁ := s (h₁ * g * h₁⁻¹))
        (a₂ := s h₁ * s g * (s h₁)⁻¹) (b₁ := s (h₁ * h₂ * h₁⁻¹))
        (b₂ := s h₁ * s h₂ * (s h₁)⁻¹) (by simp [hs]) (by simp [hs])
      have hmul : ⁅s g, s h₁ * s h₂⁆ =
          ⁅s g, s h₁⁆ * ⁅s h₁ * s g * (s h₁)⁻¹, s h₁ * s h₂ * (s h₁)⁻¹⁆ := by
        simp only [commutatorElement_def]; group
      dsimp only [f]
      rw [h1, h2, ← map_mul]
      exact congrArg (MonoidHom.CentralCover.mk π) (Subtype.ext hmul)
  exact _root_.NonabelianExteriorSquare.lift f hf_alt

private lemma canonicalExteriorToCentralCover_wedge {α G : Type*} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) {a b : FreeGroup α} :
    canonicalExteriorToCentralCover π hπ
        (_root_.NonabelianExteriorSquare.wedge (π a) (π b)) =
      MonoidHom.CentralCover.mk π
        ⟨⁅a, b⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)⟩ :=
  (_root_.NonabelianExteriorSquare.lift_wedge _ _ (π a) (π b)).trans
    (centralCover_mk_commutator_eq_of_map_eq π
      (Function.surjInv_eq hπ (π a)) (Function.surjInv_eq hπ (π b)))

/-- **Miller's central cover theorem** for `_root_.NonabelianExteriorSquare G`: for any free
presentation $\pi : \mathrm{FreeGroup}\ \alpha \twoheadrightarrow G$, $G \wedge G$ is canonically
isomorphic to `[F, F] / [F, R]`. -/
noncomputable def canonicalExteriorMulEquivCentralCover {α G : Type*} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) :
    _root_.NonabelianExteriorSquare G ≃* π.CentralCover := by
  let toCover := canonicalExteriorToCentralCover π hπ
  let mapPi : _root_.NonabelianExteriorSquare (FreeGroup α) →* _root_.NonabelianExteriorSquare G :=
    _root_.NonabelianExteriorSquare.map π
  let preFromComm : _root_.commutator (FreeGroup α) →* _root_.NonabelianExteriorSquare G :=
    mapPi.comp freeGroupExteriorMulEquivCommutator.symm.toMonoidHom
  have hker_le : (⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆).subgroupOf
      (_root_.commutator (FreeGroup α)) ≤ preFromComm.ker := by
    intro ⟨c, hc⟩ hcm
    rw [MonoidHom.mem_ker]
    change preFromComm ⟨c, hc⟩ = 1
    have hc_mem : c ∈ ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆ := hcm
    let P : Subgroup (FreeGroup α) :=
      { carrier := {x | ∃ hx : x ∈ _root_.commutator (FreeGroup α), preFromComm ⟨x, hx⟩ = 1}
        one_mem' := ⟨Subgroup.one_mem _, by change preFromComm 1 = 1; rw [map_one]⟩
        mul_mem' := fun {x₁ x₂} ⟨hx₁, h1⟩ ⟨hx₂, h2⟩ ↦
          ⟨Subgroup.mul_mem _ hx₁ hx₂, by
            change preFromComm (⟨x₁, hx₁⟩ * ⟨x₂, hx₂⟩) = 1
            rw [map_mul, h1, h2, mul_one]⟩
        inv_mem' := fun {x} ⟨hx, h1⟩ ↦
          ⟨Subgroup.inv_mem _ hx, by
            change preFromComm ⟨x, hx⟩⁻¹ = 1
            rw [map_inv, h1, inv_one]⟩ }
    have hle : ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆ ≤ P := by
      rw [Subgroup.commutator_def, Subgroup.closure_le]
      rintro _ ⟨u, -, r, hr, rfl⟩
      refine ⟨Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top r), ?_⟩
      dsimp only [preFromComm, mapPi]
      simp [freeGroupExteriorMulEquivCommutator_symm_commutator, MonoidHom.mem_ker.mp hr]
    exact (hle hc_mem).2
  let fromCover : π.CentralCover →* _root_.NonabelianExteriorSquare G :=
    MonoidHom.CentralCover.desc preFromComm hker_le
  have hleft : fromCover.comp toCover = MonoidHom.id _ := by
    refine _root_.NonabelianExteriorSquare.hom_ext fun g₁ g₂ ↦ ?_
    obtain ⟨a, rfl⟩ := hπ g₁
    obtain ⟨b, rfl⟩ := hπ g₂
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toCover,
      canonicalExteriorToCentralCover_wedge, fromCover, MonoidHom.CentralCover.desc_mk,
      preFromComm, MulEquiv.coe_toMonoidHom, freeGroupExteriorMulEquivCommutator_symm_commutator,
      mapPi, _root_.NonabelianExteriorSquare.map_wedge]
  have hright : toCover.comp fromCover = MonoidHom.id _ := by
    refine MonoidHom.CentralCover.hom_ext π ?_
    rw [MonoidHom.id_comp]
    have hsub : (toCover.comp fromCover).comp (MonoidHom.CentralCover.mk π) =
        MonoidHom.CentralCover.mk π ↔
        ((toCover.comp fromCover).comp (MonoidHom.CentralCover.mk π)).comp
          freeGroupExteriorMulEquivCommutator.toMonoidHom =
          (MonoidHom.CentralCover.mk π).comp
            freeGroupExteriorMulEquivCommutator.toMonoidHom := by
      constructor
      · intro h; rw [h]
      · intro h
        ext ⟨c, hc⟩
        obtain ⟨t, ht⟩ := freeGroupExteriorMulEquivCommutator.surjective ⟨c, hc⟩
        simpa [← ht] using DFunLike.congr_fun h t
    rw [hsub]
    refine _root_.NonabelianExteriorSquare.hom_ext fun u v ↦ ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have hcomm_uv : freeGroupExteriorMulEquivCommutator
        (_root_.NonabelianExteriorSquare.wedge u v) =
        ⟨⁅u, v⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v)⟩ :=
      Subtype.ext (freeGroupExteriorMulEquivCommutator_wedge u v)
    rw [hcomm_uv]
    change toCover (fromCover (MonoidHom.CentralCover.mk π ⟨⁅u, v⁆, _⟩)) =
      MonoidHom.CentralCover.mk π ⟨⁅u, v⁆, _⟩
    simp only [fromCover, MonoidHom.CentralCover.desc_mk, preFromComm, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, freeGroupExteriorMulEquivCommutator_symm_commutator, mapPi,
      _root_.NonabelianExteriorSquare.map_wedge, toCover,
      canonicalExteriorToCentralCover_wedge]
  exact
    { toFun := toCover
      invFun := fromCover
      map_mul' := map_mul toCover
      left_inv := DFunLike.congr_fun hleft
      right_inv := DFunLike.congr_fun hright }

@[simp]
theorem canonicalExteriorMulEquivCentralCover_wedge {α G : Type*} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) {a b : FreeGroup α} :
    canonicalExteriorMulEquivCentralCover π hπ
        (_root_.NonabelianExteriorSquare.wedge (π a) (π b)) =
      MonoidHom.CentralCover.mk π
        ⟨⁅a, b⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)⟩ :=
  canonicalExteriorToCentralCover_wedge π hπ

@[simp]
theorem canonicalExteriorMulEquivCentralCover_symm_mk {α G : Type*} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) (a b : FreeGroup α) :
    (canonicalExteriorMulEquivCentralCover π hπ).symm
        (MonoidHom.CentralCover.mk π
          ⟨⁅a, b⁆,
            Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)⟩) =
      _root_.NonabelianExteriorSquare.wedge (π a) (π b) :=
  (canonicalExteriorMulEquivCentralCover π hπ).symm_apply_eq.mpr
    (canonicalExteriorMulEquivCentralCover_wedge π hπ).symm

/-- Compatibility of `canonicalExteriorMulEquivCentralCover` with `projection` and
`commutatorHom`. -/
@[simp]
theorem projection_canonicalExteriorMulEquivCentralCover {α G : Type*} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π)
    (x : _root_.NonabelianExteriorSquare G) :
    MonoidHom.CentralCover.projection π (canonicalExteriorMulEquivCentralCover π hπ x) =
      _root_.NonabelianExteriorSquare.commutatorHom x := by
  suffices hhom : (MonoidHom.CentralCover.projection π).comp
      (canonicalExteriorMulEquivCentralCover π hπ).toMonoidHom =
      _root_.NonabelianExteriorSquare.commutatorHom from DFunLike.congr_fun hhom x
  refine _root_.NonabelianExteriorSquare.hom_ext fun g₁ g₂ ↦ ?_
  obtain ⟨a, rfl⟩ := hπ g₁
  obtain ⟨b, rfl⟩ := hπ g₂
  simp

/-- **Miller's central cover theorem** for the paper's `NonabelianExteriorSquare G`: for any free
presentation $\pi : \mathrm{FreeGroup}\ \alpha \twoheadrightarrow G$, $G \wedge G$ is canonically
isomorphic to `[F, F] / [F, R]`. -/
noncomputable def exteriorMulEquivCentralCover {α G : Type*} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) :
    NonabelianExteriorSquare G ≃* π.CentralCover :=
  exteriorMulEquivCanonical.trans (canonicalExteriorMulEquivCentralCover π hπ)

end FreeGroupExterior

/-! ### 3. Equation `(eq:mu)`: Identification of $\mu(G) / \Delta(G)$ with $M(G)$ and $H_2$ -/

section SchurMultiplierIso

private lemma deltaSubgroup_le_muSubgroup (G : Type*) [Group G] :
    deltaSubgroup G ≤ muSubgroup G := by
  refine le_inf (deltaSubgroup_le_upsilonSubgroup) ?_
  rw [deltaSubgroup_def, Subgroup.closure_le]
  rintro _ ⟨g, rfl⟩
  change rhoHom (nuComm g g) = 1
  simp

private lemma rhoPrimeHom_eq_commHom_upsilonQuotDelta {G : Type*} [Group G]
    (u : upsilonSubgroup G) :
    (rhoPrimeHom u : G) =
      NonabelianExteriorSquare.commHom
        (upsilonQuotDeltaMulEquivExterior (QuotientGroup.mk u)) := by
  let Φ₁ : upsilonSubgroup G →* G :=
    (_root_.commutator G).subtype.comp rhoPrimeHom
  let Φ₂ : upsilonSubgroup G →* G :=
    NonabelianExteriorSquare.commHom.comp
      (upsilonQuotDeltaMulEquivExterior.toMonoidHom.comp
        (QuotientGroup.mk' ((deltaSubgroup G).subgroupOf (upsilonSubgroup G))))
  suffices hhom : Φ₁ = Φ₂ from DFunLike.congr_fun hhom u
  have hle : upsilonSubgroup G ≤ (Φ₁.eqLocus Φ₂).map (upsilonSubgroup G).subtype := by
    conv_lhs => rw [upsilonSubgroup_def]
    rw [Subgroup.closure_le]
    rintro _ ⟨g, h, rfl⟩
    refine ⟨⟨nuComm g h, nuComm_mem_upsilonSubgroup g h⟩, ?_, rfl⟩
    change Φ₁ ⟨nuComm g h, nuComm_mem_upsilonSubgroup g h⟩ =
      Φ₂ ⟨nuComm g h, nuComm_mem_upsilonSubgroup g h⟩
    simp [Φ₁, Φ₂]
  ext x
  obtain ⟨_, hx, hx_eq⟩ := hle x.2
  exact (Subtype.ext hx_eq : _ = x) ▸ hx

private noncomputable def muQuotDeltaMulEquivKerCommHom {G : Type*} [Group G] :
    (muSubgroup G ⧸ (deltaSubgroup G).subgroupOf (muSubgroup G)) ≃*
      (NonabelianExteriorSquare.commHom (G := G)).ker := by
  let f : muSubgroup G →* (NonabelianExteriorSquare.commHom (G := G)).ker :=
    { toFun := fun m ↦
        ⟨upsilonQuotDeltaMulEquivExterior (QuotientGroup.mk ⟨m.1, m.2.1⟩), by
          rw [MonoidHom.mem_ker, ← rhoPrimeHom_eq_commHom_upsilonQuotDelta]
          exact m.2.2⟩
      map_one' := Subtype.ext (by
        change upsilonQuotDeltaMulEquivExterior 1 = 1
        exact map_one _)
      map_mul' := fun m₁ m₂ ↦ Subtype.ext (by
        change upsilonQuotDeltaMulEquivExterior
            (QuotientGroup.mk (⟨m₁.1, m₁.2.1⟩ * ⟨m₂.1, m₂.2.1⟩)) =
          upsilonQuotDeltaMulEquivExterior (QuotientGroup.mk ⟨m₁.1, m₁.2.1⟩) *
            upsilonQuotDeltaMulEquivExterior (QuotientGroup.mk ⟨m₂.1, m₂.2.1⟩)
        rw [QuotientGroup.mk_mul, map_mul]) }
  have hker : f.ker = (deltaSubgroup G).subgroupOf (muSubgroup G) := by
    ext ⟨m, hm⟩
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change upsilonQuotDeltaMulEquivExterior (QuotientGroup.mk ⟨m, hm.1⟩) = 1 ↔ m ∈ deltaSubgroup G
    rw [upsilonQuotDeltaMulEquivExterior.map_eq_one_iff, QuotientGroup.eq_one_iff]
    rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (upsilonQuotDeltaMulEquivExterior.symm y)
    have hmu : u.1 ∈ muSubgroup G := by
      refine ⟨u.2, ?_⟩
      change rhoHom u.1 = 1
      change (rhoPrimeHom u : G) = 1
      rw [rhoPrimeHom_eq_commHom_upsilonQuotDelta, hu]
      simpa using hy
    refine ⟨⟨u.1, hmu⟩, Subtype.ext ?_⟩
    change upsilonQuotDeltaMulEquivExterior (QuotientGroup.mk u) = y
    rw [hu, MulEquiv.apply_symm_apply]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hsurj)

private def kerMulEquivOfCompat {A B G : Type*} [Group A] [Group B] [Group G]
    (e : A ≃* B) (p₁ : A →* G) (p₂ : B →* G) (hcomp : ∀ x, p₂ (e x) = p₁ x) :
    p₁.ker ≃* p₂.ker where
  toFun x := ⟨e x.1, by rw [MonoidHom.mem_ker, hcomp]; exact x.2⟩
  invFun y := ⟨e.symm y.1, by
    rw [MonoidHom.mem_ker, ← hcomp, MulEquiv.apply_symm_apply]; exact y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' _ _ := Subtype.ext (map_mul e _ _)

/-- **Equation `(eq:mu)` (Hopf form)**: for any free presentation
$\pi : \mathrm{FreeGroup}\ \alpha \twoheadrightarrow G$, the section $\mu(G)/\Delta(G)$ of $\nu(G)$
is canonically isomorphic to Hopf's quotient $(R \cap [F, F]) / [F, R]$. -/
noncomputable def muQuotDeltaMulEquivHopf {α G : Type*} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) :
    (muSubgroup G ⧸ (deltaSubgroup G).subgroupOf (muSubgroup G)) ≃*
      (↥(π.ker ⊓ _root_.commutator (FreeGroup α)) ⧸
        (⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆).subgroupOf
          (π.ker ⊓ _root_.commutator (FreeGroup α))) :=
  muQuotDeltaMulEquivKerCommHom.trans <|
    (kerMulEquivOfCompat exteriorMulEquivCanonical
      NonabelianExteriorSquare.commHom _root_.NonabelianExteriorSquare.commutatorHom
      canonical_commutatorHom_exteriorMulEquivCanonical).trans <|
    (kerMulEquivOfCompat (canonicalExteriorMulEquivCentralCover π hπ)
      _root_.NonabelianExteriorSquare.commutatorHom (MonoidHom.CentralCover.projection π)
      (projection_canonicalExteriorMulEquivCentralCover π hπ)).trans
      (MonoidHom.CentralCover.quotientEquivKerProjection π).symm

/-- **Equation `(eq:mu)` (Schur multiplier form)**: for any group $G$,
$\mu(G)/\Delta(G) \simeq_* \mathrm{Multiplicative}(M(G))$. -/
noncomputable def muQuotDeltaMulEquivSchurMultiplier (G : Type*) [Group G] :
    (muSubgroup G ⧸ (deltaSubgroup G).subgroupOf (muSubgroup G)) ≃*
      Multiplicative (Group.SchurMultiplier G) := by
  let π : FreeGroup G →* G := FreeGroup.lift id
  have hπ : Function.Surjective π := FreeGroup.lift_surjective_of_surjective Function.surjective_id
  let eHopf := muQuotDeltaMulEquivHopf π hπ
  let eSchur := (Group.SchurMultiplier.hopfFreeAddEquiv π hπ).symm
  refine eHopf.trans ?_
  exact
    { toFun := fun q ↦ Multiplicative.ofAdd (eSchur (Additive.ofMul q))
      invFun := fun x ↦ ((Group.SchurMultiplier.hopfFreeAddEquiv π hπ) x.toAdd).toMul
      left_inv := fun q ↦ by
        have h := eSchur.symm_apply_apply (Additive.ofMul q)
        exact Additive.ofMul.injective (by simp [eSchur])
      right_inv := fun x ↦ by
        have h := eSchur.apply_symm_apply x.toAdd
        exact Multiplicative.toAdd.injective (by simp [eSchur])
      map_mul' := fun q₁ q₂ ↦ by
        rw [ofMul_mul, map_add, ofAdd_add] }

/-- **Equation `(eq:mu)` (Second homology form)**: for any group $G : \mathrm{Type}$,
$\mu(G)/\Delta(G) \simeq_* \mathrm{Multiplicative}(H_2(G; \mathbb{Z}))$. -/
noncomputable def muQuotDeltaMulEquivH2 (G : Type) [Group G] :
    (muSubgroup G ⧸ (deltaSubgroup G).subgroupOf (muSubgroup G)) ≃*
      Multiplicative (groupHomology.H2 (Rep.trivial ℤ G ℤ)) := by
  let e1 := muQuotDeltaMulEquivSchurMultiplier G
  let e2 := Group.schurMultiplierAddEquivH2 G
  refine e1.trans ?_
  exact
    { toFun := fun x ↦ Multiplicative.ofAdd (e2 x.toAdd)
      invFun := fun y ↦ Multiplicative.ofAdd (e2.symm y.toAdd)
      left_inv := fun x ↦ Multiplicative.toAdd.injective (e2.symm_apply_apply x.toAdd)
      right_inv := fun y ↦ Multiplicative.toAdd.injective (e2.apply_symm_apply y.toAdd)
      map_mul' := fun x₁ x₂ ↦ by rw [toAdd_mul, map_add, ofAdd_add] }

end SchurMultiplierIso

end Papers.arxiv_2510_16178
