module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Maria P. Balmaceda, Dom Vito A.
   Briones, Joris Buloron, "Association Scheme on Triples from the Unitary Group",
   arXiv:2511.01604, https://arxiv.org/abs/2511.01604. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01604.HermitianForm
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Projective Hermitian Quadratic Cone, 2-Transitivity, and Center of $U(3, q^2)$

This module formalizes the projective Hermitian quadratic cone $\mathbb{P}C$ for the standard
three-dimensional Hermitian form $B$ of Witt index $1$, the $2$-transitive action of $U(3, q^2)$
on $\mathbb{P}C$, the identification of its kernel with the center $Z(U(3, q^2))$, and the
resulting faithful $2$-transitive action of $PGU(3, q^2)$ under standard Lean axioms:

1. **Projective Hermitian quadratic cone $\mathbb{P}C$ (`IsotropicCone F σ`)**:
   `isIsotropicLine σ p` holds when a projective line $p = [v] \in \mathbb{P}F^3$ satisfies
   $B(v, v) = 0$ (`isIsotropicLine_mk`). `IsotropicCone F σ` packages the subtype of isotropic
   lines with constructor `lineMk`, canonical points `ptU F σ` and `ptV F σ`, and lower bound
   `3 ≤ Nat.card (IsotropicCone F σ)` (`three_le_natCard_isotropicCone`).
2. **Action and $2$-transitivity of $U(3, q^2)$ on $\mathbb{P}C$**:
   `UnitaryGroup3 F σ` acts on `IsotropicCone F σ` via projective linear maps (`smul_lineMk`) and
   is $2$-transitive when $F$ is finite and $\sigma$ is a quadratic involution
   (`exists_unitary_smul_ptU_ptV`, `instIsMultiplyPretransitive_unitaryGroup3_isotropicCone`).
3. **Center, kernel, and faithful $2$-transitive action of $PGU(3, q^2)$**:
   `mem_center_unitaryGroup3_iff` shows $Z(U(3, q^2)) = \{\alpha I : \alpha \sigma(\alpha) = 1\}$,
   and `ker_toPermHom_unitaryGroup3_eq_center` identifies the kernel of the $U(3, q^2)$-action on
   $\mathbb{P}C$ with $Z(U(3, q^2))$ via `Matrix.exists_eq_scalar_of_forall_mulVec_eq_smul`.
   Consequently, `ProjectiveUnitaryGroup3 F σ` inherits a faithful $2$-transitive action on
   `IsotropicCone F σ` (`instFaithfulSMul_projectiveUnitaryGroup3_isotropicCone`,
   `instIsMultiplyPretransitive_projectiveUnitaryGroup3_isotropicCone`).

## Main declarations

* `isIsotropicLine`, `isIsotropicLine_mk`, `IsotropicCone`, `lineMk`, `ptU`, `ptV`, `ptU_ne_ptV`,
  `three_le_natCard_isotropicCone`: projective Hermitian quadratic cone $\mathbb{P}C$ and its
  canonical points $[u]$, $[v]$.
* `instMulAction_unitaryGroup3_isotropicCone`, `smul_lineMk`, `exists_unitary_smul_ptU_ptV`,
  `instIsMultiplyPretransitive_unitaryGroup3_isotropicCone`: action and $2$-transitivity of
  $U(3, q^2)$ on $\mathbb{P}C$.
* `mem_center_unitaryGroup3_iff`, `ker_toPermHom_unitaryGroup3_eq_center`, `projectiveToPermHom`,
  `projMk_smul`, `instFaithfulSMul_projectiveUnitaryGroup3_isotropicCone`,
  `instIsMultiplyPretransitive_projectiveUnitaryGroup3_isotropicCone`: center of $U(3, q^2)$,
  action kernel, and faithful $2$-transitive action of $PGU(3, q^2)$ on $\mathbb{P}C$.
-/

public section

namespace Papers.arxiv_2511_01604

open scoped LinearAlgebra.Projectivization Matrix

/-! ### 1. Projective Hermitian Quadratic Cone $\mathbb{P}C$ -/

section IsotropicCone

private lemma exists_ne_zero_add_map_eq_zero {F : Type*} [Field F] {σ : F →+* F}
    (hσ : Function.Involutive σ) (hne : σ ≠ RingHom.id F) :
    ∃ a : F, a ≠ 0 ∧ a + σ a = 0 := by
  obtain ⟨θ, hθ⟩ := RingHom.exists_notMem_eqLocusField hne
  refine ⟨θ - σ θ, sub_ne_zero.mpr fun h ↦ hθ (RingHom.mem_eqLocusField.mpr h.symm), ?_⟩
  rw [map_sub, hσ θ]
  ring

private lemma hermitianForm_add_smul_add_smul {F : Type*} [CommRing F] (σ : F →+* F)
    (a b : F) (x y : Fin 3 → F) :
    hermitianForm σ (a • x + b • y) (a • x + b • y) =
      a * σ a * hermitianForm σ x x + a * σ b * hermitianForm σ x y +
        b * σ a * hermitianForm σ y x + b * σ b * hermitianForm σ y y := by
  rw [hermitianForm_add_left, hermitianForm_add_right, hermitianForm_add_right,
    hermitianForm_smul_left, hermitianForm_smul_left, hermitianForm_smul_left,
    hermitianForm_smul_left, hermitianForm_smul_right, hermitianForm_smul_right,
    hermitianForm_smul_right, hermitianForm_smul_right]
  ring

/-- A projective line `p : ℙ F (Fin 3 → F)` is isotropic for `hermitianForm σ` when its
canonical representative satisfies `B(p.rep, p.rep) = 0`. -/
def isIsotropicLine {F : Type*} [Field F] (σ : F →+* F) (p : ℙ F (Fin 3 → F)) : Prop :=
  hermitianForm σ p.rep p.rep = 0

/-- Definitional characterization of `isIsotropicLine`. -/
theorem isIsotropicLine_def {F : Type*} [Field F] (σ : F →+* F) (p : ℙ F (Fin 3 → F)) :
    isIsotropicLine σ p ↔ hermitianForm σ p.rep p.rep = 0 := Iff.rfl

/-- Characterization of `isIsotropicLine` on a projective point `[v]`: `isIsotropicLine σ [v]`
holds if and only if `hermitianForm σ v v = 0`. -/
@[simp, grind =]
theorem isIsotropicLine_mk {F : Type*} [Field F] (σ : F →+* F) {v : Fin 3 → F} (hv : v ≠ 0) :
    isIsotropicLine σ (Projectivization.mk F v hv) ↔ hermitianForm σ v v = 0 := by
  rw [isIsotropicLine_def]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  rw [← ha, Units.smul_def, hermitianForm_smul_left, hermitianForm_smul_right]
  have hmul : (a : F) * σ (a : F) ≠ 0 :=
    mul_ne_zero a.ne_zero ((map_ne_zero_iff σ σ.injective).mpr a.ne_zero)
  rw [← mul_assoc, mul_eq_zero, or_iff_right hmul]

/-- The projective Hermitian quadratic cone
$\mathbb{P}C = \{[v] \in \mathbb{P}F^3 : B(v,v) = 0\}$. -/
@[expose] def IsotropicCone (F : Type*) [Field F] (σ : F →+* F) : Type _ :=
  {p : ℙ F (Fin 3 → F) // isIsotropicLine σ p}

/-- Extensionality for `IsotropicCone F σ`: two isotropic lines are equal iff their underlying
projective points are equal. -/
@[ext]
theorem IsotropicCone.ext {F : Type*} [Field F] {σ : F →+* F}
    {p q : IsotropicCone F σ} (h : p.1 = q.1) : p = q :=
  Subtype.ext h

/-- Finiteness of `IsotropicCone F σ` when `F` is finite. -/
theorem IsotropicCone.finite (F : Type*) [Field F] [Finite F] (σ : F →+* F) :
    Finite (IsotropicCone F σ) :=
  inferInstanceAs (Finite {p : ℙ F (Fin 3 → F) // isIsotropicLine σ p})

/-- `Fintype` structure on `IsotropicCone F σ` when `F` is finite. -/
noncomputable instance instFintype_isotropicCone (F : Type*) [Field F] [Finite F] (σ : F →+* F) :
    Fintype (IsotropicCone F σ) :=
  @Fintype.ofFinite (IsotropicCone F σ) (IsotropicCone.finite F σ)

/-- Construct an element of `IsotropicCone F σ` from a nonzero isotropic vector `v`. -/
@[expose] def lineMk {F : Type*} [Field F] {σ : F →+* F} {v : Fin 3 → F}
    (hv : v ≠ 0) (hiso : hermitianForm σ v v = 0) : IsotropicCone F σ :=
  ⟨Projectivization.mk F v hv, (isIsotropicLine_mk σ hv).mpr hiso⟩

/-- Underlying projective line of `lineMk hv hiso` is `Projectivization.mk F v hv`. -/
@[simp]
theorem lineMk_val {F : Type*} [Field F] {σ : F →+* F} {v : Fin 3 → F}
    (hv : v ≠ 0) (hiso : hermitianForm σ v v = 0) :
    (lineMk hv hiso).1 = Projectivization.mk F v hv := rfl

/-- Two nonzero isotropic vectors determine the same point of `IsotropicCone F σ` iff one is a
unit multiple of the other. -/
theorem lineMk_eq_lineMk_iff {F : Type*} [Field F] {σ : F →+* F}
    {v₁ v₂ : Fin 3 → F} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (h₁ : hermitianForm σ v₁ v₁ = 0) (h₂ : hermitianForm σ v₂ v₂ = 0) :
    lineMk (σ := σ) hv₁ h₁ = lineMk (σ := σ) hv₂ h₂ ↔ ∃ a : Fˣ, a • v₂ = v₁ :=
  Subtype.ext_iff.trans (Projectivization.mk_eq_mk_iff F v₁ v₂ hv₁ hv₂)

/-- Two nonzero isotropic vectors determine the same point of `IsotropicCone F σ` iff one is a
scalar multiple of the other. -/
theorem lineMk_eq_lineMk_iff' {F : Type*} [Field F] {σ : F →+* F}
    {v₁ v₂ : Fin 3 → F} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (h₁ : hermitianForm σ v₁ v₁ = 0) (h₂ : hermitianForm σ v₂ v₂ = 0) :
    lineMk (σ := σ) hv₁ h₁ = lineMk (σ := σ) hv₂ h₂ ↔ ∃ a : F, a • v₂ = v₁ :=
  Subtype.ext_iff.trans (Projectivization.mk_eq_mk_iff' F v₁ v₂ hv₁ hv₂)

/-- Induction principle on `IsotropicCone F σ`: every element is of the form `lineMk hv hiso`. -/
@[elab_as_elim, cases_eliminator, induction_eliminator]
theorem IsotropicCone.ind {F : Type*} [Field F] {σ : F →+* F}
    {P : IsotropicCone F σ → Prop}
    (h : ∀ (v : Fin 3 → F) (hv : v ≠ 0) (hiso : hermitianForm σ v v = 0),
      P (lineMk hv hiso)) :
    ∀ p : IsotropicCone F σ, P p := by
  rintro ⟨p, hp⟩
  induction p using Projectivization.ind with | h v hv =>
  exact h v hv ((isIsotropicLine_mk σ hv).mp hp)

/-- Canonical isotropic line `[u]` corresponding to the first hyperbolic basis vector `vecU F`. -/
@[expose] def ptU (F : Type*) [Field F] (σ : F →+* F) : IsotropicCone F σ :=
  lineMk (vecU_ne_zero F) (hermitianForm_vecU_vecU σ)

/-- Canonical isotropic line `[v]` corresponding to the second hyperbolic basis vector `vecV F`.
-/
@[expose] def ptV (F : Type*) [Field F] (σ : F →+* F) : IsotropicCone F σ :=
  lineMk (vecV_ne_zero F) (hermitianForm_vecV_vecV σ)

/-- The canonical isotropic lines `[u]` and `[v]` are distinct. -/
theorem ptU_ne_ptV (F : Type*) [Field F] (σ : F →+* F) : ptU F σ ≠ ptV F σ := by
  intro h
  obtain ⟨a, ha⟩ := (lineMk_eq_lineMk_iff' (vecU_ne_zero F) (vecV_ne_zero F)
    (hermitianForm_vecU_vecU σ) (hermitianForm_vecV_vecV σ)).mp h
  have h0 := congrFun ha 0
  simp at h0

/-- When `F` is finite and `σ` is a quadratic involution, `IsotropicCone F σ` contains at least
three distinct points (`[u]`, `[v]`, and `[a u + v]` for a nonzero trace-zero element `a`). -/
theorem three_le_natCard_isotropicCone (F : Type*) [Field F] [Finite F] (σ : F →+* F)
    [hσ : FiniteField.IsQuadraticInvolution σ] :
    3 ≤ Nat.card (IsotropicCone F σ) := by
  classical
  obtain ⟨a, ha0, ha_tr⟩ := exists_ne_zero_add_map_eq_zero hσ.involutive hσ.ne_id
  let z : Fin 3 → F := a • vecU F + vecV F
  have hz0 : z ≠ 0 := by
    intro hz
    have h1 := congrFun hz 1
    simp [z] at h1
  have hz_iso : hermitianForm σ z z = 0 := by
    dsimp [z]
    rw [← one_smul F (vecV F), hermitianForm_add_smul_add_smul]
    simp [ha_tr]
  let pt3 : IsotropicCone F σ := lineMk hz0 hz_iso
  have hU3 : ptU F σ ≠ pt3 := by
    intro h
    obtain ⟨c, hc⟩ := (lineMk_eq_lineMk_iff' (vecU_ne_zero F) hz0
      (hermitianForm_vecU_vecU σ) hz_iso).mp h
    have h1 : c = 0 := by simpa [z] using congrFun hc 1
    have h0 := congrFun hc 0
    simp [z, h1] at h0
  have hV3 : ptV F σ ≠ pt3 := by
    intro h
    obtain ⟨c, hc⟩ := (lineMk_eq_lineMk_iff' (vecV_ne_zero F) hz0
      (hermitianForm_vecV_vecV σ) hz_iso).mp h
    have h0 : c * a = 0 := by simpa [z] using congrFun hc 0
    have hc0 : c = 0 := (mul_eq_zero.mp h0).resolve_right ha0
    have h1 := congrFun hc 1
    simp [z, hc0] at h1
  let s : Finset (IsotropicCone F σ) := {ptU F σ, ptV F σ, pt3}
  have hs_card : s.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hV3]
    simp [ptU_ne_ptV F σ, hU3]
  rw [Nat.card_eq_fintype_card, ← hs_card]
  exact Finset.card_le_univ s

end IsotropicCone

/-! ### 2. Action and $2$-Transitivity of $U(3, q^2)$ on $\mathbb{P}C$ -/

section UnitaryAction

/-- Left multiplication by an element of `GL (Fin 3) F` preserves nonzero vectors. -/
theorem mulVec_ne_zero_of_gl {F : Type*} [Field F]
    (g : Matrix.GeneralLinearGroup (Fin 3) F) {v : Fin 3 → F} (hv : v ≠ 0) :
    (g : Matrix (Fin 3) (Fin 3) F) *ᵥ v ≠ 0 := by
  intro h
  apply hv
  have h' := congrArg (((g⁻¹ : Matrix.GeneralLinearGroup (Fin 3) F) :
    Matrix (Fin 3) (Fin 3) F) *ᵥ ·) h
  simpa [Matrix.mulVec_mulVec] using h'

/-- Scalar action of `UnitaryGroup3 F σ` on `IsotropicCone F σ` induced by projective linear
transformations. -/
noncomputable instance instSMul_unitaryGroup3_isotropicCone
    (F : Type*) [Field F] (σ : F →+* F) :
    SMul (UnitaryGroup3 F σ) (IsotropicCone F σ) where
  smul g p :=
    ⟨Projectivization.map
        ((Matrix.GeneralLinearGroup.toLin g.1).toLinearEquiv : (Fin 3 → F) →ₗ[F] Fin 3 → F)
        (Matrix.GeneralLinearGroup.toLin g.1).toLinearEquiv.injective p.1, by
      rcases p with ⟨p, hp⟩
      induction p using Projectivization.ind with | h v hv =>
      rw [Projectivization.map_mk, isIsotropicLine_mk]
      have hv_iso : hermitianForm σ v v = 0 := (isIsotropicLine_mk σ hv).mp hp
      have hg := mem_unitaryGroup3_iff.mp g.2 v v
      simpa [Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply] using
        hg.trans hv_iso⟩

/-- Evaluative formula for the underlying projective line of `g • p`. -/
theorem smul_val {F : Type*} [Field F] {σ : F →+* F}
    (g : UnitaryGroup3 F σ) (p : IsotropicCone F σ) :
    (g • p).1 = Projectivization.map
      ((Matrix.GeneralLinearGroup.toLin g.1).toLinearEquiv : (Fin 3 → F) →ₗ[F] Fin 3 → F)
      (Matrix.GeneralLinearGroup.toLin g.1).toLinearEquiv.injective p.1 := rfl

/-- Action of `UnitaryGroup3 F σ` on `IsotropicCone F σ`. -/
noncomputable instance instMulAction_unitaryGroup3_isotropicCone
    (F : Type*) [Field F] (σ : F →+* F) :
    MulAction (UnitaryGroup3 F σ) (IsotropicCone F σ) where
  one_smul p := by
    apply IsotropicCone.ext
    rw [smul_val]
    have hlin : ((Matrix.GeneralLinearGroup.toLin (1 : UnitaryGroup3 F σ).1).toLinearEquiv :
        (Fin 3 → F) →ₗ[F] Fin 3 → F) = LinearMap.id := by
      ext v i
      simp
    simp_rw [hlin]
    rw [Projectivization.map_id, id_eq]
  mul_smul g₁ g₂ p := by
    apply IsotropicCone.ext
    rw [smul_val, smul_val, smul_val]
    have hcomp : ((Matrix.GeneralLinearGroup.toLin (g₁ * g₂).1).toLinearEquiv :
        (Fin 3 → F) →ₗ[F] Fin 3 → F) =
        ((Matrix.GeneralLinearGroup.toLin g₁.1).toLinearEquiv :
          (Fin 3 → F) →ₗ[F] Fin 3 → F).comp
        ((Matrix.GeneralLinearGroup.toLin g₂.1).toLinearEquiv :
          (Fin 3 → F) →ₗ[F] Fin 3 → F) := by
      ext v i
      simp
    simp_rw [hcomp]
    rw [Projectivization.map_comp]
    rfl

/-- Evaluation of the action of `g : UnitaryGroup3 F σ` on an isotropic line `lineMk hv hiso`. -/
@[simp]
theorem smul_lineMk {F : Type*} [Field F] {σ : F →+* F}
    (g : UnitaryGroup3 F σ) {v : Fin 3 → F} (hv : v ≠ 0) (hiso : hermitianForm σ v v = 0) :
    g • lineMk (σ := σ) hv hiso =
      lineMk (σ := σ) (mulVec_ne_zero_of_gl g.1 hv)
        ((mem_unitaryGroup3_iff.mp g.2 v v).trans hiso) := by
  apply IsotropicCone.ext
  rw [smul_val, lineMk_val, Projectivization.map_mk, lineMk_val]
  congr 1

/-- For any two distinct isotropic lines `p₁ ≠ p₂`, there exists `g ∈ U(3, q²)` mapping `[u]` to
`p₁` and `[v]` to `p₂`. -/
theorem exists_unitary_smul_ptU_ptV {F : Type*} [Field F] [Finite F] {σ : F →+* F}
    [hσ : FiniteField.IsQuadraticInvolution σ]
    {p₁ p₂ : IsotropicCone F σ} (hp : p₁ ≠ p₂) :
    ∃ g : UnitaryGroup3 F σ, g • ptU F σ = p₁ ∧ g • ptV F σ = p₂ := by
  let x : Fin 3 → F := p₁.1.rep
  let y : Fin 3 → F := p₂.1.rep
  have hxx : hermitianForm σ x x = 0 := (isIsotropicLine_def σ p₁.1).mp p₁.2
  have hyy : hermitianForm σ y y = 0 := (isIsotropicLine_def σ p₂.1).mp p₂.2
  have hp_proj : p₁.1 ≠ p₂.1 := fun h ↦ hp (IsotropicCone.ext h)
  have hli_xy : LinearIndependent F ![x, y] :=
    Projectivization.linearIndependent_pair_iff_ne.mpr hp_proj
  have hxy : hermitianForm σ x y ≠ 0 := by
    intro h0
    have hyx : hermitianForm σ y x = 0 := by
      rw [hermitianForm_swap hσ.involutive, h0, map_zero]
    have hrange : Set.range ![x, y] = ({x, y} : Set (Fin 3 → F)) := by
      ext z
      simp [or_comm]
    let W : Submodule F (Fin 3 → F) := Submodule.span F (Set.range ![x, y])
    have hW_iso : ∀ z ∈ W, hermitianForm σ z z = 0 := by
      intro z hz
      have hz' : z ∈ Submodule.span F ({x, y} : Set (Fin 3 → F)) := by
        simpa [W, hrange] using hz
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz'
      rw [hermitianForm_add_smul_add_smul, hxx, h0, hyx, hyy]
      ring
    have hle := finrank_le_one_of_totallyIsotropic hσ.involutive hσ.ne_id hW_iso
    have hdim : Module.finrank F W = 2 := by
      dsimp [W]
      rw [finrank_span_eq_card hli_xy, Fintype.card_fin]
    omega
  let c : F := (σ (hermitianForm σ x y))⁻¹
  let y' : Fin 3 → F := c • y
  have hxy' : hermitianForm σ x y' = 1 := by
    dsimp [y', c]
    rw [hermitianForm_smul_right, map_inv₀, hσ.involutive, inv_mul_cancel₀ hxy]
  have hy'x : hermitianForm σ y' x = 1 := by
    rw [hermitianForm_swap hσ.involutive, hxy', map_one]
  have hy'y' : hermitianForm σ y' y' = 0 := by
    dsimp [y']
    rw [hermitianForm_smul_left, hermitianForm_smul_right, hyy, mul_zero, mul_zero]
  have hz₀_exists : ∃ z₀ : Fin 3 → F, z₀ ∉ Submodule.span F ({x, y'} : Set (Fin 3 → F)) := by
    have hrange : Set.range ![x, y'] = ({x, y'} : Set (Fin 3 → F)) := by
      ext z
      simp [or_comm]
    let S : Submodule F (Fin 3 → F) := Submodule.span F (Set.range ![x, y'])
    have hS_dim : Module.finrank F S ≤ 2 := by
      change Set.finrank F (Set.range ![x, y']) ≤ 2
      exact le_trans (finrank_range_le_card ![x, y']) (by simp)
    have hne_top : S ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top, Module.finrank_fin_fun] at hS_dim
      omega
    by_contra h
    push Not at h
    exact hne_top (Submodule.eq_top_iff'.mpr fun z ↦ by simpa [S, hrange] using h z)
  obtain ⟨z₀, hz₀⟩ := hz₀_exists
  let w₁ : Fin 3 → F := z₀ - hermitianForm σ z₀ y' • x - hermitianForm σ z₀ x • y'
  have hw₁₀ : w₁ ≠ 0 := by
    intro hw0
    apply hz₀
    have hz_eq : z₀ = hermitianForm σ z₀ y' • x + hermitianForm σ z₀ x • y' := by
      linear_combination hw0
    rw [hz_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hw₁x : hermitianForm σ w₁ x = 0 := by
    dsimp [w₁]
    rw [sub_eq_add_neg, sub_eq_add_neg, hermitianForm_add_left, hermitianForm_add_left,
      ← neg_smul, ← neg_smul, hermitianForm_smul_left, hermitianForm_smul_left, hxx, hy'x]
    ring
  have hw₁y' : hermitianForm σ w₁ y' = 0 := by
    dsimp [w₁]
    rw [sub_eq_add_neg, sub_eq_add_neg, hermitianForm_add_left, hermitianForm_add_left,
      ← neg_smul, ← neg_smul, hermitianForm_smul_left, hermitianForm_smul_left, hxy', hy'y']
    ring
  have hxw₁ : hermitianForm σ x w₁ = 0 := by
    rw [hermitianForm_swap hσ.involutive, hw₁x, map_zero]
  have hy'w₁ : hermitianForm σ y' w₁ = 0 := by
    rw [hermitianForm_swap hσ.involutive, hw₁y', map_zero]
  have hw₁w₁ : hermitianForm σ w₁ w₁ ≠ 0 := by
    intro hw0
    have hli_xw₁ : LinearIndependent F ![x, w₁] := by
      rw [Fintype.linearIndependent_iff]
      intro d hd
      rw [Fin.sum_univ_two] at hd
      have hB : hermitianForm σ (d 0 • x + d 1 • w₁) y' = 0 := by
        rw [show d 0 • x + d 1 • w₁ = 0 from hd, hermitianForm_zero_left]
      rw [hermitianForm_add_left, hermitianForm_smul_left, hermitianForm_smul_left,
        hxy', hw₁y', mul_one, mul_zero, add_zero] at hB
      have hd1 : d 1 = 0 := by
        have h1 : d 1 • w₁ = 0 := by simpa [hB] using hd
        exact (smul_eq_zero.mp h1).resolve_right hw₁₀
      intro i
      fin_cases i
      · exact hB
      · exact hd1
    have hrange : Set.range ![x, w₁] = ({x, w₁} : Set (Fin 3 → F)) := by
      ext z
      simp [or_comm]
    let W : Submodule F (Fin 3 → F) := Submodule.span F (Set.range ![x, w₁])
    have hW_iso : ∀ z ∈ W, hermitianForm σ z z = 0 := by
      intro z hz
      have hz' : z ∈ Submodule.span F ({x, w₁} : Set (Fin 3 → F)) := by
        simpa [W, hrange] using hz
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz'
      rw [hermitianForm_add_smul_add_smul, hxx, hxw₁, hw₁x, hw0]
      ring
    have hle := finrank_le_one_of_totallyIsotropic hσ.involutive hσ.ne_id hW_iso
    have hdim : Module.finrank F W = 2 := by
      dsimp [W]
      rw [finrank_span_eq_card hli_xw₁, Fintype.card_fin]
    omega
  have hr_mem : inF0Units σ (hermitianForm σ w₁ w₁) :=
    ⟨hw₁w₁, hermitianForm_symm hσ.involutive w₁ w₁⟩
  obtain ⟨s, hs0, hs_eq⟩ := (inF0Units_iff_exists_mul_map (σ := σ)).mp hr_mem
  let w' : Fin 3 → F := s⁻¹ • w₁
  have hw'x : hermitianForm σ w' x = 0 := by
    dsimp [w']
    rw [hermitianForm_smul_left, hw₁x, mul_zero]
  have hw'y' : hermitianForm σ w' y' = 0 := by
    dsimp [w']
    rw [hermitianForm_smul_left, hw₁y', mul_zero]
  have hxw' : hermitianForm σ x w' = 0 := by
    rw [hermitianForm_swap hσ.involutive, hw'x, map_zero]
  have hy'w' : hermitianForm σ y' w' = 0 := by
    rw [hermitianForm_swap hσ.involutive, hw'y', map_zero]
  have hw'w' : hermitianForm σ w' w' = 1 := by
    dsimp [w']
    rw [hermitianForm_smul_left, hermitianForm_smul_right, hs_eq, map_inv₀]
    have hσs : σ s ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hs0
    calc s⁻¹ * ((σ s)⁻¹ * (s * σ s)) = (s⁻¹ * s) * ((σ s)⁻¹ * σ s) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hs0, inv_mul_cancel₀ hσs, one_mul]
  let cols : Fin 3 → Fin 3 → F := ![x, y', w']
  let M : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i j ↦ cols j i
  have hM : (M.map σ)ᵀ * gramQ F * M = gramQ F := by
    have hentry (j k : Fin 3) :
        ((M.map σ)ᵀ * gramQ F * M) j k = hermitianForm σ (cols k) (cols j) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, gramQ_apply,
        Fin.sum_univ_three, M, Matrix.of_apply, hermitianForm_def]
      norm_num
      ring
    ext j k
    rw [hentry]
    fin_cases j <;> fin_cases k <;>
      simp [cols, gramQ_apply, hxx, hxy', hxw', hy'x, hy'y', hy'w', hw'x, hw'y', hw'w']
  refine ⟨unitaryOfMatrix M hM, ?_, ?_⟩
  · have hx_mul : M *ᵥ vecU F = x := by
      ext i
      simp [M, cols, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    apply IsotropicCone.ext
    rw [ptU, smul_lineMk, lineMk_val, ← Projectivization.mk_rep p₁.1,
      Projectivization.mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    rw [one_smul, unitaryOfMatrix_val, hx_mul]
  · have hy'_mul : M *ᵥ vecV F = y' := by
      ext i
      simp [M, cols, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    apply IsotropicCone.ext
    rw [ptV, smul_lineMk, lineMk_val, ← Projectivization.mk_rep p₂.1,
      Projectivization.mk_eq_mk_iff']
    refine ⟨c, ?_⟩
    rw [unitaryOfMatrix_val, hy'_mul]

/-- Over a finite field with quadratic involution `σ`, `UnitaryGroup3 F σ` acts $2$-transitively
on `IsotropicCone F σ`. -/
instance instIsMultiplyPretransitive_unitaryGroup3_isotropicCone
    (F : Type*) [Field F] [Finite F] (σ : F →+* F) [FiniteField.IsQuadraticInvolution σ] :
    MulAction.IsMultiplyPretransitive (UnitaryGroup3 F σ) (IsotropicCone F σ) 2 := by
  rw [MulAction.is_two_pretransitive_iff]
  intro a b c d hab hcd
  obtain ⟨g₁, hg₁u, hg₁v⟩ := exists_unitary_smul_ptU_ptV (σ := σ) hab
  obtain ⟨g₂, hg₂u, hg₂v⟩ := exists_unitary_smul_ptU_ptV (σ := σ) hcd
  refine ⟨g₂ * g₁⁻¹, ?_, ?_⟩
  · rw [mul_smul, ← hg₁u, inv_smul_smul, hg₂u]
  · rw [mul_smul, ← hg₁v, inv_smul_smul, hg₂v]

end UnitaryAction

/-! ### 3. Center of $U(3, q^2)$, Action Kernel, and Faithful $2$-Transitivity of $PGU(3, q^2)$ -/

section CenterAndProjectiveAction

private lemma scalar_norm_eq_one {F : Type*} [Field F] {σ : F →+* F}
    {g : UnitaryGroup3 F σ} {α : F} (hscalar : g.1.1 = Matrix.scalar (Fin 3) α) :
    α * σ α = 1 := by
  have hw := (mem_unitaryGroup3_iff.mp g.2) (vecW F) (vecW F)
  have hmul : g.1.1 *ᵥ vecW F = α • vecW F := by
    rw [hscalar]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.scalar_apply]
  rw [hmul, hermitianForm_smul_left, hermitianForm_smul_right, hermitianForm_vecW_vecW,
    mul_one] at hw
  exact hw

/-- Characterization of the center $Z(U(3, q^2))$: an element `g ∈ U(3, q²)` is central if and
only if its underlying matrix is a scalar matrix `α I` with `α * σ α = 1`. -/
theorem mem_center_unitaryGroup3_iff {F : Type*} [Field F] [Finite F] {σ : F →+* F}
    [hσ : FiniteField.IsQuadraticInvolution σ] (g : UnitaryGroup3 F σ) :
    g ∈ Subgroup.center (UnitaryGroup3 F σ) ↔
      ∃ α : F, α * σ α = 1 ∧ g.1.1 = Matrix.scalar (Fin 3) α := by
  constructor
  · intro hg
    let A : Matrix (Fin 3) (Fin 3) F := g.1.1
    have hcomm (h : UnitaryGroup3 F σ) : A * h.1.1 = h.1.1 * A := by
      have hc := (Subgroup.mem_center_iff.mp hg) h
      have hm := congrArg (fun x : UnitaryGroup3 F σ ↦ (x.1 : Matrix (Fin 3) (Fin 3) F)) hc
      simpa [A] using hm.symm
    obtain ⟨t, ht_norm, ht_ne⟩ :=
      FiniteField.IsQuadraticInvolution.exists_relNorm_eq_one_and_map_ne_self (σ := σ)
    have ht_eq1 : t * σ t = 1 := congrArg Subtype.val ht_norm
    have ht1 : t ≠ 1 := fun h1 ↦ ht_ne (by rw [h1, map_one])
    let M₁ : Matrix (Fin 3) (Fin 3) F := Matrix.diagonal ![1, 1, t]
    have hM₁ : (M₁.map σ)ᵀ * gramQ F * M₁ = gramQ F := by
      have hσt : σ t * t = 1 := by rw [mul_comm, ht_eq1]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M₁, Matrix.mul_apply, Fin.sum_univ_three, gramQ_apply, hσt]
    have h1 := hcomm (unitaryOfMatrix M₁ hM₁)
    have h1_entry (i j : Fin 3) : A i j * ![1, 1, t] j = ![1, 1, t] i * A i j := by
      have he := congrFun (congrFun h1 i) j
      simpa [unitaryOfMatrix_val, M₁, Matrix.mul_diagonal, Matrix.diagonal_mul] using he
    have hA02 : A 0 2 = 0 := by
      have he : A 0 2 * t = A 0 2 := by simpa using h1_entry 0 2
      exact (mul_eq_zero.mp (show A 0 2 * (t - 1) = 0 by linear_combination he)).resolve_right
        (sub_ne_zero.mpr ht1)
    have hA12 : A 1 2 = 0 := by
      have he : A 1 2 * t = A 1 2 := by simpa using h1_entry 1 2
      exact (mul_eq_zero.mp (show A 1 2 * (t - 1) = 0 by linear_combination he)).resolve_right
        (sub_ne_zero.mpr ht1)
    have hA20 : A 2 0 = 0 := by
      have he : A 2 0 = t * A 2 0 := by simpa using h1_entry 2 0
      exact (mul_eq_zero.mp (show (t - 1) * A 2 0 = 0 by linear_combination -he)).resolve_left
        (sub_ne_zero.mpr ht1)
    have hA21 : A 2 1 = 0 := by
      have he : A 2 1 = t * A 2 1 := by simpa using h1_entry 2 1
      exact (mul_eq_zero.mp (show (t - 1) * A 2 1 = 0 by linear_combination -he)).resolve_left
        (sub_ne_zero.mpr ht1)
    have hQ : ((gramQ F).map σ)ᵀ * gramQ F * gramQ F = gramQ F := by
      rw [gramQ_map, gramQ_transpose, gramQ_mul_self, one_mul]
    have h2 := hcomm (unitaryOfMatrix (gramQ F) hQ)
    have hA01_eq : A 0 1 = A 1 0 := by
      have he := congrFun (congrFun h2 0) 0
      simpa [unitaryOfMatrix_val, Matrix.mul_apply, Fin.sum_univ_three, gramQ_apply] using he
    have hA00_eq : A 0 0 = A 1 1 := by
      have he := congrFun (congrFun h2 0) 1
      simpa [unitaryOfMatrix_val, Matrix.mul_apply, Fin.sum_univ_three, gramQ_apply] using he
    obtain ⟨a, ha0, ha_tr⟩ := exists_ne_zero_add_map_eq_zero hσ.involutive hσ.ne_id
    let M₃ : Matrix (Fin 3) (Fin 3) F := Matrix.of ![![1, a, 0], ![0, 1, 0], ![0, 0, 1]]
    have hM₃ : (M₃.map σ)ᵀ * gramQ F * M₃ = gramQ F := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M₃, Matrix.mul_apply, Fin.sum_univ_three, gramQ_apply]
      linear_combination ha_tr
    have h3 := hcomm (unitaryOfMatrix M₃ hM₃)
    have hA10 : A 1 0 = 0 := by
      have he := congrFun (congrFun h3 0) 0
      simp only [unitaryOfMatrix_val, M₃, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, mul_one, mul_zero, add_zero, zero_mul] at he
      exact (mul_eq_zero.mp (show a * A 1 0 = 0 by linear_combination -he)).resolve_left ha0
    have hA01 : A 0 1 = 0 := hA01_eq.trans hA10
    have hneg1 : (-1 : F) ∈ fixedSubfield F σ := by
      rw [mem_fixedSubfield_iff, map_neg, map_one]
    obtain ⟨b, hb_tr⟩ := FiniteField.IsQuadraticInvolution.relTrace_surjective (σ := σ)
      ⟨-1, hneg1⟩
    have hb_eq : b + σ b + 1 = 0 := by
      have hb_val : b + σ b = -1 := congrArg Subtype.val hb_tr
      linear_combination hb_val
    let M₄ : Matrix (Fin 3) (Fin 3) F := Matrix.of ![![1, b, -1], ![0, 1, 0], ![0, 1, 1]]
    have hM₄ : (M₄.map σ)ᵀ * gramQ F * M₄ = gramQ F := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M₄, Matrix.mul_apply, Fin.sum_univ_three, gramQ_apply]
      linear_combination hb_eq
    have h4 := hcomm (unitaryOfMatrix M₄ hM₄)
    have hA22_eq : A 0 0 = A 2 2 := by
      have he := congrFun (congrFun h4 0) 2
      simp only [unitaryOfMatrix_val, M₄, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, hA01, hA02, hA12, mul_zero, add_zero, zero_mul, zero_add] at he
      linear_combination -he
    have hA_scalar : A = Matrix.scalar (Fin 3) (A 0 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.scalar_apply, ← hA00_eq, ← hA22_eq, hA01, hA02, hA10, hA12, hA20, hA21]
    exact ⟨A 0 0, scalar_norm_eq_one hA_scalar, hA_scalar⟩
  · rintro ⟨α, _, hscalar⟩
    rw [Subgroup.mem_center_iff]
    intro h
    apply Subtype.ext
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    have hm : h.1.1 * g.1.1 = g.1.1 * h.1.1 := by
      rw [hscalar]
      ext a b
      simp [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    exact congrFun (congrFun hm i) j

/-- The kernel of the action of `UnitaryGroup3 F σ` on `IsotropicCone F σ` coincides with the
center `Subgroup.center (UnitaryGroup3 F σ)`. -/
theorem ker_toPermHom_unitaryGroup3_eq_center {F : Type*} [Field F] [Finite F]
    {σ : F →+* F} [hσ : FiniteField.IsQuadraticInvolution σ] :
    (MulAction.toPermHom (UnitaryGroup3 F σ) (IsotropicCone F σ)).ker =
      Subgroup.center (UnitaryGroup3 F σ) := by
  ext g
  constructor
  · intro hg
    have hfix : ∀ p : IsotropicCone F σ, g • p = p := fun p ↦
      DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) p
    have hQ : ((gramQ F).map σ)ᵀ = (1 : F) • gramQ F := by
      simp [gramQ_map, gramQ_transpose]
    have htr : ∀ s : F, σ s = 1 * s → ∃ t : F, t + 1 * σ t = s := by
      intro s hs
      rw [one_mul] at hs
      obtain ⟨t, ht⟩ := FiniteField.IsQuadraticInvolution.relTrace_surjective (σ := σ)
        ⟨s, mem_fixedSubfield_iff.mpr hs⟩
      refine ⟨t, ?_⟩
      rw [one_mul]
      exact congrArg Subtype.val ht
    have hadm : ∃ d ≠ (0 : F), d + 1 * σ d = 0 := by
      obtain ⟨d, hd0, hd_tr⟩ := exists_ne_zero_add_map_eq_zero hσ.involutive hσ.ne_id
      exact ⟨d, hd0, by simpa only [one_mul] using hd_tr⟩
    have hx₀iso : (σ ∘ vecU F) ⬝ᵥ (gramQ F *ᵥ vecU F) = 0 := by
      rw [← hermitianForm_eq_dotProduct_mulVec]
      exact hermitianForm_vecU_vecU σ
    have hM : ∀ v : Fin 3 → F,
        (σ ∘ v) ⬝ᵥ (gramQ F *ᵥ v) = 0 → ∃ c : F, g.1.1 *ᵥ v = c • v := by
      intro v hv
      by_cases hv0 : v = 0
      · exact ⟨0, by simp [hv0]⟩
      · have hviso : hermitianForm σ v v = 0 := by
          rwa [hermitianForm_eq_dotProduct_mulVec]
        have hp := hfix (lineMk hv0 hviso)
        rw [smul_lineMk, lineMk_eq_lineMk_iff'] at hp
        obtain ⟨c, hc⟩ := hp
        exact ⟨c, hc.symm⟩
    obtain ⟨α, hscalar⟩ := Matrix.exists_eq_scalar_of_forall_mulVec_eq_smul
      hσ.involutive hQ (gramQ_det_ne_zero F) htr hadm (vecU_ne_zero F) hx₀iso g.1.1 hM
    exact (mem_center_unitaryGroup3_iff g).mpr ⟨α, scalar_norm_eq_one hscalar, hscalar⟩
  · intro hg
    obtain ⟨α, _, hscalar⟩ := (mem_center_unitaryGroup3_iff g).mp hg
    rw [MonoidHom.mem_ker]
    refine Equiv.Perm.ext fun p ↦ ?_
    induction p using IsotropicCone.ind with | h v hv hiso =>
    change g • lineMk hv hiso = lineMk hv hiso
    rw [smul_lineMk, lineMk_eq_lineMk_iff']
    refine ⟨α, ?_⟩
    rw [hscalar]
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]

/-- The permutation representation of `ProjectiveUnitaryGroup3 F σ` on `IsotropicCone F σ`
obtained by descending `MulAction.toPermHom (UnitaryGroup3 F σ) (IsotropicCone F σ)` along the
center. -/
@[expose] noncomputable def projectiveToPermHom (F : Type*) [Field F] [Finite F] (σ : F →+* F)
    [FiniteField.IsQuadraticInvolution σ] :
    ProjectiveUnitaryGroup3 F σ →* Equiv.Perm (IsotropicCone F σ) :=
  QuotientGroup.lift (Subgroup.center (UnitaryGroup3 F σ))
    (MulAction.toPermHom (UnitaryGroup3 F σ) (IsotropicCone F σ))
    (ker_toPermHom_unitaryGroup3_eq_center (σ := σ)).ge

/-- Scalar action of `ProjectiveUnitaryGroup3 F σ` on `IsotropicCone F σ`. -/
noncomputable instance instSMul_projectiveUnitaryGroup3_isotropicCone
    (F : Type*) [Field F] [Finite F] (σ : F →+* F) [FiniteField.IsQuadraticInvolution σ] :
    SMul (ProjectiveUnitaryGroup3 F σ) (IsotropicCone F σ) where
  smul q p := projectiveToPermHom F σ q p

/-- Action of `ProjectiveUnitaryGroup3 F σ` on `IsotropicCone F σ`. -/
noncomputable instance instMulAction_projectiveUnitaryGroup3_isotropicCone
    (F : Type*) [Field F] [Finite F] (σ : F →+* F) [FiniteField.IsQuadraticInvolution σ] :
    MulAction (ProjectiveUnitaryGroup3 F σ) (IsotropicCone F σ) where
  one_smul p := by
    change projectiveToPermHom F σ 1 p = p
    simp
  mul_smul q₁ q₂ p := by
    change projectiveToPermHom F σ (q₁ * q₂) p =
      projectiveToPermHom F σ q₁ (projectiveToPermHom F σ q₂ p)
    simp [map_mul, Equiv.Perm.mul_apply]

/-- Compatibility of the action of `PGU(3, q²)` with the canonical quotient map `projMk F σ`. -/
@[simp]
theorem projMk_smul {F : Type*} [Field F] [Finite F] {σ : F →+* F}
    [FiniteField.IsQuadraticInvolution σ]
    (g : UnitaryGroup3 F σ) (p : IsotropicCone F σ) :
    projMk F σ g • p = g • p := by
  change projectiveToPermHom F σ (g : ProjectiveUnitaryGroup3 F σ) p = g • p
  simp [projectiveToPermHom]

/-- The action of `ProjectiveUnitaryGroup3 F σ` on `IsotropicCone F σ` is faithful. -/
instance instFaithfulSMul_projectiveUnitaryGroup3_isotropicCone
    (F : Type*) [Field F] [Finite F] (σ : F →+* F) [FiniteField.IsQuadraticInvolution σ] :
    FaithfulSMul (ProjectiveUnitaryGroup3 F σ) (IsotropicCone F σ) := by
  rw [faithfulSMul_iff]
  intro q hq
  have hinj : Function.Injective (projectiveToPermHom F σ) :=
    (QuotientGroup.injective_lift_iff _ _ _).mpr
      (ker_toPermHom_unitaryGroup3_eq_center (σ := σ)).symm
  apply hinj
  rw [map_one]
  refine Equiv.Perm.ext fun p ↦ hq p

/-- The action of `ProjectiveUnitaryGroup3 F σ` on `IsotropicCone F σ` is $2$-transitive. -/
instance instIsMultiplyPretransitive_projectiveUnitaryGroup3_isotropicCone
    (F : Type*) [Field F] [Finite F] (σ : F →+* F) [FiniteField.IsQuadraticInvolution σ] :
    MulAction.IsMultiplyPretransitive (ProjectiveUnitaryGroup3 F σ) (IsotropicCone F σ) 2 := by
  rw [MulAction.is_two_pretransitive_iff]
  intro a b c d hab hcd
  obtain ⟨g, hga, hgb⟩ :=
    (MulAction.is_two_pretransitive_iff.mp
      (instIsMultiplyPretransitive_unitaryGroup3_isotropicCone F σ)) hab hcd
  exact ⟨projMk F σ g, by simpa using hga, by simpa using hgb⟩

end CenterAndProjectiveAction

end Papers.arxiv_2511_01604
