module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Kettinger, "Finite groupoids of
   configurations of lines in $\mathbb{P}^{3}_{\mathbb{C}}$", arXiv:2511.05454,
   https://arxiv.org/abs/2511.05454. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_05454/README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.Frame
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import Papers.arxiv_2511_05454.GroupoidBackground
public import Papers.arxiv_2511_05454.ProjectiveStabilizer

import PaperLib.LinearAlgebra.Projectivization.Subspace
import Mathlib.LinearAlgebra.Projection

/-!
# Projective Lines, $\mathrm{PGL}(5, K)$-Actions, and Hyperplane Groupoids in $\mathbb{P}^4_K$

Infrastructure for Section 6.2 of Kettinger (`arXiv:2511.05454`) over arbitrary fields $K$ under
standard Lean axioms, built directly on `Projectivization.Line K (Fin 5 → K)` and the
vector-space-polymorphic groupoid definitions of `GroupoidBackground.lean`:

* `ProjLineP4 K` and `ParamLineP4 K`: canonical abbreviations for
  `Projectivization.Line K (Fin 5 → K)` and `ParamLine K (Fin 5 → K)`.
* `pglSubspaceMap` and scoped `MulAction PGL(5, K) (ProjLineP4 K)`: action of $\mathrm{PGL}(5, K)$
  on projective subspaces and lines in $\mathbb{P}^4_K$.
* `lineP4ProjLinearEquiv`, `lineP4ProjEquiv`, `lineP4ProjHom`, and `lineP4HyperplaneSubgroupoid`:
  hyperplane projections $\pi(U, V, W) : U \xrightarrow{\sim} W$ inside a common $3$-dimensional
  projective hyperplane $T \subseteq \mathbb{P}^4_K$ and the generated configuration groupoid.
* `homToPGL_lineP4ProjHom_eq_pglOfMat`: explicit $2 \times 2$ matrix characterization for
  hyperplane projections.
-/

public section

namespace Papers.arxiv_2511_05454

open scoped LinearAlgebra.Projectivization MatrixGroups Matrix OnePoint
open CategoryTheory

/-! ### Projective Lines and Skewness Criteria in $\mathbb{P}^4_K$ -/

section ProjectiveLinesP4

/-- Canonical projective line in $\mathbb{P}^4_K$. -/
abbrev ProjLineP4 (K : Type*) [Field K] := Projectivization.Line K (Fin 5 → K)

variable {K : Type*} [Field K]

/-- Two skew lines in $\mathbb{P}^4_K$ span a $4$-dimensional vector subspace (a $3$-dimensional
projective hyperplane). -/
theorem AreSkew.finrank_sup_eq_four_p4 {L₁ L₂ : ProjLineP4 K} (h : AreSkew L₁ L₂) :
    Module.finrank K ↥(L₁.coe.submodule ⊔ L₂.coe.submodule) = 4 :=
  h.finrank_sup_eq_four

/-- If a $4 \times 4$ minor of `![u₀, u₁, v₀, v₁]` obtained by dropping coordinate `k` has nonzero
determinant, then `![u₀, u₁, v₀, v₁]` is linearly independent in `Fin 5 → K`. -/
theorem linearIndependent_of_det4_succAbove_ne_zero {u₀ u₁ v₀ v₁ : Fin 5 → K} (k : Fin 5)
    (hdet : det4 (u₀ ∘ k.succAbove) (u₁ ∘ k.succAbove) (v₀ ∘ k.succAbove)
      (v₁ ∘ k.succAbove) ≠ 0) :
    LinearIndependent K ![u₀, u₁, v₀, v₁] := by
  rw [det4_def] at hdet
  have hsub : LinearIndependent K ![u₀ ∘ k.succAbove, u₁ ∘ k.succAbove,
      v₀ ∘ k.succAbove, v₁ ∘ k.succAbove] :=
    Matrix.linearIndependent_rows_of_det_ne_zero
      (A := Matrix.of ![u₀ ∘ k.succAbove, u₁ ∘ k.succAbove, v₀ ∘ k.succAbove, v₁ ∘ k.succAbove])
      hdet
  rw [Fintype.linearIndependent_iff] at hsub ⊢
  intro c hc; refine hsub c (funext fun j ↦ ?_)
  simpa [Fin.sum_univ_four] using congrFun hc (k.succAbove j)

/-- Two projective lines in $\mathbb{P}^4_K$ spanned by `{u₀, u₁}` and `{v₀, v₁}` are skew
whenever a $4 \times 4$ minor of `![u₀, u₁, v₀, v₁]` is nonzero. -/
theorem areSkew_span_of_det4_ne_zero_p4 {L₁ L₂ : ProjLineP4 K} {u₀ u₁ v₀ v₁ : Fin 5 → K}
    (hu : Submodule.span K {u₀, u₁} = L₁.coe.submodule)
    (hv : Submodule.span K {v₀, v₁} = L₂.coe.submodule)
    (k : Fin 5) (hdet : det4 (u₀ ∘ k.succAbove) (u₁ ∘ k.succAbove) (v₀ ∘ k.succAbove)
      (v₁ ∘ k.succAbove) ≠ 0) :
    AreSkew L₁ L₂ := by
  have hli := linearIndependent_of_det4_succAbove_ne_zero k hdet
  rw [areSkew_def, Submodule.disjoint_def]; intro x hx₁ hx₂
  rw [← hu, Submodule.mem_span_pair] at hx₁; rw [← hv, Submodule.mem_span_pair] at hx₂
  obtain ⟨a₀, a₁, rfl⟩ := hx₁; obtain ⟨b₀, b₁, hb⟩ := hx₂
  have hc := Fintype.linearIndependent_iff.mp hli ![a₀, a₁, -b₀, -b₁] (by
    simpa [Fin.sum_univ_four, add_assoc] using
      show a₀ • u₀ + a₁ • u₁ + (-b₀) • v₀ + (-b₁) • v₁ = 0 by
        rw [show a₀ • u₀ + a₁ • u₁ + (-b₀) • v₀ + (-b₁) • v₁ =
          (a₀ • u₀ + a₁ • u₁) - (b₀ • v₀ + b₁ • v₁) by module, hb, sub_self])
  simp [show a₀ = 0 by simpa using hc 0, show a₁ = 0 by simpa using hc 1]

end ProjectiveLinesP4

/-! ### Action of $\mathrm{PGL}(5, K)$ on Subspaces and Lines in $\mathbb{P}^4_K$ -/

section PGL5Action

variable {K : Type*} [Field K]

private lemma glToLin_one :
    (Matrix.GeneralLinearGroup.toLin (1 : GL (Fin 5) K)).toLinearEquiv.toLinearMap =
      LinearMap.id := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  change (Matrix.GeneralLinearGroup.toLin (1 : GL (Fin 5) K) : (Fin 5 → K) →ₗ[K] Fin 5 → K) v i =
    v i
  rw [Matrix.GeneralLinearGroup.toLin_apply]; simp

private lemma glToLin_comp (g₁ g₂ : GL (Fin 5) K) :
    (Matrix.GeneralLinearGroup.toLin g₁).toLinearEquiv.toLinearMap.comp
      (Matrix.GeneralLinearGroup.toLin g₂).toLinearEquiv.toLinearMap =
    (Matrix.GeneralLinearGroup.toLin (g₁ * g₂)).toLinearEquiv.toLinearMap := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  change (Matrix.GeneralLinearGroup.toLin g₁ : (Fin 5 → K) →ₗ[K] Fin 5 → K)
    ((Matrix.GeneralLinearGroup.toLin g₂ : (Fin 5 → K) →ₗ[K] Fin 5 → K) v) i =
    (Matrix.GeneralLinearGroup.toLin (g₁ * g₂) : (Fin 5 → K) →ₗ[K] Fin 5 → K) v i
  rw [Matrix.GeneralLinearGroup.toLin_apply, Matrix.GeneralLinearGroup.toLin_apply,
    Matrix.GeneralLinearGroup.toLin_apply]
  simp [Matrix.mulVec_mulVec]

private noncomputable def glSubspacePerm (g : GL (Fin 5) K) :
    Equiv.Perm (Projectivization.Subspace K (Fin 5 → K)) where
  toFun S := (S.submodule.map
    (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv.toLinearMap).projectivization
  invFun S := (S.submodule.map
    (Matrix.GeneralLinearGroup.toLin g⁻¹).toLinearEquiv.toLinearMap).projectivization
  left_inv S := by
    apply Projectivization.Subspace.submodule.injective
    rw [Projectivization.Subspace.submodule.apply_symm_apply,
      Projectivization.Subspace.submodule.apply_symm_apply, ← Submodule.map_comp,
      glToLin_comp, inv_mul_cancel, glToLin_one, Submodule.map_id]
  right_inv S := by
    apply Projectivization.Subspace.submodule.injective
    rw [Projectivization.Subspace.submodule.apply_symm_apply,
      Projectivization.Subspace.submodule.apply_symm_apply, ← Submodule.map_comp,
      glToLin_comp, mul_inv_cancel, glToLin_one, Submodule.map_id]

private lemma glSubspacePerm_submodule (g : GL (Fin 5) K)
    (S : Projectivization.Subspace K (Fin 5 → K)) :
    (glSubspacePerm g S).submodule =
      S.submodule.map (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv.toLinearMap :=
  Projectivization.Subspace.submodule.apply_symm_apply _

private noncomputable def glSubspaceHom :
    GL (Fin 5) K →* Equiv.Perm (Projectivization.Subspace K (Fin 5 → K)) where
  toFun := glSubspacePerm
  map_one' := by
    ext S p
    have hsub : (glSubspacePerm (1 : GL (Fin 5) K) S).submodule = S.submodule := by
      rw [glSubspacePerm_submodule, glToLin_one, Submodule.map_id]
    exact SetLike.ext_iff.mp (Projectivization.Subspace.submodule.injective hsub) p
  map_mul' g₁ g₂ := by
    ext S p; simp only [Equiv.Perm.mul_apply]
    have hsub : (glSubspacePerm (g₁ * g₂) S).submodule =
        (glSubspacePerm g₁ (glSubspacePerm g₂ S)).submodule := by
      rw [glSubspacePerm_submodule, glSubspacePerm_submodule, glSubspacePerm_submodule,
        ← Submodule.map_comp, glToLin_comp]
    exact SetLike.ext_iff.mp (Projectivization.Subspace.submodule.injective hsub) p

private lemma glSubspaceHom_scalar (u : Kˣ) :
    glSubspaceHom (Matrix.GeneralLinearGroup.scalar (Fin 5) u) = 1 := by
  ext S p
  have hsub : (glSubspaceHom (Matrix.GeneralLinearGroup.scalar (Fin 5) u) S).submodule =
      S.submodule := by
    change (glSubspacePerm (Matrix.GeneralLinearGroup.scalar (Fin 5) u) S).submodule = S.submodule
    rw [glSubspacePerm_submodule]; ext v
    simp only [Submodule.mem_map, LinearEquiv.coe_coe,
      LinearMap.GeneralLinearGroup.coe_toLinearEquiv]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hsmul : (Matrix.GeneralLinearGroup.toLin
          (Matrix.GeneralLinearGroup.scalar (Fin 5) u) : (Fin 5 → K) →ₗ[K] Fin 5 → K) w =
          (u : K) • w := by rw [Matrix.GeneralLinearGroup.toLin_apply]; ext i; simp
      change (Matrix.GeneralLinearGroup.toLin
          (Matrix.GeneralLinearGroup.scalar (Fin 5) u) : (Fin 5 → K) →ₗ[K] Fin 5 → K) w ∈
          S.submodule
      rw [hsmul]; exact S.submodule.smul_mem (u : K) hw
    · intro hv
      refine ⟨((u⁻¹ : Kˣ) : K) • v, S.submodule.smul_mem _ hv, ?_⟩
      change (Matrix.GeneralLinearGroup.toLin
          (Matrix.GeneralLinearGroup.scalar (Fin 5) u) : (Fin 5 → K) →ₗ[K] Fin 5 → K)
          (((u⁻¹ : Kˣ) : K) • v) = v
      rw [Matrix.GeneralLinearGroup.toLin_apply]; ext i; simp
  exact SetLike.ext_iff.mp (Projectivization.Subspace.submodule.injective hsub) p

/-- Group homomorphism from `PGL(5, K)` to permutations of projective subspaces of $\mathbb{P}^4_K$.
-/
noncomputable def pglSubspaceHom :
    PGL(5, K) →* Equiv.Perm (Projectivization.Subspace K (Fin 5 → K)) :=
  Matrix.ProjGenLinGroup.lift glSubspaceHom (MonoidHom.ext glSubspaceHom_scalar)
/-- Pushforward of a projective subspace `S` under `g : PGL(5, K)`. -/
noncomputable def pglSubspaceMap (g : PGL(5, K)) (S : Projectivization.Subspace K (Fin 5 → K)) :
    Projectivization.Subspace K (Fin 5 → K) :=
  pglSubspaceHom g S
/-- Definitional unfolding of `pglSubspaceMap`. -/
theorem pglSubspaceMap_def (g : PGL(5, K)) (S : Projectivization.Subspace K (Fin 5 → K)) :
    pglSubspaceMap g S = pglSubspaceHom g S := by rfl
/-- Identity action of `pglSubspaceMap`. -/
@[simp] theorem pglSubspaceMap_one (S : Projectivization.Subspace K (Fin 5 → K)) :
    pglSubspaceMap 1 S = S := by simp [pglSubspaceMap_def]
/-- Multiplicativity of `pglSubspaceMap`. -/
@[simp] theorem pglSubspaceMap_mul (g₁ g₂ : PGL(5, K))
    (S : Projectivization.Subspace K (Fin 5 → K)) :
    pglSubspaceMap (g₁ * g₂) S = pglSubspaceMap g₁ (pglSubspaceMap g₂ S) := by
  simp [pglSubspaceMap_def, map_mul]

/-- The action of `Matrix.ProjGenLinGroup.mk g` on a projective subspace `S` pushes its submodule
forward by `g`. -/
theorem pglSubspaceMap_mk_submodule (g : GL (Fin 5) K)
    (S : Projectivization.Subspace K (Fin 5 → K)) :
    (pglSubspaceMap (Matrix.ProjGenLinGroup.mk g) S).submodule =
      S.submodule.map (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv.toLinearMap := by
  rw [pglSubspaceMap_def, pglSubspaceHom, Matrix.ProjGenLinGroup.lift_mk]
  exact glSubspacePerm_submodule g S

/-- Membership characterization for `pglSubspaceMap (mk g) S`. -/
theorem mem_pglSubspaceMap_mk_iff (g : GL (Fin 5) K)
    (S : Projectivization.Subspace K (Fin 5 → K)) (p : ℙ K (Fin 5 → K)) :
    p ∈ pglSubspaceMap (Matrix.ProjGenLinGroup.mk g) S ↔
      (Matrix.ProjGenLinGroup.mk g⁻¹ : PGL(5, K)) • p ∈ S := by
  induction p using Projectivization.ind with | h v hv =>
  rw [← Projectivization.Subspace.mem_submodule_iff _ hv, pglSubspaceMap_mk_submodule,
    Projectivization.PGL.mk_smul_mk, ← Projectivization.Subspace.mem_submodule_iff]
  simp only [Submodule.mem_map, LinearEquiv.coe_coe,
    LinearMap.GeneralLinearGroup.coe_toLinearEquiv]
  constructor
  · rintro ⟨w, hw, hwv⟩
    have hmul : (g⁻¹ • v) = w := by
      change (Matrix.GeneralLinearGroup.toLin g⁻¹ : (Fin 5 → K) →ₗ[K] Fin 5 → K) v = w
      rw [← hwv]
      simpa [inv_mul_cancel, glToLin_one] using LinearMap.congr_fun (glToLin_comp g⁻¹ g) w
    rwa [hmul]
  · intro hv'; refine ⟨g⁻¹ • v, hv', ?_⟩
    change (Matrix.GeneralLinearGroup.toLin g : (Fin 5 → K) →ₗ[K] Fin 5 → K)
      ((Matrix.GeneralLinearGroup.toLin g⁻¹ : (Fin 5 → K) →ₗ[K] Fin 5 → K) v) = v
    simpa [mul_inv_cancel, glToLin_one] using LinearMap.congr_fun (glToLin_comp g g⁻¹) v
/-- `pglSubspaceMap g` preserves the vector-space dimension (`finrank`) of a projective subspace. -/
theorem finrank_pglSubspaceMap (g : PGL(5, K)) (S : Projectivization.Subspace K (Fin 5 → K)) :
    Module.finrank K (pglSubspaceMap g S).submodule = Module.finrank K S.submodule := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  rw [pglSubspaceMap_mk_submodule]; exact LinearEquiv.finrank_map_eq _ _
/-- `pglSubspaceMap g` preserves subspace inclusion. -/
theorem pglSubspaceMap_le_iff (g : PGL(5, K))
    {S₁ S₂ : Projectivization.Subspace K (Fin 5 → K)} :
    pglSubspaceMap g S₁ ≤ pglSubspaceMap g S₂ ↔ S₁ ≤ S₂ := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  rw [← Projectivization.Subspace.submodule.map_rel_iff, pglSubspaceMap_mk_submodule,
    pglSubspaceMap_mk_submodule, Submodule.map_le_map_iff_of_injective
      (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv.injective,
    Projectivization.Subspace.submodule.map_rel_iff]

/-- Scoped action of `PGL(5, K)` on canonical projective lines `Projectivization.Line K (Fin 5 → K)`
within `Papers.arxiv_2511_05454`. -/
noncomputable scoped instance instMulActionPGL5ProjLineP4 :
    MulAction (PGL(5, K)) (Projectivization.Line K (Fin 5 → K)) where
  smul g L :=
    { coe := pglSubspaceMap g L.coe
      isLine' := by
        rw [Projectivization.isLine_iff]
        exact (finrank_pglSubspaceMap g L.coe).trans L.isLine' }
  one_smul L := by ext1; simp [HSMul.hSMul, SMul.smul]
  mul_smul g₁ g₂ L := by ext1; simp [HSMul.hSMul, SMul.smul]

/-- Underlying projective subspace of `g • L` for `g : PGL(5, K)` and `L : ProjLineP4 K`. -/
@[simp] theorem pgl_smul_projLineP4_coe (g : PGL(5, K)) (L : ProjLineP4 K) :
    (g • L).coe = pglSubspaceMap g L.coe := rfl

/-- `PGL(5, K)` preserves skewness of projective lines in $\mathbb{P}^4_K$. -/
@[simp] theorem areSkew_pgl_smul_iff_p4 (g : PGL(5, K)) (L₁ L₂ : ProjLineP4 K) :
    AreSkew (g • L₁) (g • L₂) ↔ AreSkew L₁ L₂ := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  rw [areSkew_def, areSkew_def]
  change Disjoint (pglSubspaceMap (Matrix.ProjGenLinGroup.mk A) L₁.coe).submodule
      (pglSubspaceMap (Matrix.ProjGenLinGroup.mk A) L₂.coe).submodule ↔
    Disjoint L₁.coe.submodule L₂.coe.submodule
  rw [pglSubspaceMap_mk_submodule, pglSubspaceMap_mk_submodule]
  have hinj := (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv.injective
  rw [Submodule.disjoint_def, Submodule.disjoint_def]
  refine ⟨fun h x hx₁ hx₂ ↦
      hinj (by simpa using h _ (Submodule.mem_map_of_mem hx₁) (Submodule.mem_map_of_mem hx₂)), ?_⟩
  rintro h y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hx₁₂⟩; rw [hinj hx₁₂] at hx₂; rw [h x₁ hx₁ hx₂, map_zero]

end PGL5Action

/-! ### Hyperplane Projections and Groupoid in $\mathbb{P}^4_K$ -/

section HyperplaneProjectionsP4

variable {K : Type*} [Field K]

private noncomputable def projP4AuxLinear {U V W : ProjLineP4 K}
    {T : Projectivization.Subspace K (Fin 5 → K)} (hT : Module.finrank K T.submodule = 4)
    (hV : V.coe ≤ T) (hW : W.coe ≤ T) (hU : U.coe ≤ T)
    (hVW : AreSkew V W) :
    U.coe.submodule →ₗ[K] W.coe.submodule :=
  let hVT : V.coe.submodule ≤ T.submodule := Projectivization.Subspace.submodule.monotone hV
  let hWT : W.coe.submodule ≤ T.submodule := Projectivization.Subspace.submodule.monotone hW
  let hUT : U.coe.submodule ≤ T.submodule := Projectivization.Subspace.submodule.monotone hU
  let iW : W.coe.submodule →ₗ[K] T.submodule := Submodule.inclusion hWT
  let iU : U.coe.submodule →ₗ[K] T.submodule := Submodule.inclusion hUT
  let V' : Submodule K T.submodule := V.coe.submodule.comap T.submodule.subtype
  have hcompl : IsCompl (LinearMap.range iW) V' := by
    have hdisj : Disjoint (LinearMap.range iW) V' := by
      rw [Submodule.disjoint_def]
      rintro ⟨x, hx⟩ hW' hV'
      rw [LinearMap.mem_range] at hW'
      obtain ⟨w, hw⟩ := hW'
      have hxW : x ∈ W.coe.submodule := by
        have := congrArg Subtype.val hw
        dsimp [iW] at this
        rw [← this]; exact w.2
      rw [areSkew_def, Submodule.disjoint_def] at hVW
      exact Subtype.ext (hVW x hV' hxW)
    refine ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range iW) V'
    have hW_fin : Module.finrank K (LinearMap.range iW) = 2 := by
      rw [LinearMap.finrank_range_of_inj (Submodule.inclusion_injective hWT), W.isLine']
    have hV_fin : Module.finrank K V' = 2 := by
      let eV : V.coe.submodule ≃ₗ[K] V' :=
        { toFun := fun v ↦ ⟨⟨v.1, hVT v.2⟩, v.2⟩
          invFun := fun v ↦ ⟨v.1.1, v.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      rw [← eV.finrank_eq, V.isLine']
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hW_fin, hV_fin] at hsum
    exact hsum.trans hT.symm
  (LinearMap.linearProjOfIsCompl V' iW (Submodule.inclusion_injective hWT) hcompl).comp iU

private lemma projP4AuxLinear_sub_mem {U V W : ProjLineP4 K}
    {T : Projectivization.Subspace K (Fin 5 → K)} (hT : Module.finrank K T.submodule = 4)
    (hV : V.coe ≤ T) (hW : W.coe ≤ T) (hU : U.coe ≤ T)
    (hVW : AreSkew V W) (u : U.coe.submodule) :
    (u : Fin 5 → K) - (projP4AuxLinear hT hV hW hU hVW u : Fin 5 → K) ∈ V.coe.submodule := by
  have hUT : U.coe.submodule ≤ T.submodule := Projectivization.Subspace.submodule.monotone hU
  have hWT : W.coe.submodule ≤ T.submodule := Projectivization.Subspace.submodule.monotone hW
  have hVT : V.coe.submodule ≤ T.submodule := Projectivization.Subspace.submodule.monotone hV
  have hsup : V.coe.submodule ⊔ W.coe.submodule = T.submodule :=
    hVW.sup_eq_of_le_hyperplane hT hV hW
  have huT : (u : Fin 5 → K) ∈ V.coe.submodule ⊔ W.coe.submodule := hsup ▸ hUT u.2
  obtain ⟨v, hv, w, hw, hvwu⟩ := Submodule.mem_sup.mp huT
  let uT : T.submodule := ⟨u.1, hUT u.2⟩
  let vT : T.submodule := ⟨v, hVT hv⟩
  let wT : W.coe.submodule := ⟨w, hw⟩
  have hdecom : uT = Submodule.inclusion hWT wT + vT := by
    apply Subtype.ext; dsimp [uT, vT, wT]; rw [← hvwu, add_comm]
  have hpi : projP4AuxLinear hT hV hW hU hVW u = wT := by
    dsimp only [projP4AuxLinear, LinearMap.comp_apply]
    change LinearMap.linearProjOfIsCompl _ _ _ _ uT = wT
    rw [hdecom, map_add, LinearMap.linearProjOfIsCompl_apply_left,
      LinearMap.linearProjOfIsCompl_apply_right _ _ _ _ ⟨vT, hv⟩, add_zero]
  rw [hpi]
  change (u : Fin 5 → K) - w ∈ V.coe.submodule
  rw [show (u : Fin 5 → K) - w = v by rw [← hvwu]; ring]
  exact hv

private lemma projP4AuxLinear_eq_of_sub_mem {U V W : ProjLineP4 K}
    {T : Projectivization.Subspace K (Fin 5 → K)} (hT : Module.finrank K T.submodule = 4)
    (hV : V.coe ≤ T) (hW : W.coe ≤ T) (hU : U.coe ≤ T)
    (hVW : AreSkew V W) {u : U.coe.submodule} {w : W.coe.submodule}
    (huw : (u : Fin 5 → K) - (w : Fin 5 → K) ∈ V.coe.submodule) :
    projP4AuxLinear hT hV hW hU hVW u = w := by
  have hUT : U.coe.submodule ≤ T.submodule := Projectivization.Subspace.submodule.monotone hU
  have hWT : W.coe.submodule ≤ T.submodule := Projectivization.Subspace.submodule.monotone hW
  have hVT : V.coe.submodule ≤ T.submodule := Projectivization.Subspace.submodule.monotone hV
  let uT : T.submodule := ⟨u.1, hUT u.2⟩
  let vT : T.submodule := ⟨(u : Fin 5 → K) - w, hVT huw⟩
  have hdecom : uT = Submodule.inclusion hWT w + vT := by
    apply Subtype.ext; dsimp [uT, vT]; ring
  dsimp only [projP4AuxLinear, LinearMap.comp_apply]
  change LinearMap.linearProjOfIsCompl _ _ _ _ uT = w
  rw [hdecom, map_add, LinearMap.linearProjOfIsCompl_apply_left,
    LinearMap.linearProjOfIsCompl_apply_right _ _ _ _ ⟨vT, huw⟩, add_zero]

/-- Linear projection isomorphism `U.coe.submodule ≃ₗ[K] W.coe.submodule` along a skew line `V`
inside a common $3$-dimensional hyperplane `T` (`finrank K T.submodule = 4`). -/
noncomputable def lineP4ProjLinearEquiv {U V W : ProjLineP4 K}
    {T : Projectivization.Subspace K (Fin 5 → K)} (hT : Module.finrank K T.submodule = 4)
    (hU : U.coe ≤ T) (hV : V.coe ≤ T) (hW : W.coe ≤ T)
    (hUV : AreSkew U V) (hVW : AreSkew V W) :
    U.coe.submodule ≃ₗ[K] W.coe.submodule where
  toLinearMap := projP4AuxLinear hT hV hW hU hVW
  invFun := projP4AuxLinear hT hV hU hW hUV.symm
  left_inv u := projP4AuxLinear_eq_of_sub_mem hT hV hU hW hUV.symm (by
    change (projP4AuxLinear hT hV hW hU hVW u : Fin 5 → K) - u ∈ V.coe.submodule
    rw [← neg_sub]
    exact V.coe.submodule.neg_mem (projP4AuxLinear_sub_mem hT hV hW hU hVW u))
  right_inv w := projP4AuxLinear_eq_of_sub_mem hT hV hW hU hVW (by
    rw [← neg_sub]
    exact V.coe.submodule.neg_mem (projP4AuxLinear_sub_mem hT hV hU hW hUV.symm w))

/-- For `u ∈ U.coe.submodule`, `u - lineP4ProjLinearEquiv ... u ∈ V.coe.submodule`. -/
theorem lineP4ProjLinearEquiv_sub_mem {U V W : ProjLineP4 K}
    {T : Projectivization.Subspace K (Fin 5 → K)} (hT : Module.finrank K T.submodule = 4)
    (hU : U.coe ≤ T) (hV : V.coe ≤ T) (hW : W.coe ≤ T)
    (hUV : AreSkew U V) (hVW : AreSkew V W) (u : U.coe.submodule) :
    (u : Fin 5 → K) -
      (lineP4ProjLinearEquiv hT hU hV hW hUV hVW u : Fin 5 → K) ∈ V.coe.submodule :=
  projP4AuxLinear_sub_mem hT hV hW hU hVW u

/-- Uniqueness of `lineP4ProjLinearEquiv`: if `u - w ∈ V.coe.submodule`, then
`lineP4ProjLinearEquiv ... u = w`. -/
theorem lineP4ProjLinearEquiv_eq_of_sub_mem {U V W : ProjLineP4 K}
    {T : Projectivization.Subspace K (Fin 5 → K)} (hT : Module.finrank K T.submodule = 4)
    (hU : U.coe ≤ T) (hV : V.coe ≤ T) (hW : W.coe ≤ T)
    (hUV : AreSkew U V) (hVW : AreSkew V W) {u : U.coe.submodule} {w : W.coe.submodule}
    (huw : (u : Fin 5 → K) - (w : Fin 5 → K) ∈ V.coe.submodule) :
    lineP4ProjLinearEquiv hT hU hV hW hUV hVW u = w :=
  projP4AuxLinear_eq_of_sub_mem hT hV hW hU hVW huw

/-- Inverting `lineP4ProjLinearEquiv` reverses `(U, V, W)` to `(W, V, U)`. -/
theorem lineP4ProjLinearEquiv_symm {U V W : ProjLineP4 K}
    {T : Projectivization.Subspace K (Fin 5 → K)} (hT : Module.finrank K T.submodule = 4)
    (hU : U.coe ≤ T) (hV : V.coe ≤ T) (hW : W.coe ≤ T)
    (hUV : AreSkew U V) (hVW : AreSkew V W) :
    (lineP4ProjLinearEquiv hT hU hV hW hUV hVW).symm =
      lineP4ProjLinearEquiv hT hW hV hU hVW.symm hUV.symm :=
  LinearEquiv.ext fun w ↦ Eq.symm <|
    lineP4ProjLinearEquiv_eq_of_sub_mem hT hW hV hU hVW.symm hUV.symm (by
      have hmem := lineP4ProjLinearEquiv_sub_mem hT hU hV hW hUV hVW
        ((lineP4ProjLinearEquiv hT hU hV hW hUV hVW).symm w)
      rw [LinearEquiv.apply_symm_apply] at hmem
      rw [← neg_sub]
      exact V.coe.submodule.neg_mem hmem)

/-- Projective line projection $\pi_T(U, V, W) : U \xrightarrow{\sim} W$ inside a common
$3$-dimensional hyperplane `T`. -/
noncomputable def lineP4ProjEquiv {U V W : ProjLineP4 K}
    {T : Projectivization.Subspace K (Fin 5 → K)} (hT : Module.finrank K T.submodule = 4)
    (hU : U.coe ≤ T) (hV : V.coe ≤ T) (hW : W.coe ≤ T)
    (hUV : AreSkew U V) (hVW : AreSkew V W) :
    ℙ K U.coe.submodule ≃ ℙ K W.coe.submodule :=
  Projectivization.mapEquiv (lineP4ProjLinearEquiv hT hU hV hW hUV hVW)

/-- Definitional unfolding of `lineP4ProjEquiv`. -/
theorem lineP4ProjEquiv_def {U V W : ProjLineP4 K}
    {T : Projectivization.Subspace K (Fin 5 → K)} (hT : Module.finrank K T.submodule = 4)
    (hU : U.coe ≤ T) (hV : V.coe ≤ T) (hW : W.coe ≤ T)
    (hUV : AreSkew U V) (hVW : AreSkew V W) :
    lineP4ProjEquiv hT hU hV hW hUV hVW =
      Projectivization.mapEquiv (lineP4ProjLinearEquiv hT hU hV hW hUV hVW) := by rfl

/-- Applying `lineP4ProjEquiv` applies `Projectivization.mapEquiv`. -/
@[simp] theorem lineP4ProjEquiv_apply {U V W : ProjLineP4 K}
    {T : Projectivization.Subspace K (Fin 5 → K)} (hT : Module.finrank K T.submodule = 4)
    (hU : U.coe ≤ T) (hV : V.coe ≤ T) (hW : W.coe ≤ T)
    (hUV : AreSkew U V) (hVW : AreSkew V W) (P : ℙ K U.coe.submodule) :
    lineP4ProjEquiv hT hU hV hW hUV hVW P =
      Projectivization.mapEquiv (lineP4ProjLinearEquiv hT hU hV hW hUV hVW) P := by rfl

private lemma subspace_submodule_sup_p4 (A B : Projectivization.Subspace K (Fin 5 → K)) :
    (A ⊔ B).submodule = A.submodule ⊔ B.submodule :=
  OrderIso.map_sup Projectivization.Subspace.submodule A B

/-- Geometric characterization of $\pi_T(U, V, W)(P)$ as the unique point in
$W \cap \overline{P V}$. -/
theorem lineP4ProjEquiv_spec {U V W : ProjLineP4 K}
    {T : Projectivization.Subspace K (Fin 5 → K)} (hT : Module.finrank K T.submodule = 4)
    (hU : U.coe ≤ T) (hV : V.coe ≤ T) (hW : W.coe ≤ T)
    (hUV : AreSkew U V) (hVW : AreSkew V W)
    (P : ℙ K U.coe.submodule) (X : ℙ K (Fin 5 → K)) :
    X ∈ W.coe ⊓ spanPlaneOfPointLine (lineEmbed U P) V ↔
      X = lineEmbed W (lineP4ProjEquiv hT hU hV hW hUV hVW P) := by
  induction P using Projectivization.ind with | h v hv =>
  induction X using Projectivization.ind with | h x hx =>
  let w : W.coe.submodule := lineP4ProjLinearEquiv hT hU hV hW hUV hVW v
  have hw_amb : (w : Fin 5 → K) ≠ 0 := Subtype.coe_injective.ne
    (map_zero (lineP4ProjLinearEquiv hT hU hV hW hUV hVW) ▸
      (lineP4ProjLinearEquiv hT hU hV hW hUV hVW).injective.ne hv)
  rw [show lineEmbed W (lineP4ProjEquiv hT hU hV hW hUV hVW (Projectivization.mk K v hv)) =
      Projectivization.mk K (w : Fin 5 → K) hw_amb by
      rw [lineP4ProjEquiv_apply, Projectivization.mapEquiv_mk, lineEmbed_mk],
    Projectivization.Subspace.mem_inf_iff,
    ← Projectivization.Subspace.mem_submodule_iff W.coe hx,
    ← Projectivization.Subspace.mem_submodule_iff _ hx, spanPlaneOfPointLine_def,
    subspace_submodule_sup_p4, Projectivization.Subspace.submodule_span_singleton,
    lineEmbed_mk, Projectivization.submodule_mk,
    Projectivization.mk_eq_mk_iff K x (w : Fin 5 → K) hx hw_amb]
  constructor
  · rintro ⟨hxW, hxPV⟩
    obtain ⟨v', hv', u', hu', rfl⟩ := Submodule.mem_sup.mp hxPV
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv'
    have hc : c ≠ 0 := by
      rintro rfl; rw [zero_smul, zero_add] at hxW hx
      rw [areSkew_def, Submodule.disjoint_def] at hVW
      exact hx (hVW u' hu' hxW)
    have hval := congrArg Subtype.val
      (lineP4ProjLinearEquiv_eq_of_sub_mem hT hU hV hW hUV hVW
        (w := ⟨c⁻¹ • (c • (v : Fin 5 → K) + u'), W.coe.submodule.smul_mem c⁻¹ hxW⟩) (by
          rw [show (v : Fin 5 → K) - c⁻¹ • (c • (v : Fin 5 → K) + u') = -(c⁻¹ • u') by
            rw [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]; abel]
          exact V.coe.submodule.neg_mem (V.coe.submodule.smul_mem c⁻¹ hu')))
    refine ⟨Units.mk0 c hc, ?_⟩
    dsimp only [w] at hval ⊢
    rw [hval, Units.smul_def, Units.val_mk0, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · rintro ⟨u, hu⟩
    rw [show x = (u : K) • (w : Fin 5 → K) by simpa [Units.smul_def] using hu.symm]
    exact ⟨W.coe.submodule.smul_mem (u : K) w.2, Submodule.smul_mem _ (u : K)
      (Submodule.mem_sup.mpr ⟨(v : Fin 5 → K), Submodule.mem_span_singleton_self _,
        -((v : Fin 5 → K) - (w : Fin 5 → K)),
        V.coe.submodule.neg_mem (lineP4ProjLinearEquiv_sub_mem hT hU hV hW hUV hVW v), by abel⟩)⟩

/-- The hyperplane line projection $\pi_T(U, V, W)$ viewed as a morphism `U ⟶ W` in
`Projectivization.Line K (Fin 5 → K)`. -/
noncomputable def lineP4ProjHom {U V W : ProjLineP4 K}
    {T : Projectivization.Subspace K (Fin 5 → K)} (hT : Module.finrank K T.submodule = 4)
    (hU : U.coe ≤ T) (hV : V.coe ≤ T) (hW : W.coe ≤ T)
    (hUV : AreSkew U V) (hVW : AreSkew V W) : U ⟶ W where
  toEquiv := lineP4ProjEquiv hT hU hV hW hUV hVW
  exists_linearEquiv := ⟨lineP4ProjLinearEquiv hT hU hV hW hUV hVW, rfl⟩
/-- The underlying equivalence of `lineP4ProjHom` is `lineP4ProjEquiv`. -/
@[simp] theorem lineP4ProjHom_toEquiv {U V W : ProjLineP4 K}
    {T : Projectivization.Subspace K (Fin 5 → K)} (hT : Module.finrank K T.submodule = 4)
    (hU : U.coe ≤ T) (hV : V.coe ≤ T) (hW : W.coe ≤ T)
    (hUV : AreSkew U V) (hVW : AreSkew V W) :
    (lineP4ProjHom hT hU hV hW hUV hVW).toEquiv = lineP4ProjEquiv hT hU hV hW hUV hVW := by rfl

private def lineP4HyperplaneGen (ℒ : Set (ProjLineP4 K))
    (ℋ : Set (Projectivization.Subspace K (Fin 5 → K))) (U W : ProjLineP4 K) : Set (U ⟶ W) :=
  {f | (U ∈ ℒ ∧ ∃ h : U = W, f = eqToHom h) ∨
    ∃ V ∈ ℒ, ∃ T ∈ ℋ, ∃ (hT : Module.finrank K T.submodule = 4)
      (hU : U.coe ≤ T) (hV : V.coe ≤ T) (hW : W.coe ≤ T)
      (hUV : AreSkew U V) (hVW : AreSkew V W),
      U ∈ ℒ ∧ W ∈ ℒ ∧ f = lineP4ProjHom hT hU hV hW hUV hVW}
private def fullConfigSubgroupoidP4 (ℒ : Set (ProjLineP4 K)) : Subgroupoid (ProjLineP4 K) where
  arrows c d := { _f | c ∈ ℒ ∧ d ∈ ℒ }
  inv h := ⟨h.2, h.1⟩
  mul h₁ _ h₂ := ⟨h₁.1, h₂.2⟩

/-- The configuration subgroupoid $(\mathcal{L}, \Pi)$ induced by hyperplane projections inside
a specified collection `ℋ` of $3$-dimensional hyperplanes in $\mathbb{P}^4_K$. -/
def lineP4HyperplaneSubgroupoid (ℒ : Set (ProjLineP4 K))
    (ℋ : Set (Projectivization.Subspace K (Fin 5 → K))) : Subgroupoid (ProjLineP4 K) :=
  Subgroupoid.generated (lineP4HyperplaneGen ℒ ℋ)
/-- Universal property of `lineP4HyperplaneSubgroupoid ℒ ℋ`. -/
theorem lineP4HyperplaneSubgroupoid_le {ℒ : Set (ProjLineP4 K)}
    {ℋ : Set (Projectivization.Subspace K (Fin 5 → K))} {S : Subgroupoid (ProjLineP4 K)}
    (hid : ∀ L ∈ ℒ, 𝟙 L ∈ S.arrows L L)
    (hproj : ∀ {U V W : ProjLineP4 K} {T : Projectivization.Subspace K (Fin 5 → K)},
      U ∈ ℒ → V ∈ ℒ → W ∈ ℒ → T ∈ ℋ →
      ∀ (hT : Module.finrank K T.submodule = 4)
        (hU : U.coe ≤ T) (hV : V.coe ≤ T) (hW : W.coe ≤ T)
        (hUV : AreSkew U V) (hVW : AreSkew V W),
        lineP4ProjHom hT hU hV hW hUV hVW ∈ S.arrows U W) :
    lineP4HyperplaneSubgroupoid ℒ ℋ ≤ S := by
  refine sInf_le fun c d f hf ↦ ?_
  rcases hf with ⟨hc, rfl, rfl⟩ | ⟨V, hVℒ, T, hTℋ, hT, hU, hV, hW, hUV, hVW, hUℒ, hWℒ, rfl⟩
  · exact hid c hc
  · exact hproj hUℒ hVℒ hWℒ hTℋ hT hU hV hW hUV hVW
/-- The objects of `lineP4HyperplaneSubgroupoid ℒ ℋ` are precisely the lines in `ℒ`. -/
theorem mem_lineP4HyperplaneSubgroupoid_objs_iff (ℒ : Set (ProjLineP4 K))
    (ℋ : Set (Projectivization.Subspace K (Fin 5 → K))) (L : ProjLineP4 K) :
    L ∈ (lineP4HyperplaneSubgroupoid ℒ ℋ).objs ↔ L ∈ ℒ := by
  refine ⟨fun ⟨γ, hγ⟩ ↦ ((Subgroupoid.le_iff _ (fullConfigSubgroupoidP4 ℒ)).mp
      (sInf_le fun c d f hf ↦ ?_) hγ).1,
    fun hL ↦ ⟨𝟙 L, Subgroupoid.subset_generated _ L L (Or.inl ⟨hL, rfl, rfl⟩)⟩⟩
  rcases hf with ⟨hc, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hc, hd, rfl⟩ <;>
    [exact ⟨hc, hc⟩; exact ⟨hc, hd⟩]
/-- Every hyperplane projection `lineP4ProjHom` with `U, V, W ∈ ℒ` and `T ∈ ℋ` belongs to
`lineP4HyperplaneSubgroupoid ℒ ℋ`. -/
theorem lineP4ProjHom_mem_hyperplaneSubgroupoid {ℒ : Set (ProjLineP4 K)}
    {ℋ : Set (Projectivization.Subspace K (Fin 5 → K))} {U V W : ProjLineP4 K}
    {T : Projectivization.Subspace K (Fin 5 → K)} (hUℒ : U ∈ ℒ) (hVℒ : V ∈ ℒ) (hWℒ : W ∈ ℒ)
    (hTℋ : T ∈ ℋ) (hT : Module.finrank K T.submodule = 4)
    (hU : U.coe ≤ T) (hV : V.coe ≤ T) (hW : W.coe ≤ T)
    (hUV : AreSkew U V) (hVW : AreSkew V W) :
    lineP4ProjHom hT hU hV hW hUV hVW ∈ (lineP4HyperplaneSubgroupoid ℒ ℋ).arrows U W :=
  Subgroupoid.subset_generated _ U W <|
    Or.inr ⟨V, hVℒ, T, hTℋ, hT, hU, hV, hW, hUV, hVW, hUℒ, hWℒ, rfl⟩
/-- Monotonicity of `lineP4HyperplaneSubgroupoid` in the hyperplane set `ℋ`. -/
theorem lineP4HyperplaneSubgroupoid_mono (ℒ : Set (ProjLineP4 K))
    {ℋ₁ ℋ₂ : Set (Projectivization.Subspace K (Fin 5 → K))} (hℋ : ℋ₁ ⊆ ℋ₂) :
    lineP4HyperplaneSubgroupoid ℒ ℋ₁ ≤ lineP4HyperplaneSubgroupoid ℒ ℋ₂ := by
  refine sInf_le_sInf fun S hS c d f hf ↦ hS c d ?_
  rcases hf with h | ⟨V, hVℒ, T, hTℋ, hT, hU, hV, hW, hUV, hVW, hUℒ, hWℒ, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨V, hVℒ, T, hℋ hTℋ, hT, hU, hV, hW, hUV, hVW, hUℒ, hWℒ, rfl⟩
/-- The vertex group $\mathrm{Aut}_{(\mathcal{L}, \Pi)}(L)$ of a hyperplane configuration
subgroupoid at `L ∈ ℒ`. -/
abbrev projP4VertexGroup (ℒ : Set (ProjLineP4 K))
    (ℋ : Set (Projectivization.Subspace K (Fin 5 → K))) {L : ProjLineP4 K} (hL : L ∈ ℒ) :
    Type _ :=
  ↥((lineP4HyperplaneSubgroupoid ℒ ℋ).vertexSubgroup
    ((mem_lineP4HyperplaneSubgroupoid_objs_iff ℒ ℋ L).mpr hL))

end HyperplaneProjectionsP4

/-! ### Parametrized Lines in $\mathbb{P}^4_K$ and $\mathrm{PGL}(2, K)$ Representation -/

section ParametrizedLinesP4

/-- Canonical parametrized projective line $\overline{p_0 p_1}$ in $\mathbb{P}^4_K$. -/
abbrev ParamLineP4 (K : Type*) [Field K] := ParamLine K (Fin 5 → K)

variable {K : Type*} [Field K]

/-- Computing `homToPGL` for a hyperplane projection `lineP4ProjHom` via an explicit `2 × 2`
matrix `M` satisfying `u.p₀ - (M 0 0 • w.p₀ + M 1 0 • w.p₁) ∈ v.line.coe.submodule` and
`u.p₁ - (M 0 1 • w.p₀ + M 1 1 • w.p₁) ∈ v.line.coe.submodule`. -/
theorem homToPGL_lineP4ProjHom_eq_pglOfMat {u v w : ParamLineP4 K}
    {T : Projectivization.Subspace K (Fin 5 → K)} (hT : Module.finrank K T.submodule = 4)
    (hU : u.line.coe ≤ T) (hV : v.line.coe ≤ T) (hW : w.line.coe ≤ T)
    (hUV : AreSkew u.line v.line) (hVW : AreSkew v.line w.line)
    (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det ≠ 0)
    (h0 : u.p₀ - (M 0 0 • w.p₀ + M 1 0 • w.p₁) ∈ v.line.coe.submodule)
    (h1 : u.p₁ - (M 0 1 • w.p₀ + M 1 1 • w.p₁) ∈ v.line.coe.submodule) :
    homToPGL (lineP4ProjHom hT hU hV hW hUV hVW) = pglOfMat M hM := by
  classical
  let gGL : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero M hM
  have hpi_basis : ∀ r : Fin 2 → K,
      lineP4ProjLinearEquiv hT hU hV hW hUV hVW (u.basisEquiv r) =
        w.basisEquiv (M *ᵥ r) := fun r ↦ by
    apply lineP4ProjLinearEquiv_eq_of_sub_mem hT hU hV hW hUV hVW
    simp only [ParamLine.coe_basisEquiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hcomb : (r 0 • u.p₀ + r 1 • u.p₁) -
        ((M 0 0 * r 0 + M 0 1 * r 1) • w.p₀ + (M 1 0 * r 0 + M 1 1 * r 1) • w.p₁) =
        r 0 • (u.p₀ - (M 0 0 • w.p₀ + M 1 0 • w.p₁)) +
          r 1 • (u.p₁ - (M 0 1 • w.p₀ + M 1 1 • w.p₁)) := by ext i; simp; ring
    rw [hcomb]
    exact v.line.coe.submodule.add_mem (v.line.coe.submodule.smul_mem _ h0)
      (v.line.coe.submodule.smul_mem _ h1)
  apply eq_of_smul_eq_smul (α := OnePoint K); intro z; apply w.paramEquiv.injective
  rw [homToPGL_apply, lineP4ProjHom_toEquiv, lineP4ProjEquiv_apply, pglOfMat_def,
    OnePoint.pglMk_smul, ParamLine.paramEquiv_def, ParamLine.paramEquiv_def,
    Equiv.trans_apply, Equiv.trans_apply, OnePoint.equivProjectivization_smul]
  generalize OnePoint.equivProjectivization K z = p
  induction p using Projectivization.ind with | h r hr =>
  rw [Projectivization.smul_mk, Projectivization.mapEquiv_mk, Projectivization.mapEquiv_mk,
    Projectivization.mapEquiv_mk]
  congr 1; exact hpi_basis r

end ParametrizedLinesP4

end Papers.arxiv_2511_05454
