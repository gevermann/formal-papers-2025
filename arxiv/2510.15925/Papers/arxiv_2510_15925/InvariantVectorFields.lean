module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kleyn, "Continuous Group of
   Transformations", arXiv:2510.15925 (v1), https://arxiv.org/abs/2510.15925. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15925.TangentFrames
public import Papers.arxiv_2510_15925.LieGroupShifts
public import Mathlib.Geometry.Manifold.GroupLieAlgebra

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Integrability Equations, Structure Constants, and Invariant Vector Fields (Ch. 6, §§6.2–6.3)

Formalization of Chapter 6, §§6.2–6.3 of Aleks Kleyn, *Continuous Group of Transformations*
(`arXiv:2510.15925v1`): integrability equations (`Lie Diff Eq 01`, `01 1`, `01 2`, `01 8`),
structure terms (`structureTermR`/`L`), Erratum 7 repaired `c`-independent structure brackets
(`structureBracketR`/`L`, `Lie Diff Eq 01 9`, `02 1..7`), invariant vector fields
(`invariantFieldR`/`L`), `C²`/`C³` Lie algebras `LieAlgebraR`/`L` and `invariantFieldSpaceR`/`L`,
anti-isomorphism `lieBracket_R_eq_neg_L` / `lieAlgebraREquivL`, and the Mathlib `GroupLieAlgebra`
bridge (`mulInvariantVectorField_eq_basicMapL`, `lieAlgebraLEquivGroupLieAlgebra`).
-/

@[expose] public section

namespace Papers.arxiv_2510_15925

open Filter Function Set
open scoped Topology Manifold ContDiff

/-! ### Part 1: Domain Helpers and `C³` Regularity on `CoordLieGroup` -/

namespace CoordLieGroup

section Helpers
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ} (G : CoordLieGroup B n)

@[simp] theorem inv_e : G.inv G.e = G.e := by
  simpa [G.mul_one _ (G.inv_mem _ G.e_mem)] using G.inv_mul_cancel G.e G.e_mem
@[simp] theorem inv_inv_coord {a : Fin n → B} (ha : a ∈ G.domain) : G.inv (G.inv a) = a := by
  have ha' := G.inv_mem _ ha
  have h := G.mul_assoc (G.inv (G.inv a)) (G.inv_mem _ ha') (G.inv a) ha' a ha
  rw [G.inv_mul_cancel _ ha', G.one_mul _ ha, G.inv_mul_cancel _ ha,
    G.mul_one _ (G.inv_mem _ ha')] at h
  exact h.symm
@[simp] theorem coordLambdaR_e : G.coordLambdaR G.e = ContinuousLinearMap.id ℝ (Fin n → B) := by
  rw [coordLambdaR_def, G.inv_e, G.coordAR_one G.e_mem]
@[simp] theorem coordLambdaL_e : G.coordLambdaL G.e = ContinuousLinearMap.id ℝ (Fin n → B) := by
  rw [coordLambdaL_def, G.inv_e, G.coordAL_one G.e_mem]
@[simp] theorem fderiv_coordInv_e :
    fderiv ℝ G.inv G.e = -ContinuousLinearMap.id ℝ (Fin n → B) := by
  rw [G.fderiv_coordInv_R G.e_mem, G.inv_e, G.coordPsiL_e, G.coordLambdaR_e,
    ContinuousLinearMap.comp_id]
private theorem diffAt_of_cd1 {f : (Fin n → B) → (Fin n → B) →L[ℝ] (Fin n → B)}
    (hf : ContDiffOn ℝ 1 f G.domain) {a : Fin n → B} (ha : a ∈ G.domain) :
    DifferentiableAt ℝ f a :=
  (hf.differentiableOn one_ne_zero).differentiableAt (G.open_domain.mem_nhds ha)
theorem differentiableAt_coordPsiR {a : Fin n → B} (ha : a ∈ G.domain) :
    DifferentiableAt ℝ G.coordPsiR a := diffAt_of_cd1 G G.contDiffOn_coordPsiR ha
theorem differentiableAt_coordPsiL {a : Fin n → B} (ha : a ∈ G.domain) :
    DifferentiableAt ℝ G.coordPsiL a := diffAt_of_cd1 G G.contDiffOn_coordPsiL ha
theorem differentiableAt_coordLambdaR {a : Fin n → B} (ha : a ∈ G.domain) :
    DifferentiableAt ℝ G.coordLambdaR a := diffAt_of_cd1 G G.contDiffOn_coordLambdaR ha
theorem differentiableAt_coordLambdaL {a : Fin n → B} (ha : a ∈ G.domain) :
    DifferentiableAt ℝ G.coordLambdaL a := diffAt_of_cd1 G G.contDiffOn_coordLambdaL ha
end Helpers

/-- `C³` regularity hypothesis on a `CoordLieGroup`, needed for the Jacobi identity (`C²`
invariant vector fields via `ContDiffOn ℝ 3` multiplication). -/
class IsC3 {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ}
    (G : CoordLieGroup B n) : Prop where
  /-- Multiplication is `C³` on `G.domain ×ˢ G.domain`. -/
  contDiffOn_mul_three : ContDiffOn ℝ 3 (Function.uncurry G.mul) (G.domain ×ˢ G.domain)

section C3Regularity
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ} (G : CoordLieGroup B n)
  [G.IsC3]

theorem contDiffOn_coordAR_prod_two : ContDiffOn ℝ 2
    (fun p : (Fin n → B) × (Fin n → B) ↦ G.coordAR p.1 p.2) (G.domain ×ˢ G.domain) := by
  simp_rw [coordAR_def]
  exact (IsC3.contDiffOn_mul_three (G := G) : ContDiffOn ℝ (2 + 1) (Function.uncurry G.mul)
    (G.domain ×ˢ G.domain)).fderiv_left (f := G.mul) (n := 2) G.open_domain
theorem contDiffOn_coordAL_prod_two : ContDiffOn ℝ 2
    (fun p : (Fin n → B) × (Fin n → B) ↦ G.coordAL p.1 p.2) (G.domain ×ˢ G.domain) := by
  simp_rw [coordAL_def]
  exact (IsC3.contDiffOn_mul_three (G := G) : ContDiffOn ℝ (2 + 1) (Function.uncurry G.mul)
    (G.domain ×ˢ G.domain)).fderiv_right (f := G.mul) (n := 2) G.open_domain
theorem contDiffOn_coordPsiR_two : ContDiffOn ℝ 2 G.coordPsiR G.domain :=
  G.contDiffOn_coordAR_prod_two.comp (contDiffOn_const.prodMk contDiffOn_id)
    fun _ hb ↦ ⟨G.e_mem, hb⟩
theorem contDiffOn_coordPsiL_two : ContDiffOn ℝ 2 G.coordPsiL G.domain :=
  G.contDiffOn_coordAL_prod_two.comp (contDiffOn_id.prodMk contDiffOn_const)
    fun _ hb ↦ ⟨hb, G.e_mem⟩
theorem contDiffAt_coordPsiR_two {a : Fin n → B} (ha : a ∈ G.domain) :
    ContDiffAt ℝ 2 G.coordPsiR a :=
  G.contDiffOn_coordPsiR_two.contDiffAt (G.open_domain.mem_nhds ha)
theorem contDiffAt_coordPsiL_two {a : Fin n → B} (ha : a ∈ G.domain) :
    ContDiffAt ℝ 2 G.coordPsiL a :=
  G.contDiffOn_coordPsiL_two.contDiffAt (G.open_domain.mem_nhds ha)
theorem contDiffOn_coordLambdaR_two : ContDiffOn ℝ 2 G.coordLambdaR G.domain :=
  G.contDiffOn_coordAR_prod_two.comp (contDiffOn_id.prodMk G.contDiffOn_inv)
    fun a ha ↦ ⟨ha, G.inv_mem a ha⟩
theorem contDiffOn_coordLambdaL_two : ContDiffOn ℝ 2 G.coordLambdaL G.domain :=
  G.contDiffOn_coordAL_prod_two.comp (G.contDiffOn_inv.prodMk contDiffOn_id)
    fun a ha ↦ ⟨G.inv_mem a ha, ha⟩
/-- Automatic `C³` upgrade of `G.inv` from `C²` inversion and `C³` multiplication. -/
theorem contDiffOn_inv_three : ContDiffOn ℝ 3 G.inv G.domain :=
  (contDiffOn_succ_iff_fderiv_of_isOpen (n := 2) G.open_domain).2
    ⟨G.contDiffOn_inv.differentiableOn (by norm_num), by simp,
      ((G.contDiffOn_coordPsiL_two.comp G.contDiffOn_inv fun _ ha ↦ G.inv_mem _ ha).clm_comp
        G.contDiffOn_coordLambdaR_two).neg.congr fun _ ha ↦ G.fderiv_coordInv_R ha⟩
end C3Regularity

instance additive_isC3 {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (n : ℕ) :
    (additive B n).IsC3 := ⟨(contDiff_fst.add contDiff_snd).contDiffOn⟩
theorem ofLieGroup_isC3 {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ}
    [Group (Fin n → B)] [LieGroup 𝓘(ℝ, Fin n → B) 2 (Fin n → B)]
    [LieGroup 𝓘(ℝ, Fin n → B) (minSmoothness ℝ 3) (Fin n → B)] :
    (ofLieGroup (B := B) (n := n)).IsC3 := by
  have h := contMDiff_mul (I := 𝓘(ℝ, Fin n → B)) (n := minSmoothness ℝ 3) (G := Fin n → B)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff,
    minSmoothness_of_isRCLikeNormedField] at h
  exact ⟨h.contDiffOn⟩
theorem toLieGroup_three {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ}
    (G : CoordLieGroup B n) (huniv : G.domain = Set.univ) [G.IsC3] :
    let _ := G.toGroup huniv
    LieGroup 𝓘(ℝ, Fin n → B) (minSmoothness ℝ 3) (Fin n → B) := by
  let _ := G.toGroup huniv
  refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff,
      minSmoothness_of_isRCLikeNormedField, ← contDiffOn_univ, ← univ_prod_univ, ← huniv]
    exact IsC3.contDiffOn_mul_three
  · rw [contMDiff_iff_contDiff, minSmoothness_of_isRCLikeNormedField]
    exact contDiffOn_univ.1 (huniv ▸ G.contDiffOn_inv_three)

end CoordLieGroup

/-! ### Part 2: Integrability Equations (`Lie Diff Eq 01`, `01 1`, `01 2`, `01 8`) -/

section IntegrabilityEquations
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ} (G : CoordLieGroup B n)

/-- Coordinate `Lie Diff Eq 01` (right shift): `D_x(x * b)(a) = ψ_R(a * b) ∘ λ_R(a)`. -/
theorem lieDiffEq01R {a b : Fin n → B} (ha : a ∈ G.domain) (hb : b ∈ G.domain) :
    fderiv ℝ (fun x ↦ G.mul x b) a = (G.coordPsiR (G.mul a b)).comp (G.coordLambdaR a) := by
  rw [← G.coordAR_def, G.coordAR_eq_coordPsiR_comp_coordLambdaR ha hb]
/-- Coordinate `Lie Diff Eq 01` (left shift): `D_x(b * x)(a) = ψ_L(b * a) ∘ λ_L(a)`. -/
theorem lieDiffEq01L {b a : Fin n → B} (hb : b ∈ G.domain) (ha : a ∈ G.domain) :
    fderiv ℝ (fun x ↦ G.mul b x) a = (G.coordPsiL (G.mul b a)).comp (G.coordLambdaL a) := by
  rw [← G.coordAL_def, G.coordAL_eq_coordPsiL_comp_coordLambdaL hb ha]

private theorem fderiv_comp_symm_eq {g : (Fin n → B) → (Fin n → B)}
    {Ψ Λ : (Fin n → B) → (Fin n → B) →L[ℝ] (Fin n → B)} {a : Fin n → B}
    (hg : ContDiffAt ℝ 2 g a) (hΨ : DifferentiableAt ℝ Ψ (g a))
    (hΛ : DifferentiableAt ℝ Λ a) (hev : fderiv ℝ g =ᶠ[𝓝 a] fun x ↦ (Ψ (g x)).comp (Λ x))
    (h₁ h₂ : Fin n → B) :
    fderiv ℝ Ψ (g a) (fderiv ℝ g a h₁) (Λ a h₂) + Ψ (g a) (fderiv ℝ Λ a h₁ h₂) =
      fderiv ℝ Ψ (g a) (fderiv ℝ g a h₂) (Λ a h₁) + Ψ (g a) (fderiv ℝ Λ a h₂ h₁) := by
  have hsymm := TauCeti.fderiv_fderiv_apply_comm hg
    (by rw [minSmoothness_of_isRCLikeNormedField]) h₂ h₁
  have hdf := (hg.hasFDerivAt_fderiv (by norm_num)).differentiableAt
  have hcomp : fderiv ℝ (fun x ↦ (Ψ (g x)).comp (Λ x)) a = _ :=
    ((hΨ.hasFDerivAt.comp a (hg.differentiableAt two_ne_zero).hasFDerivAt).clm_comp
      hΛ.hasFDerivAt).fderiv
  have heval (u v : Fin n → B) : fderiv ℝ (fderiv ℝ g) a u v =
      fderiv ℝ Ψ (g a) (fderiv ℝ g a u) (Λ a v) + Ψ (g a) (fderiv ℝ Λ a u v) := by
    rw [hev.fderiv_eq, hcomp]; simp [add_comm]
  simpa [heval] using
    ((fderiv_clm_apply hdf h₂).2 h₁).symm.trans (hsymm.trans ((fderiv_clm_apply hdf h₁).2 h₂))

/-- Integrability condition `Lie Diff Eq 01 1` (right shift). -/
theorem lieDiffEq01_1_R {a b : Fin n → B} (ha : a ∈ G.domain) (hb : b ∈ G.domain)
    (h₁ h₂ : Fin n → B) : let c := G.mul a b
    fderiv ℝ G.coordPsiR c (fderiv ℝ (fun x ↦ G.mul x b) a h₁) (G.coordLambdaR a h₂) +
        G.coordPsiR c (fderiv ℝ G.coordLambdaR a h₁ h₂) =
      fderiv ℝ G.coordPsiR c (fderiv ℝ (fun x ↦ G.mul x b) a h₂) (G.coordLambdaR a h₁) +
        G.coordPsiR c (fderiv ℝ G.coordLambdaR a h₂ h₁) :=
  fderiv_comp_symm_eq ((G.contDiffOn_mul.comp (contDiffOn_id.prodMk contDiffOn_const)
      fun _ hx ↦ ⟨hx, hb⟩).contDiffAt (G.open_domain.mem_nhds ha))
    (G.differentiableAt_coordPsiR (G.mul_mem a ha b hb)) (G.differentiableAt_coordLambdaR ha)
    (eventuallyEq_of_mem (G.open_domain.mem_nhds ha) fun _ hx ↦ lieDiffEq01R G hx hb) h₁ h₂
/-- Integrability condition `Lie Diff Eq 01 1` (left shift). -/
theorem lieDiffEq01_1_L {b a : Fin n → B} (hb : b ∈ G.domain) (ha : a ∈ G.domain)
    (h₁ h₂ : Fin n → B) : let c := G.mul b a
    fderiv ℝ G.coordPsiL c (fderiv ℝ (fun x ↦ G.mul b x) a h₁) (G.coordLambdaL a h₂) +
        G.coordPsiL c (fderiv ℝ G.coordLambdaL a h₁ h₂) =
      fderiv ℝ G.coordPsiL c (fderiv ℝ (fun x ↦ G.mul b x) a h₂) (G.coordLambdaL a h₁) +
        G.coordPsiL c (fderiv ℝ G.coordLambdaL a h₂ h₁) :=
  fderiv_comp_symm_eq ((G.contDiffOn_mul.comp (contDiffOn_const.prodMk contDiffOn_id)
      fun _ hx ↦ ⟨hb, hx⟩).contDiffAt (G.open_domain.mem_nhds ha))
    (G.differentiableAt_coordPsiL (G.mul_mem b hb a ha)) (G.differentiableAt_coordLambdaL ha)
    (eventuallyEq_of_mem (G.open_domain.mem_nhds ha) fun _ hx ↦ lieDiffEq01L G hb hx) h₁ h₂
/-- Integrability equation `Lie Diff Eq 01 2` (right shift). -/
theorem lieDiffEq01_2_R {a b : Fin n → B} (ha : a ∈ G.domain) (hb : b ∈ G.domain)
    (h₁ h₂ : Fin n → B) : let c := G.mul a b
    fderiv ℝ G.coordPsiR c (G.coordPsiR c (G.coordLambdaR a h₁)) (G.coordLambdaR a h₂) -
        fderiv ℝ G.coordPsiR c (G.coordPsiR c (G.coordLambdaR a h₂)) (G.coordLambdaR a h₁) =
      G.coordPsiR c (fderiv ℝ G.coordLambdaR a h₂ h₁ - fderiv ℝ G.coordLambdaR a h₁ h₂) := by
  dsimp only; have h1 := lieDiffEq01_1_R G ha hb h₁ h₂
  simp only [lieDiffEq01R G ha hb, ContinuousLinearMap.comp_apply] at h1
  rw [map_sub, sub_eq_sub_iff_add_eq_add, add_comm (G.coordPsiR (G.mul a b) _)]; exact h1
/-- Integrability equation `Lie Diff Eq 01 2` (left shift). -/
theorem lieDiffEq01_2_L {b a : Fin n → B} (hb : b ∈ G.domain) (ha : a ∈ G.domain)
    (h₁ h₂ : Fin n → B) : let c := G.mul b a
    fderiv ℝ G.coordPsiL c (G.coordPsiL c (G.coordLambdaL a h₁)) (G.coordLambdaL a h₂) -
        fderiv ℝ G.coordPsiL c (G.coordPsiL c (G.coordLambdaL a h₂)) (G.coordLambdaL a h₁) =
      G.coordPsiL c (fderiv ℝ G.coordLambdaL a h₂ h₁ - fderiv ℝ G.coordLambdaL a h₁ h₂) := by
  dsimp only; have h1 := lieDiffEq01_1_L G hb ha h₁ h₂
  simp only [lieDiffEq01L G hb ha, ContinuousLinearMap.comp_apply] at h1
  rw [map_sub, sub_eq_sub_iff_add_eq_add, add_comm (G.coordPsiL (G.mul b a) _)]; exact h1
/-- Integrability equation `Lie Diff Eq 01 8` (right shift). -/
theorem lieDiffEq01_8_R {a b : Fin n → B} (ha : a ∈ G.domain) (hb : b ∈ G.domain)
    (h₁ h₂ : Fin n → B) : let c := G.mul a b
    G.coordLambdaR c (fderiv ℝ G.coordPsiR c (G.coordPsiR c (G.coordLambdaR a h₁))
          (G.coordLambdaR a h₂) -
        fderiv ℝ G.coordPsiR c (G.coordPsiR c (G.coordLambdaR a h₂)) (G.coordLambdaR a h₁)) =
      fderiv ℝ G.coordLambdaR a h₂ h₁ - fderiv ℝ G.coordLambdaR a h₁ h₂ := by
  simpa [G.coordLambdaR_coordPsiR (G.mul_mem a ha b hb)] using
    congrArg (G.coordLambdaR (G.mul a b)) (lieDiffEq01_2_R G ha hb h₁ h₂)
/-- Integrability equation `Lie Diff Eq 01 8` (left shift). -/
theorem lieDiffEq01_8_L {b a : Fin n → B} (hb : b ∈ G.domain) (ha : a ∈ G.domain)
    (h₁ h₂ : Fin n → B) : let c := G.mul b a
    G.coordLambdaL c (fderiv ℝ G.coordPsiL c (G.coordPsiL c (G.coordLambdaL a h₁))
          (G.coordLambdaL a h₂) -
        fderiv ℝ G.coordPsiL c (G.coordPsiL c (G.coordLambdaL a h₂)) (G.coordLambdaL a h₁)) =
      fderiv ℝ G.coordLambdaL a h₂ h₁ - fderiv ℝ G.coordLambdaL a h₁ h₂ := by
  simpa [G.coordLambdaL_coordPsiL (G.mul_mem b hb a ha)] using
    congrArg (G.coordLambdaL (G.mul b a)) (lieDiffEq01_2_L G hb ha h₁ h₂)

end IntegrabilityEquations

/-! ### Part 3: Structure Term `R(c)` and Repaired `c`-Independent Structure Bracket `C(c)` -/

section StructureConstants
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ} (G : CoordLieGroup B n)

/-- Right structure term `R_R(c)` (`Kleyn §6.2, Lie Diff Eq 01 9`). -/
noncomputable def structureTermR (c v₀ w₀ : Fin n → B) : Fin n → B :=
  G.coordLambdaR c (fderiv ℝ G.coordPsiR c (G.coordPsiR c w₀) v₀)
theorem structureTermR_def (c v₀ w₀ : Fin n → B) : structureTermR G c v₀ w₀ =
    G.coordLambdaR c (fderiv ℝ G.coordPsiR c (G.coordPsiR c w₀) v₀) := rfl
/-- Left structure term `R_L(c)` (`Kleyn §6.2, Lie Diff Eq 01 9`). -/
noncomputable def structureTermL (c v₀ w₀ : Fin n → B) : Fin n → B :=
  G.coordLambdaL c (fderiv ℝ G.coordPsiL c (G.coordPsiL c w₀) v₀)
theorem structureTermL_def (c v₀ w₀ : Fin n → B) : structureTermL G c v₀ w₀ =
    G.coordLambdaL c (fderiv ℝ G.coordPsiL c (G.coordPsiL c w₀) v₀) := rfl
/-- Repaired right structure bracket `C_R(c)` (`Kleyn §6.2, Lie Diff Eq 02 5`). -/
noncomputable def structureBracketR (c v₀ w₀ : Fin n → B) : Fin n → B :=
  structureTermR G c w₀ v₀ - structureTermR G c v₀ w₀
theorem structureBracketR_def (c v₀ w₀ : Fin n → B) :
    structureBracketR G c v₀ w₀ = structureTermR G c w₀ v₀ - structureTermR G c v₀ w₀ := rfl
/-- Repaired left structure bracket `C_L(c)` (`Kleyn §6.2, Lie Diff Eq 02 5`). -/
noncomputable def structureBracketL (c v₀ w₀ : Fin n → B) : Fin n → B :=
  structureTermL G c w₀ v₀ - structureTermL G c v₀ w₀
theorem structureBracketL_def (c v₀ w₀ : Fin n → B) :
    structureBracketL G c v₀ w₀ = structureTermL G c w₀ v₀ - structureTermL G c v₀ w₀ := rfl

theorem structureTermR_add_left (c v₁ v₂ w₀ : Fin n → B) : structureTermR G c (v₁ + v₂) w₀ =
    structureTermR G c v₁ w₀ + structureTermR G c v₂ w₀ := by simp [structureTermR_def, map_add]
theorem structureTermR_add_right (c v₀ w₁ w₂ : Fin n → B) : structureTermR G c v₀ (w₁ + w₂) =
    structureTermR G c v₀ w₁ + structureTermR G c v₀ w₂ := by simp [structureTermR_def, map_add]
theorem structureTermR_smul_left (c : Fin n → B) (r : ℝ) (v₀ w₀ : Fin n → B) :
    structureTermR G c (r • v₀) w₀ = r • structureTermR G c v₀ w₀ := by
  simp [structureTermR_def, map_smul]
theorem structureTermR_smul_right (c : Fin n → B) (r : ℝ) (v₀ w₀ : Fin n → B) :
    structureTermR G c v₀ (r • w₀) = r • structureTermR G c v₀ w₀ := by
  simp [structureTermR_def, map_smul]
theorem structureTermL_add_left (c v₁ v₂ w₀ : Fin n → B) : structureTermL G c (v₁ + v₂) w₀ =
    structureTermL G c v₁ w₀ + structureTermL G c v₂ w₀ := by simp [structureTermL_def, map_add]
theorem structureTermL_add_right (c v₀ w₁ w₂ : Fin n → B) : structureTermL G c v₀ (w₁ + w₂) =
    structureTermL G c v₀ w₁ + structureTermL G c v₀ w₂ := by simp [structureTermL_def, map_add]
theorem structureTermL_smul_left (c : Fin n → B) (r : ℝ) (v₀ w₀ : Fin n → B) :
    structureTermL G c (r • v₀) w₀ = r • structureTermL G c v₀ w₀ := by
  simp [structureTermL_def, map_smul]
theorem structureTermL_smul_right (c : Fin n → B) (r : ℝ) (v₀ w₀ : Fin n → B) :
    structureTermL G c v₀ (r • w₀) = r • structureTermL G c v₀ w₀ := by
  simp [structureTermL_def, map_smul]

theorem structureBracketR_add_left (c v₁ v₂ w₀ : Fin n → B) :
    structureBracketR G c (v₁ + v₂) w₀ =
      structureBracketR G c v₁ w₀ + structureBracketR G c v₂ w₀ := by
  simp only [structureBracketR_def, structureTermR_add_left, structureTermR_add_right]; abel
theorem structureBracketR_add_right (c v₀ w₁ w₂ : Fin n → B) :
    structureBracketR G c v₀ (w₁ + w₂) =
      structureBracketR G c v₀ w₁ + structureBracketR G c v₀ w₂ := by
  simp only [structureBracketR_def, structureTermR_add_left, structureTermR_add_right]; abel
theorem structureBracketR_smul_left (c : Fin n → B) (r : ℝ) (v₀ w₀ : Fin n → B) :
    structureBracketR G c (r • v₀) w₀ = r • structureBracketR G c v₀ w₀ := by
  simp [structureBracketR_def, structureTermR_smul_left, structureTermR_smul_right, smul_sub]
theorem structureBracketR_smul_right (c : Fin n → B) (r : ℝ) (v₀ w₀ : Fin n → B) :
    structureBracketR G c v₀ (r • w₀) = r • structureBracketR G c v₀ w₀ := by
  simp [structureBracketR_def, structureTermR_smul_left, structureTermR_smul_right, smul_sub]
@[simp] theorem structureBracketR_self (c v₀ : Fin n → B) :
    structureBracketR G c v₀ v₀ = 0 := sub_self _
theorem structureBracketR_antisymm (c v₀ w₀ : Fin n → B) :
    structureBracketR G c v₀ w₀ = -structureBracketR G c w₀ v₀ := (neg_sub _ _).symm

theorem structureBracketL_add_left (c v₁ v₂ w₀ : Fin n → B) :
    structureBracketL G c (v₁ + v₂) w₀ =
      structureBracketL G c v₁ w₀ + structureBracketL G c v₂ w₀ := by
  simp only [structureBracketL_def, structureTermL_add_left, structureTermL_add_right]; abel
theorem structureBracketL_add_right (c v₀ w₁ w₂ : Fin n → B) :
    structureBracketL G c v₀ (w₁ + w₂) =
      structureBracketL G c v₀ w₁ + structureBracketL G c v₀ w₂ := by
  simp only [structureBracketL_def, structureTermL_add_left, structureTermL_add_right]; abel
theorem structureBracketL_smul_left (c : Fin n → B) (r : ℝ) (v₀ w₀ : Fin n → B) :
    structureBracketL G c (r • v₀) w₀ = r • structureBracketL G c v₀ w₀ := by
  simp [structureBracketL_def, structureTermL_smul_left, structureTermL_smul_right, smul_sub]
theorem structureBracketL_smul_right (c : Fin n → B) (r : ℝ) (v₀ w₀ : Fin n → B) :
    structureBracketL G c v₀ (r • w₀) = r • structureBracketL G c v₀ w₀ := by
  simp [structureBracketL_def, structureTermL_smul_left, structureTermL_smul_right, smul_sub]
@[simp] theorem structureBracketL_self (c v₀ : Fin n → B) :
    structureBracketL G c v₀ v₀ = 0 := sub_self _
theorem structureBracketL_antisymm (c v₀ w₀ : Fin n → B) :
    structureBracketL G c v₀ w₀ = -structureBracketL G c w₀ v₀ := (neg_sub _ _).symm

/-- General equation `Lie Diff Eq 02 1`–`02 3` (right shift). -/
theorem lieDiffEq02_1_R {a b : Fin n → B} (ha : a ∈ G.domain) (hb : b ∈ G.domain)
    (h₁ h₂ : Fin n → B) :
    structureBracketR G (G.mul a b) (G.coordLambdaR a h₁) (G.coordLambdaR a h₂) =
      fderiv ℝ G.coordLambdaR a h₂ h₁ - fderiv ℝ G.coordLambdaR a h₁ h₂ := by
  rw [structureBracketR_def, structureTermR_def, structureTermR_def, ← map_sub]
  exact lieDiffEq01_8_R G ha hb h₁ h₂
/-- General equation `Lie Diff Eq 02 1`–`02 3` (left shift). -/
theorem lieDiffEq02_1_L {b a : Fin n → B} (hb : b ∈ G.domain) (ha : a ∈ G.domain)
    (h₁ h₂ : Fin n → B) :
    structureBracketL G (G.mul b a) (G.coordLambdaL a h₁) (G.coordLambdaL a h₂) =
      fderiv ℝ G.coordLambdaL a h₂ h₁ - fderiv ℝ G.coordLambdaL a h₁ h₂ := by
  rw [structureBracketL_def, structureTermL_def, structureTermL_def, ← map_sub]
  exact lieDiffEq01_8_L G hb ha h₁ h₂
/-- Equation `Lie Diff Eq 02 4` (right shift). -/
theorem lieDiffEq02_4_R {a b : Fin n → B} (ha : a ∈ G.domain) (hb : b ∈ G.domain)
    (v₀ w₀ : Fin n → B) : structureBracketR G (G.mul a b) v₀ w₀ =
      fderiv ℝ G.coordLambdaR a (G.coordPsiR a w₀) (G.coordPsiR a v₀) -
        fderiv ℝ G.coordLambdaR a (G.coordPsiR a v₀) (G.coordPsiR a w₀) := by
  simpa [G.coordLambdaR_coordPsiR ha] using
    lieDiffEq02_1_R G ha hb (G.coordPsiR a v₀) (G.coordPsiR a w₀)
/-- Equation `Lie Diff Eq 02 4` (left shift). -/
theorem lieDiffEq02_4_L {b a : Fin n → B} (hb : b ∈ G.domain) (ha : a ∈ G.domain)
    (v₀ w₀ : Fin n → B) : structureBracketL G (G.mul b a) v₀ w₀ =
      fderiv ℝ G.coordLambdaL a (G.coordPsiL a w₀) (G.coordPsiL a v₀) -
        fderiv ℝ G.coordLambdaL a (G.coordPsiL a v₀) (G.coordPsiL a w₀) := by
  simpa [G.coordLambdaL_coordPsiL ha] using
    lieDiffEq02_1_L G hb ha (G.coordPsiL a v₀) (G.coordPsiL a w₀)

/-- Exact formula at `G.e` for `structureBracketR G c v₀ w₀` (`c ∈ G.domain`). -/
theorem structureBracketR_eq_at_e {c : Fin n → B} (hc : c ∈ G.domain) (v₀ w₀ : Fin n → B) :
    structureBracketR G c v₀ w₀ =
      fderiv ℝ G.coordLambdaR G.e w₀ v₀ - fderiv ℝ G.coordLambdaR G.e v₀ w₀ := by
  simpa [G.one_mul c hc, G.coordPsiR_e] using lieDiffEq02_4_R G G.e_mem hc v₀ w₀
/-- Repaired Erratum 7 (`Lie Diff Eq 02 5`–`02 7`, right shift): `c`-independence on `G.domain`. -/
theorem structureBracketR_const {c : Fin n → B} (hc : c ∈ G.domain) (v₀ w₀ : Fin n → B) :
    structureBracketR G c v₀ w₀ = structureBracketR G G.e v₀ w₀ := by
  rw [structureBracketR_eq_at_e G hc, structureBracketR_eq_at_e G G.e_mem]
/-- Exact formula at `G.e` for `structureBracketL G c v₀ w₀` (`c ∈ G.domain`). -/
theorem structureBracketL_eq_at_e {c : Fin n → B} (hc : c ∈ G.domain) (v₀ w₀ : Fin n → B) :
    structureBracketL G c v₀ w₀ =
      fderiv ℝ G.coordLambdaL G.e w₀ v₀ - fderiv ℝ G.coordLambdaL G.e v₀ w₀ := by
  simpa [G.mul_one c hc, G.coordPsiL_e] using lieDiffEq02_4_L G hc G.e_mem v₀ w₀
/-- Repaired Erratum 7 (`Lie Diff Eq 02 5`–`02 7`, left shift): `c`-independence on `G.domain`. -/
theorem structureBracketL_const {c : Fin n → B} (hc : c ∈ G.domain) (v₀ w₀ : Fin n → B) :
    structureBracketL G c v₀ w₀ = structureBracketL G G.e v₀ w₀ := by
  rw [structureBracketL_eq_at_e G hc, structureBracketL_eq_at_e G G.e_mem]
/-- Derivative rule `left-invariant vector a 4` (right shift). -/
theorem coordPsiR_deriv_rule {c : Fin n → B} (hc : c ∈ G.domain) (v₀ w₀ : Fin n → B) :
    fderiv ℝ G.coordPsiR c (G.coordPsiR c w₀) v₀ = G.coordPsiR c (structureTermR G c v₀ w₀) := by
  rw [structureTermR_def, G.coordPsiR_coordLambdaR hc]
/-- Derivative rule `left-invariant vector a 4` (left shift). -/
theorem coordPsiL_deriv_rule {c : Fin n → B} (hc : c ∈ G.domain) (v₀ w₀ : Fin n → B) :
    fderiv ℝ G.coordPsiL c (G.coordPsiL c w₀) v₀ = G.coordPsiL c (structureTermL G c v₀ w₀) := by
  rw [structureTermL_def, G.coordPsiL_coordLambdaL hc]
/-- Equation `Lie Diff Eq 02 7` (right shift). -/
theorem lieDiffEq02_7_R {c : Fin n → B} (hc : c ∈ G.domain) (v₀ w₀ : Fin n → B) :
    fderiv ℝ G.coordPsiR c (G.coordPsiR c v₀) w₀ - fderiv ℝ G.coordPsiR c (G.coordPsiR c w₀) v₀ =
      G.coordPsiR c (structureBracketR G G.e v₀ w₀) := by
  rw [coordPsiR_deriv_rule G hc w₀ v₀, coordPsiR_deriv_rule G hc v₀ w₀, ← map_sub,
    ← structureBracketR_def, structureBracketR_const G hc]
/-- Equation `Lie Diff Eq 02 7` (left shift). -/
theorem lieDiffEq02_7_L {c : Fin n → B} (hc : c ∈ G.domain) (v₀ w₀ : Fin n → B) :
    fderiv ℝ G.coordPsiL c (G.coordPsiL c v₀) w₀ - fderiv ℝ G.coordPsiL c (G.coordPsiL c w₀) v₀ =
      G.coordPsiL c (structureBracketL G G.e v₀ w₀) := by
  rw [coordPsiL_deriv_rule G hc w₀ v₀, coordPsiL_deriv_rule G hc v₀ w₀, ← map_sub,
    ← structureBracketL_def, structureBracketL_const G hc]

theorem structureTermR_eq_sum_single (c v₀ w₀ : Fin n → B) : structureTermR G c v₀ w₀ =
    ∑ j : Fin n, ∑ t : Fin n, structureTermR G c (Pi.single j (v₀ j)) (Pi.single t (w₀ t)) := by
  conv_lhs => rw [← Finset.univ_sum_single v₀, ← Finset.univ_sum_single w₀]
  simp only [structureTermR_def, map_sum, sum_apply]
theorem structureTermL_eq_sum_single (c v₀ w₀ : Fin n → B) : structureTermL G c v₀ w₀ =
    ∑ j : Fin n, ∑ t : Fin n, structureTermL G c (Pi.single j (v₀ j)) (Pi.single t (w₀ t)) := by
  conv_lhs => rw [← Finset.univ_sum_single v₀, ← Finset.univ_sum_single w₀]
  simp only [structureTermL_def, map_sum, sum_apply]
theorem structureBracketR_eq_sum_single (c v₀ w₀ : Fin n → B) : structureBracketR G c v₀ w₀ =
    ∑ j : Fin n, ∑ t : Fin n,
      structureBracketR G c (Pi.single j (v₀ j)) (Pi.single t (w₀ t)) := by
  conv_lhs => rw [← Finset.univ_sum_single v₀, ← Finset.univ_sum_single w₀]
  simp only [structureBracketR_def, structureTermR_def, map_sum, sum_apply,
    Finset.sum_sub_distrib]; rw [Finset.sum_comm]
theorem structureBracketL_eq_sum_single (c v₀ w₀ : Fin n → B) : structureBracketL G c v₀ w₀ =
    ∑ j : Fin n, ∑ t : Fin n,
      structureBracketL G c (Pi.single j (v₀ j)) (Pi.single t (w₀ t)) := by
  conv_lhs => rw [← Finset.univ_sum_single v₀, ← Finset.univ_sum_single w₀]
  simp only [structureBracketL_def, structureTermL_def, map_sum, sum_apply,
    Finset.sum_sub_distrib]; rw [Finset.sum_comm]

private theorem structureTerm_coord_aux {Ψ Λ : (Fin n → B) → (Fin n → B) →L[ℝ] (Fin n → B)}
    {c : Fin n → B} (hΨ : DifferentiableAt ℝ Ψ c) (m j k : Fin n) (vm wj : B) :
    Λ c (fderiv ℝ Ψ c (Ψ c (Pi.single j wj)) (Pi.single m vm)) k =
      ∑ s : Fin n, ∑ l : Fin n, piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (Λ c) k s
        (partialFDerivComp ℝ (fun y ↦ Ψ y (Pi.single m vm)) c s l
          (piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (Ψ c) l j wj)) := by
  have hdiff := hΨ.clm_apply (differentiableAt_const (Pi.single m vm))
  rw [((fderiv_clm_apply hΨ (Pi.single m vm)).2 (Ψ c (Pi.single j wj))).symm]
  conv_lhs =>
    rw [← Finset.univ_sum_single (fderiv ℝ (fun y ↦ Ψ y (Pi.single m vm)) c (Ψ c (Pi.single j wj)))]
  simp only [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (Λ c) k s
      (fderiv ℝ (fun y ↦ Ψ y (Pi.single m vm)) c (Ψ c (Pi.single j wj)) s) = _
  rw [fderiv_eq_sum_partialFDerivComp hdiff (Ψ c (Pi.single j wj)) s, map_sum]; rfl

/-- Componentwise matrix form of `structureTermR` (`Lie Diff Eq 01 9`). -/
theorem structureTermR_coord {c : Fin n → B} (hc : c ∈ G.domain) (m j k : Fin n) (vm wj : B) :
    structureTermR G c (Pi.single m vm) (Pi.single j wj) k =
      ∑ s : Fin n, ∑ l : Fin n,
        piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (G.coordLambdaR c) k s
          (partialFDerivComp ℝ (fun y ↦ G.coordPsiR y (Pi.single m vm)) c s l
            (piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (G.coordPsiR c) l j wj)) :=
  structureTerm_coord_aux (G.differentiableAt_coordPsiR hc) m j k vm wj
/-- Componentwise matrix form of `structureTermL` (`Lie Diff Eq 01 9`). -/
theorem structureTermL_coord {c : Fin n → B} (hc : c ∈ G.domain) (m j k : Fin n) (vm wj : B) :
    structureTermL G c (Pi.single m vm) (Pi.single j wj) k =
      ∑ s : Fin n, ∑ l : Fin n,
        piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (G.coordLambdaL c) k s
          (partialFDerivComp ℝ (fun y ↦ G.coordPsiL y (Pi.single m vm)) c s l
            (piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (G.coordPsiL c) l j wj)) :=
  structureTerm_coord_aux (G.differentiableAt_coordPsiL hc) m j k vm wj
/-- Componentwise matrix form of `structureBracketR` (`Lie Diff Eq 02 1`). -/
theorem structureBracketR_coord {c : Fin n → B} (hc : c ∈ G.domain) (m j k : Fin n) (vm wj : B) :
    structureBracketR G c (Pi.single m vm) (Pi.single j wj) k =
      ∑ s : Fin n, ∑ l : Fin n,
        piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (G.coordLambdaR c) k s
          (partialFDerivComp ℝ (fun y ↦ G.coordPsiR y (Pi.single j wj)) c s l
              (piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (G.coordPsiR c) l m vm) -
            partialFDerivComp ℝ (fun y ↦ G.coordPsiR y (Pi.single m vm)) c s l
              (piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (G.coordPsiR c) l j wj)) := by
  simp only [structureBracketR_def, Pi.sub_apply, structureTermR_coord G hc,
    ← Finset.sum_sub_distrib, map_sub]
/-- Componentwise matrix form of `structureBracketL` (`Lie Diff Eq 02 1`). -/
theorem structureBracketL_coord {c : Fin n → B} (hc : c ∈ G.domain) (m j k : Fin n) (vm wj : B) :
    structureBracketL G c (Pi.single m vm) (Pi.single j wj) k =
      ∑ s : Fin n, ∑ l : Fin n,
        piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (G.coordLambdaL c) k s
          (partialFDerivComp ℝ (fun y ↦ G.coordPsiL y (Pi.single j wj)) c s l
              (piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (G.coordPsiL c) l m vm) -
            partialFDerivComp ℝ (fun y ↦ G.coordPsiL y (Pi.single m vm)) c s l
              (piCLMEquivMatrix ℝ (Fin n) (Fin n) B B (G.coordPsiL c) l j wj)) := by
  simp only [structureBracketL_def, Pi.sub_apply, structureTermL_coord G hc,
    ← Finset.sum_sub_distrib, map_sub]

end StructureConstants

/-! ### Part 4: Invariant Vector Fields and Lie-Bracket Closure (§6.3) -/

section InvariantVectorFields
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ} (G : CoordLieGroup B n)

/-- Right-invariant vector field generated by `v₀ ∈ T_e G` (`Kleyn §6.3`): `c ↦ ψ_R(c)(v₀)`. -/
noncomputable def invariantFieldR (v₀ c : Fin n → B) : Fin n → B := G.coordPsiR c v₀
theorem invariantFieldR_def (v₀ : Fin n → B) :
    invariantFieldR G v₀ = fun c ↦ G.coordPsiR c v₀ := rfl
@[simp] theorem invariantFieldR_apply (v₀ c : Fin n → B) :
    invariantFieldR G v₀ c = G.coordPsiR c v₀ := rfl
theorem invariantFieldR_e (v₀ : Fin n → B) : invariantFieldR G v₀ G.e = v₀ := by simp
/-- Left-invariant vector field generated by `v₀ ∈ T_e G` (`Kleyn §6.3`): `c ↦ ψ_L(c)(v₀)`. -/
noncomputable def invariantFieldL (v₀ c : Fin n → B) : Fin n → B := G.coordPsiL c v₀
theorem invariantFieldL_def (v₀ : Fin n → B) :
    invariantFieldL G v₀ = fun c ↦ G.coordPsiL c v₀ := rfl
@[simp] theorem invariantFieldL_apply (v₀ c : Fin n → B) :
    invariantFieldL G v₀ c = G.coordPsiL c v₀ := rfl
theorem invariantFieldL_e (v₀ : Fin n → B) : invariantFieldL G v₀ G.e = v₀ := by simp

theorem invariantFieldR_add (v₁ v₂ : Fin n → B) :
    invariantFieldR G (v₁ + v₂) = invariantFieldR G v₁ + invariantFieldR G v₂ := by ext c i; simp
theorem invariantFieldR_smul (r : ℝ) (v₀ : Fin n → B) :
    invariantFieldR G (r • v₀) = r • invariantFieldR G v₀ := by ext c i; simp
theorem invariantFieldL_add (v₁ v₂ : Fin n → B) :
    invariantFieldL G (v₁ + v₂) = invariantFieldL G v₁ + invariantFieldL G v₂ := by ext c i; simp
theorem invariantFieldL_smul (r : ℝ) (v₀ : Fin n → B) :
    invariantFieldL G (r • v₀) = r • invariantFieldL G v₀ := by ext c i; simp
theorem differentiableAt_invariantFieldR {c : Fin n → B} (hc : c ∈ G.domain) (v₀ : Fin n → B) :
    DifferentiableAt ℝ (invariantFieldR G v₀) c :=
  (G.differentiableAt_coordPsiR hc).clm_apply (differentiableAt_const v₀)
theorem differentiableAt_invariantFieldL {c : Fin n → B} (hc : c ∈ G.domain) (v₀ : Fin n → B) :
    DifferentiableAt ℝ (invariantFieldL G v₀) c :=
  (G.differentiableAt_coordPsiL hc).clm_apply (differentiableAt_const v₀)
theorem contDiffOn_invariantFieldR_one (v₀ : Fin n → B) :
    ContDiffOn ℝ 1 (invariantFieldR G v₀) G.domain :=
  (ContinuousLinearMap.apply ℝ (Fin n → B) v₀).contDiff.comp_contDiffOn G.contDiffOn_coordPsiR
theorem contDiffOn_invariantFieldL_one (v₀ : Fin n → B) :
    ContDiffOn ℝ 1 (invariantFieldL G v₀) G.domain :=
  (ContinuousLinearMap.apply ℝ (Fin n → B) v₀).contDiff.comp_contDiffOn G.contDiffOn_coordPsiL
theorem contDiffOn_invariantFieldR_two [G.IsC3] (v₀ : Fin n → B) :
    ContDiffOn ℝ 2 (invariantFieldR G v₀) G.domain :=
  (ContinuousLinearMap.apply ℝ (Fin n → B) v₀).contDiff.comp_contDiffOn G.contDiffOn_coordPsiR_two
theorem contDiffOn_invariantFieldL_two [G.IsC3] (v₀ : Fin n → B) :
    ContDiffOn ℝ 2 (invariantFieldL G v₀) G.domain :=
  (ContinuousLinearMap.apply ℝ (Fin n → B) v₀).contDiff.comp_contDiffOn G.contDiffOn_coordPsiL_two

/-- Right equivariance of `invariantFieldR`. -/
theorem invariantFieldR_shift {c b : Fin n → B} (hc : c ∈ G.domain) (hb : b ∈ G.domain)
    (v₀ : Fin n → B) : fderiv ℝ (fun x ↦ G.mul x b) c (invariantFieldR G v₀ c) =
      invariantFieldR G v₀ (G.mul c b) := by
  rw [invariantFieldR_apply, invariantFieldR_apply, ← G.coordAR_def]
  exact DFunLike.congr_fun (G.coordAR_comp_coordPsiR hc hb) v₀
/-- Left equivariance of `invariantFieldL`. -/
theorem invariantFieldL_shift {b c : Fin n → B} (hb : b ∈ G.domain) (hc : c ∈ G.domain)
    (v₀ : Fin n → B) : fderiv ℝ (fun x ↦ G.mul b x) c (invariantFieldL G v₀ c) =
      invariantFieldL G v₀ (G.mul b c) := by
  rw [invariantFieldL_apply, invariantFieldL_apply, ← G.coordAL_def]
  exact DFunLike.congr_fun (G.coordAL_comp_coordPsiL hb hc) v₀

private theorem lieBracket_invariantField_aux {Ψ : (Fin n → B) → (Fin n → B) →L[ℝ] (Fin n → B)}
    {c : Fin n → B} (hΨ : DifferentiableAt ℝ Ψ c) (v₀ w₀ : Fin n → B) :
    VectorField.lieBracket ℝ (fun x ↦ Ψ x v₀) (fun x ↦ Ψ x w₀) c =
      fderiv ℝ Ψ c (Ψ c v₀) w₀ - fderiv ℝ Ψ c (Ψ c w₀) v₀ := by
  rw [VectorField.lieBracket_eq]; dsimp only
  rw [(fderiv_clm_apply hΨ w₀).2 (Ψ c v₀), (fderiv_clm_apply hΨ v₀).2 (Ψ c w₀)]

/-- Main Lie-bracket closure theorem for right-invariant vector fields (`Kleyn §6.3`). -/
theorem lieBracket_invariantFieldR {c : Fin n → B} (hc : c ∈ G.domain) (v₀ w₀ : Fin n → B) :
    VectorField.lieBracket ℝ (invariantFieldR G v₀) (invariantFieldR G w₀) c =
      invariantFieldR G (structureBracketR G G.e v₀ w₀) c :=
  (lieBracket_invariantField_aux (G.differentiableAt_coordPsiR hc) v₀ w₀).trans
    (lieDiffEq02_7_R G hc v₀ w₀)
/-- Main Lie-bracket closure theorem for left-invariant vector fields (`Kleyn §6.3`). -/
theorem lieBracket_invariantFieldL {c : Fin n → B} (hc : c ∈ G.domain) (v₀ w₀ : Fin n → B) :
    VectorField.lieBracket ℝ (invariantFieldL G v₀) (invariantFieldL G w₀) c =
      invariantFieldL G (structureBracketL G G.e v₀ w₀) c :=
  (lieBracket_invariantField_aux (G.differentiableAt_coordPsiL hc) v₀ w₀).trans
    (lieDiffEq02_7_L G hc v₀ w₀)
/-- Coordinate-component form of `lieBracket_invariantFieldR` (`left-invariant vector a 1, 6`). -/
theorem lieBracket_invariantFieldR_coord {c : Fin n → B} (hc : c ∈ G.domain) (v₀ w₀ : Fin n → B)
    (k : Fin n) : ∑ l : Fin n,
      (partialFDerivComp ℝ (invariantFieldR G w₀) c k l (invariantFieldR G v₀ c l) -
        partialFDerivComp ℝ (invariantFieldR G v₀) c k l (invariantFieldR G w₀ c l)) =
      invariantFieldR G (structureBracketR G G.e v₀ w₀) c k := by
  rw [← lieBracket_apply_coord (differentiableAt_invariantFieldR G hc v₀)
    (differentiableAt_invariantFieldR G hc w₀) k, lieBracket_invariantFieldR G hc v₀ w₀]
/-- Coordinate-component form of `lieBracket_invariantFieldL` (`left-invariant vector a 1, 6`). -/
theorem lieBracket_invariantFieldL_coord {c : Fin n → B} (hc : c ∈ G.domain) (v₀ w₀ : Fin n → B)
    (k : Fin n) : ∑ l : Fin n,
      (partialFDerivComp ℝ (invariantFieldL G w₀) c k l (invariantFieldL G v₀ c l) -
        partialFDerivComp ℝ (invariantFieldL G v₀) c k l (invariantFieldL G w₀ c l)) =
      invariantFieldL G (structureBracketL G G.e v₀ w₀) c k := by
  rw [← lieBracket_apply_coord (differentiableAt_invariantFieldL G hc v₀)
    (differentiableAt_invariantFieldL G hc w₀) k, lieBracket_invariantFieldL G hc v₀ w₀]

end InvariantVectorFields

/-! ### Part 5: Lie Algebras `LieAlgebraR`/`L`, Field Spaces, and Anti-Isomorphism -/

section LieAlgebrasOnTe

private theorem leibniz_of_invariantField {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {n : ℕ} {dom : Set (Fin n → B)} (hopen : IsOpen dom) {e : Fin n → B} (he : e ∈ dom)
    (F br : (Fin n → B) → (Fin n → B) → (Fin n → B))
    (hFe : ∀ u, F u e = u) (hFc2 : ∀ u, ContDiffOn ℝ 2 (F u) dom)
    (hbr : ∀ {c}, c ∈ dom → ∀ u v, VectorField.lieBracket ℝ (F u) (F v) c = F (br u v) c)
    (x y z : Fin n → B) : br x (br y z) = br (br x y) z + br y (br x z) := by
  have hcongr (u v) : F (br u v) =ᶠ[𝓝 e] VectorField.lieBracket ℝ (F u) (F v) :=
    eventuallyEq_of_mem (hopen.mem_nhds he) fun _ hc ↦ (hbr hc u v).symm
  have h0 (u v) : br u v = VectorField.lieBracket ℝ (F u) (F v) e := by
    rw [← hFe (br u v), ← hbr he]
  rw [h0 x (br y z), Filter.EventuallyEq.lieBracket_vectorField_eq EventuallyEq.rfl (hcongr y z),
    h0 (br x y) z, Filter.EventuallyEq.lieBracket_vectorField_eq (hcongr x y) EventuallyEq.rfl,
    h0 y (br x z), Filter.EventuallyEq.lieBracket_vectorField_eq EventuallyEq.rfl (hcongr x z)]
  exact VectorField.leibniz_identity_lieBracket (𝕜 := ℝ)
    (by rw [minSmoothness_of_isRCLikeNormedField]) ((hFc2 x).contDiffAt (hopen.mem_nhds he))
    ((hFc2 y).contDiffAt (hopen.mem_nhds he)) ((hFc2 z).contDiffAt (hopen.mem_nhds he))

/-- Right Lie algebra `g_R` of `G` on `T_e G ≃ Fin n → B` with `structureBracketR G G.e`. -/
@[ext] structure LieAlgebraR {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ}
    (G : CoordLieGroup B n) where
  /-- Underlying tangent vector in `T_e G ≃ Fin n → B`. -/
  val : Fin n → B

/-- Left Lie algebra `g_L` of `G` on `T_e G ≃ Fin n → B` with `structureBracketL G G.e`. -/
@[ext] structure LieAlgebraL {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ}
    (G : CoordLieGroup B n) where
  /-- Underlying tangent vector in `T_e G ≃ Fin n → B`. -/
  val : Fin n → B

namespace LieAlgebraR
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ} {G : CoordLieGroup B n}
instance : Zero (LieAlgebraR G) := ⟨⟨0⟩⟩
instance : Add (LieAlgebraR G) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (LieAlgebraR G) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (LieAlgebraR G) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul ℕ (LieAlgebraR G) := ⟨fun k x ↦ ⟨k • x.val⟩⟩
instance : SMul ℤ (LieAlgebraR G) := ⟨fun k x ↦ ⟨k • x.val⟩⟩
instance : SMul ℝ (LieAlgebraR G) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
@[simp] theorem zero_val : (0 : LieAlgebraR G).val = 0 := rfl
@[simp] theorem add_val (x y : LieAlgebraR G) : (x + y).val = x.val + y.val := rfl
@[simp] theorem neg_val (x : LieAlgebraR G) : (-x).val = -x.val := rfl
@[simp] theorem sub_val (x y : LieAlgebraR G) : (x - y).val = x.val - y.val := rfl
@[simp] theorem smul_val (r : ℝ) (x : LieAlgebraR G) : (r • x).val = r • x.val := rfl
instance : AddCommGroup (LieAlgebraR G) :=
  Function.Injective.addCommGroup LieAlgebraR.val (fun _ _ h ↦ LieAlgebraR.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance : Module ℝ (LieAlgebraR G) :=
  Function.Injective.module ℝ ⟨⟨LieAlgebraR.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ LieAlgebraR.ext h) fun _ _ ↦ rfl
noncomputable instance : Bracket (LieAlgebraR G) (LieAlgebraR G) :=
  ⟨fun x y ↦ ⟨structureBracketR G G.e x.val y.val⟩⟩
@[simp] theorem bracket_val (x y : LieAlgebraR G) :
    (⁅x, y⁆ : LieAlgebraR G).val = structureBracketR G G.e x.val y.val := rfl
/-- Linear equivalence identifying `LieAlgebraR G` with `Fin n → B`. -/
def valEquiv (G : CoordLieGroup B n) : LieAlgebraR G ≃ₗ[ℝ] (Fin n → B) :=
  { toFun := val, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] theorem valEquiv_apply (x : LieAlgebraR G) : valEquiv G x = x.val := rfl
@[simp] theorem valEquiv_symm_apply (v : Fin n → B) : (valEquiv G).symm v = ⟨v⟩ := rfl
theorem add_bracket (x y z : LieAlgebraR G) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  ext i; simp [structureBracketR_add_left]
theorem bracket_add (x y z : LieAlgebraR G) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  ext i; simp [structureBracketR_add_right]
theorem smul_bracket (r : ℝ) (x y : LieAlgebraR G) : ⁅r • x, y⁆ = r • ⁅x, y⁆ := by
  ext i; simp [structureBracketR_smul_left]
theorem bracket_smul (r : ℝ) (x y : LieAlgebraR G) : ⁅x, r • y⁆ = r • ⁅x, y⁆ := by
  ext i; simp [structureBracketR_smul_right]
theorem bracket_self (x : LieAlgebraR G) : ⁅x, x⁆ = 0 := by ext i; simp
theorem bracket_antisymm (x y : LieAlgebraR G) : ⁅x, y⁆ = -⁅y, x⁆ := by
  ext i; rw [bracket_val, neg_val, bracket_val, structureBracketR_antisymm]
theorem leibniz_lie_eq [G.IsC3] (x y z : LieAlgebraR G) :
    ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ :=
  LieAlgebraR.ext <| leibniz_of_invariantField G.open_domain G.e_mem (invariantFieldR G)
    (structureBracketR G G.e) (invariantFieldR_e G) (contDiffOn_invariantFieldR_two G)
    (fun hc u v ↦ lieBracket_invariantFieldR G hc u v) x.val y.val z.val
noncomputable instance [G.IsC3] : LieRing (LieAlgebraR G) :=
  { add_lie := add_bracket, lie_add := bracket_add, lie_self := bracket_self,
    leibniz_lie := leibniz_lie_eq }
noncomputable instance [G.IsC3] : LieAlgebra ℝ (LieAlgebraR G) := ⟨bracket_smul⟩
end LieAlgebraR

namespace LieAlgebraL
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ} {G : CoordLieGroup B n}
instance : Zero (LieAlgebraL G) := ⟨⟨0⟩⟩
instance : Add (LieAlgebraL G) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (LieAlgebraL G) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (LieAlgebraL G) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul ℕ (LieAlgebraL G) := ⟨fun k x ↦ ⟨k • x.val⟩⟩
instance : SMul ℤ (LieAlgebraL G) := ⟨fun k x ↦ ⟨k • x.val⟩⟩
instance : SMul ℝ (LieAlgebraL G) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
@[simp] theorem zero_val : (0 : LieAlgebraL G).val = 0 := rfl
@[simp] theorem add_val (x y : LieAlgebraL G) : (x + y).val = x.val + y.val := rfl
@[simp] theorem neg_val (x : LieAlgebraL G) : (-x).val = -x.val := rfl
@[simp] theorem sub_val (x y : LieAlgebraL G) : (x - y).val = x.val - y.val := rfl
@[simp] theorem smul_val (r : ℝ) (x : LieAlgebraL G) : (r • x).val = r • x.val := rfl
instance : AddCommGroup (LieAlgebraL G) :=
  Function.Injective.addCommGroup LieAlgebraL.val (fun _ _ h ↦ LieAlgebraL.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance : Module ℝ (LieAlgebraL G) :=
  Function.Injective.module ℝ ⟨⟨LieAlgebraL.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ LieAlgebraL.ext h) fun _ _ ↦ rfl
noncomputable instance : Bracket (LieAlgebraL G) (LieAlgebraL G) :=
  ⟨fun x y ↦ ⟨structureBracketL G G.e x.val y.val⟩⟩
@[simp] theorem bracket_val (x y : LieAlgebraL G) :
    (⁅x, y⁆ : LieAlgebraL G).val = structureBracketL G G.e x.val y.val := rfl
/-- Linear equivalence identifying `LieAlgebraL G` with `Fin n → B`. -/
def valEquiv (G : CoordLieGroup B n) : LieAlgebraL G ≃ₗ[ℝ] (Fin n → B) :=
  { toFun := val, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] theorem valEquiv_apply (x : LieAlgebraL G) : valEquiv G x = x.val := rfl
@[simp] theorem valEquiv_symm_apply (v : Fin n → B) : (valEquiv G).symm v = ⟨v⟩ := rfl
theorem add_bracket (x y z : LieAlgebraL G) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  ext i; simp [structureBracketL_add_left]
theorem bracket_add (x y z : LieAlgebraL G) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  ext i; simp [structureBracketL_add_right]
theorem smul_bracket (r : ℝ) (x y : LieAlgebraL G) : ⁅r • x, y⁆ = r • ⁅x, y⁆ := by
  ext i; simp [structureBracketL_smul_left]
theorem bracket_smul (r : ℝ) (x y : LieAlgebraL G) : ⁅x, r • y⁆ = r • ⁅x, y⁆ := by
  ext i; simp [structureBracketL_smul_right]
theorem bracket_self (x : LieAlgebraL G) : ⁅x, x⁆ = 0 := by ext i; simp
theorem bracket_antisymm (x y : LieAlgebraL G) : ⁅x, y⁆ = -⁅y, x⁆ := by
  ext i; rw [bracket_val, neg_val, bracket_val, structureBracketL_antisymm]
theorem leibniz_lie_eq [G.IsC3] (x y z : LieAlgebraL G) :
    ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ :=
  LieAlgebraL.ext <| leibniz_of_invariantField G.open_domain G.e_mem (invariantFieldL G)
    (structureBracketL G G.e) (invariantFieldL_e G) (contDiffOn_invariantFieldL_two G)
    (fun hc u v ↦ lieBracket_invariantFieldL G hc u v) x.val y.val z.val
noncomputable instance [G.IsC3] : LieRing (LieAlgebraL G) :=
  { add_lie := add_bracket, lie_add := bracket_add, lie_self := bracket_self,
    leibniz_lie := leibniz_lie_eq }
noncomputable instance [G.IsC3] : LieAlgebra ℝ (LieAlgebraL G) := ⟨bracket_smul⟩
end LieAlgebraL

end LieAlgebrasOnTe

/-! #### Invariant Vector Field Subalgebras and Isomorphisms -/

section InvariantFieldSpaces
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ}

/-- Submodule of right-invariant vector fields on `G.domain` (`Kleyn §6.3`). -/
noncomputable def invariantFieldSpaceR (G : CoordLieGroup B n) :
    Submodule ℝ (G.domain → (Fin n → B)) where
  carrier := {X | ∃ v₀ : Fin n → B, ∀ c : G.domain, X c = invariantFieldR G v₀ c.1}
  zero_mem' := ⟨0, fun _ ↦ by simp⟩
  add_mem' := fun ⟨v, hv⟩ ⟨w, hw⟩ ↦ ⟨v + w, fun c ↦ by simp [hv c, hw c]⟩
  smul_mem' := fun r _ ⟨v, hv⟩ ↦ ⟨r • v, fun c ↦ by simp [hv c]⟩
/-- Submodule of left-invariant vector fields on `G.domain` (`Kleyn §6.3`). -/
noncomputable def invariantFieldSpaceL (G : CoordLieGroup B n) :
    Submodule ℝ (G.domain → (Fin n → B)) where
  carrier := {X | ∃ v₀ : Fin n → B, ∀ c : G.domain, X c = invariantFieldL G v₀ c.1}
  zero_mem' := ⟨0, fun _ ↦ by simp⟩
  add_mem' := fun ⟨v, hv⟩ ⟨w, hw⟩ ↦ ⟨v + w, fun c ↦ by simp [hv c, hw c]⟩
  smul_mem' := fun r _ ⟨v, hv⟩ ↦ ⟨r • v, fun c ↦ by simp [hv c]⟩
theorem mem_invariantFieldSpaceR {G : CoordLieGroup B n} {X : G.domain → (Fin n → B)} :
    X ∈ invariantFieldSpaceR G ↔
      ∃ v₀ : Fin n → B, ∀ c : G.domain, X c = invariantFieldR G v₀ c.1 := Iff.rfl
theorem mem_invariantFieldSpaceL {G : CoordLieGroup B n} {X : G.domain → (Fin n → B)} :
    X ∈ invariantFieldSpaceL G ↔
      ∃ v₀ : Fin n → B, ∀ c : G.domain, X c = invariantFieldL G v₀ c.1 := Iff.rfl

private theorem lieBracketWithin_eqOn_domain {G : CoordLieGroup B n}
    (F : (Fin n → B) → (Fin n → B) → (Fin n → B)) (u v : Fin n → B)
    {X Y : G.domain → (Fin n → B)} (hX : ∀ c : G.domain, X c = F u c.1)
    (hY : ∀ c : G.domain, Y c = F v c.1) (c : G.domain) :
    VectorField.lieBracketWithin ℝ (Function.extend Subtype.val X 0)
        (Function.extend Subtype.val Y 0) G.domain c.1 =
      VectorField.lieBracket ℝ (F u) (F v) c.1 := by
  have he (Z : G.domain → (Fin n → B)) (w) (hZ : ∀ z : G.domain, Z z = F w z.1) :
      EqOn (Function.extend Subtype.val Z 0) (F w) G.domain := fun z hz ↦
    (Subtype.val_injective.extend_apply Z 0 ⟨z, hz⟩).trans (hZ ⟨z, hz⟩)
  rw [VectorField.lieBracketWithin_congr' (he X u hX) (he Y v hY) c.2,
    VectorField.lieBracketWithin_of_isOpen G.open_domain c.2]

theorem invariantFieldSpaceR_bracket_mem {G : CoordLieGroup B n} (X Y : invariantFieldSpaceR G) :
    (fun c : G.domain ↦ VectorField.lieBracketWithin ℝ (Function.extend Subtype.val X.1 0)
      (Function.extend Subtype.val Y.1 0) G.domain c.1) ∈ invariantFieldSpaceR G := by
  obtain ⟨v₀, hv⟩ := X.2; obtain ⟨w₀, hw⟩ := Y.2
  refine ⟨structureBracketR G G.e v₀ w₀, fun c ↦ ?_⟩; dsimp only
  rw [lieBracketWithin_eqOn_domain (invariantFieldR G) v₀ w₀ hv hw c,
    lieBracket_invariantFieldR G c.2 v₀ w₀]
theorem invariantFieldSpaceL_bracket_mem {G : CoordLieGroup B n} (X Y : invariantFieldSpaceL G) :
    (fun c : G.domain ↦ VectorField.lieBracketWithin ℝ (Function.extend Subtype.val X.1 0)
      (Function.extend Subtype.val Y.1 0) G.domain c.1) ∈ invariantFieldSpaceL G := by
  obtain ⟨v₀, hv⟩ := X.2; obtain ⟨w₀, hw⟩ := Y.2
  refine ⟨structureBracketL G G.e v₀ w₀, fun c ↦ ?_⟩; dsimp only
  rw [lieBracketWithin_eqOn_domain (invariantFieldL G) v₀ w₀ hv hw c,
    lieBracket_invariantFieldL G c.2 v₀ w₀]
noncomputable instance (G : CoordLieGroup B n) :
    Bracket (invariantFieldSpaceR G) (invariantFieldSpaceR G) :=
  ⟨fun X Y ↦ ⟨_, invariantFieldSpaceR_bracket_mem X Y⟩⟩
noncomputable instance (G : CoordLieGroup B n) :
    Bracket (invariantFieldSpaceL G) (invariantFieldSpaceL G) :=
  ⟨fun X Y ↦ ⟨_, invariantFieldSpaceL_bracket_mem X Y⟩⟩
theorem invariantFieldSpaceR_bracket_apply {G : CoordLieGroup B n}
    (X Y : invariantFieldSpaceR G) (c : G.domain) : (⁅X, Y⁆ : invariantFieldSpaceR G).1 c =
      VectorField.lieBracketWithin ℝ (Function.extend Subtype.val X.1 0)
        (Function.extend Subtype.val Y.1 0) G.domain c.1 := rfl
theorem invariantFieldSpaceL_bracket_apply {G : CoordLieGroup B n}
    (X Y : invariantFieldSpaceL G) (c : G.domain) : (⁅X, Y⁆ : invariantFieldSpaceL G).1 c =
      VectorField.lieBracketWithin ℝ (Function.extend Subtype.val X.1 0)
        (Function.extend Subtype.val Y.1 0) G.domain c.1 := rfl

/-- `ℝ`-linear equivalence from `LieAlgebraR G` onto `invariantFieldSpaceR G`. -/
noncomputable def toInvariantFieldRLinear (G : CoordLieGroup B n) :
    LieAlgebraR G ≃ₗ[ℝ] invariantFieldSpaceR G where
  toFun x := ⟨fun c ↦ invariantFieldR G x.val c.1, ⟨x.val, fun _ ↦ rfl⟩⟩
  invFun X := ⟨X.1 ⟨G.e, G.e_mem⟩⟩
  left_inv x := by ext i; simp
  right_inv X := Subtype.ext <| funext fun c ↦ by
    obtain ⟨v₀, hv⟩ := X.2; simp [hv ⟨G.e, G.e_mem⟩, hv c]
  map_add' _ _ := by ext c i; simp
  map_smul' _ _ := by ext c i; simp
/-- `ℝ`-linear equivalence from `LieAlgebraL G` onto `invariantFieldSpaceL G`. -/
noncomputable def toInvariantFieldLLinear (G : CoordLieGroup B n) :
    LieAlgebraL G ≃ₗ[ℝ] invariantFieldSpaceL G where
  toFun x := ⟨fun c ↦ invariantFieldL G x.val c.1, ⟨x.val, fun _ ↦ rfl⟩⟩
  invFun X := ⟨X.1 ⟨G.e, G.e_mem⟩⟩
  left_inv x := by ext i; simp
  right_inv X := Subtype.ext <| funext fun c ↦ by
    obtain ⟨v₀, hv⟩ := X.2; simp [hv ⟨G.e, G.e_mem⟩, hv c]
  map_add' _ _ := by ext c i; simp
  map_smul' _ _ := by ext c i; simp
theorem toInvariantFieldRLinear_bracket (G : CoordLieGroup B n) (x y : LieAlgebraR G) :
    toInvariantFieldRLinear G ⁅x, y⁆ =
      ⁅toInvariantFieldRLinear G x, toInvariantFieldRLinear G y⁆ := by
  ext c i
  exact congrArg (· i) ((lieBracketWithin_eqOn_domain (invariantFieldR G) x.val y.val
    (fun _ ↦ rfl) (fun _ ↦ rfl) c).trans (lieBracket_invariantFieldR G c.2 x.val y.val)).symm
theorem toInvariantFieldLLinear_bracket (G : CoordLieGroup B n) (x y : LieAlgebraL G) :
    toInvariantFieldLLinear G ⁅x, y⁆ =
      ⁅toInvariantFieldLLinear G x, toInvariantFieldLLinear G y⁆ := by
  ext c i
  exact congrArg (· i) ((lieBracketWithin_eqOn_domain (invariantFieldL G) x.val y.val
    (fun _ ↦ rfl) (fun _ ↦ rfl) c).trans (lieBracket_invariantFieldL G c.2 x.val y.val)).symm
@[simp] theorem toInvariantFieldRLinear_symm_bracket (G : CoordLieGroup B n)
    (X Y : invariantFieldSpaceR G) : (toInvariantFieldRLinear G).symm ⁅X, Y⁆ =
      ⁅(toInvariantFieldRLinear G).symm X, (toInvariantFieldRLinear G).symm Y⁆ :=
  (toInvariantFieldRLinear G).injective <| by simp [toInvariantFieldRLinear_bracket]
@[simp] theorem toInvariantFieldLLinear_symm_bracket (G : CoordLieGroup B n)
    (X Y : invariantFieldSpaceL G) : (toInvariantFieldLLinear G).symm ⁅X, Y⁆ =
      ⁅(toInvariantFieldLLinear G).symm X, (toInvariantFieldLLinear G).symm Y⁆ :=
  (toInvariantFieldLLinear G).injective <| by simp [toInvariantFieldLLinear_bracket]

noncomputable instance (G : CoordLieGroup B n) [G.IsC3] : LieRing (invariantFieldSpaceR G) where
  add_lie X Y Z := (toInvariantFieldRLinear G).symm.injective <| by
    simp only [map_add, toInvariantFieldRLinear_symm_bracket]; exact add_lie _ _ _
  lie_add X Y Z := (toInvariantFieldRLinear G).symm.injective <| by
    simp only [map_add, toInvariantFieldRLinear_symm_bracket]; exact lie_add _ _ _
  lie_self X := (toInvariantFieldRLinear G).symm.injective <| by
    simp only [map_zero, toInvariantFieldRLinear_symm_bracket]; exact lie_self _
  leibniz_lie X Y Z := (toInvariantFieldRLinear G).symm.injective <| by
    simp only [map_add, toInvariantFieldRLinear_symm_bracket]; exact leibniz_lie _ _ _
noncomputable instance (G : CoordLieGroup B n) [G.IsC3] :
    LieAlgebra ℝ (invariantFieldSpaceR G) where
  lie_smul r X Y := (toInvariantFieldRLinear G).symm.injective <| by
    simp only [map_smul, toInvariantFieldRLinear_symm_bracket]; exact lie_smul _ _ _
noncomputable instance (G : CoordLieGroup B n) [G.IsC3] : LieRing (invariantFieldSpaceL G) where
  add_lie X Y Z := (toInvariantFieldLLinear G).symm.injective <| by
    simp only [map_add, toInvariantFieldLLinear_symm_bracket]; exact add_lie _ _ _
  lie_add X Y Z := (toInvariantFieldLLinear G).symm.injective <| by
    simp only [map_add, toInvariantFieldLLinear_symm_bracket]; exact lie_add _ _ _
  lie_self X := (toInvariantFieldLLinear G).symm.injective <| by
    simp only [map_zero, toInvariantFieldLLinear_symm_bracket]; exact lie_self _
  leibniz_lie X Y Z := (toInvariantFieldLLinear G).symm.injective <| by
    simp only [map_add, toInvariantFieldLLinear_symm_bracket]; exact leibniz_lie _ _ _
noncomputable instance (G : CoordLieGroup B n) [G.IsC3] :
    LieAlgebra ℝ (invariantFieldSpaceL G) where
  lie_smul r X Y := (toInvariantFieldLLinear G).symm.injective <| by
    simp only [map_smul, toInvariantFieldLLinear_symm_bracket]; exact lie_smul _ _ _

/-- Lie-algebra isomorphism `LieAlgebraR G ≃ₗ⁅ℝ⁆ invariantFieldSpaceR G` (`Kleyn §6.3`). -/
noncomputable def toInvariantFieldR (G : CoordLieGroup B n) [G.IsC3] :
    LieAlgebraR G ≃ₗ⁅ℝ⁆ invariantFieldSpaceR G :=
  { toInvariantFieldRLinear G with map_lie' := fun {x y} ↦ toInvariantFieldRLinear_bracket G x y }
/-- Lie-algebra isomorphism `LieAlgebraL G ≃ₗ⁅ℝ⁆ invariantFieldSpaceL G` (`Kleyn §6.3`). -/
noncomputable def toInvariantFieldL (G : CoordLieGroup B n) [G.IsC3] :
    LieAlgebraL G ≃ₗ⁅ℝ⁆ invariantFieldSpaceL G :=
  { toInvariantFieldLLinear G with map_lie' := fun {x y} ↦ toInvariantFieldLLinear_bracket G x y }
@[simp] theorem toInvariantFieldR_apply (G : CoordLieGroup B n) [G.IsC3] (x : LieAlgebraR G)
    (c : G.domain) : (toInvariantFieldR G x).1 c = G.coordPsiR c.1 x.val := rfl
@[simp] theorem toInvariantFieldL_apply (G : CoordLieGroup B n) [G.IsC3] (x : LieAlgebraL G)
    (c : G.domain) : (toInvariantFieldL G x).1 c = G.coordPsiL c.1 x.val := rfl
theorem toInvariantFieldR_injective (G : CoordLieGroup B n) [G.IsC3] :
    Function.Injective (toInvariantFieldR G) := (toInvariantFieldR G).injective
theorem toInvariantFieldL_injective (G : CoordLieGroup B n) [G.IsC3] :
    Function.Injective (toInvariantFieldL G) := (toInvariantFieldL G).injective

end InvariantFieldSpaces

/-! #### Anti-Isomorphism Between `LieAlgebraR G` and `LieAlgebraL G` -/

section AntiIsomorphism
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ} (G : CoordLieGroup B n)

/-- Inversion sends `invariantFieldR G v₀ a` to `-invariantFieldL G v₀ (G.inv a)`. -/
theorem fderiv_coordInv_coordPsiR {a : Fin n → B} (ha : a ∈ G.domain) (v₀ : Fin n → B) :
    fderiv ℝ G.inv a (G.coordPsiR a v₀) = -G.coordPsiL (G.inv a) v₀ := by
  rw [G.fderiv_coordInv_R ha, neg_apply, ContinuousLinearMap.comp_apply,
    G.coordLambdaR_coordPsiR ha]
/-- Inversion sends `invariantFieldL G v₀ a` to `-invariantFieldR G v₀ (G.inv a)`. -/
theorem fderiv_coordInv_coordPsiL {a : Fin n → B} (ha : a ∈ G.domain) (v₀ : Fin n → B) :
    fderiv ℝ G.inv a (G.coordPsiL a v₀) = -G.coordPsiR (G.inv a) v₀ := by
  rw [G.fderiv_coordInv_L ha, neg_apply, ContinuousLinearMap.comp_apply,
    G.coordLambdaL_coordPsiL ha]

private theorem inv_comp_inv_fderiv {x : Fin n → B} (hx : x ∈ G.domain) :
    (fderiv ℝ G.inv (G.inv x)).comp (fderiv ℝ G.inv x) =
      ContinuousLinearMap.id ℝ (Fin n → B) := by
  have hev : (G.inv ∘ G.inv) =ᶠ[𝓝 x] id :=
    eventuallyEq_of_mem (G.open_domain.mem_nhds hx) fun _ hy ↦ G.inv_inv_coord hy
  have hc := fderiv_comp (𝕜 := ℝ) x (G.differentiableAt_inv (G.inv_mem x hx))
    (G.differentiableAt_inv hx)
  rw [hev.fderiv_eq, fderiv_id] at hc; exact hc.symm

private noncomputable def invFDerivEquiv {a : Fin n → B} (ha : a ∈ G.domain) :
    (Fin n → B) ≃L[ℝ] (Fin n → B) where
  toFun := fderiv ℝ G.inv a; invFun := fderiv ℝ G.inv (G.inv a)
  map_add' := (fderiv ℝ G.inv a).map_add; map_smul' := (fderiv ℝ G.inv a).map_smul
  left_inv v := DFunLike.congr_fun (inv_comp_inv_fderiv G ha) v
  right_inv v := by
    simpa [G.inv_inv_coord ha] using DFunLike.congr_fun (inv_comp_inv_fderiv G (G.inv_mem a ha)) v
  continuous_toFun := (fderiv ℝ G.inv a).continuous
  continuous_invFun := (fderiv ℝ G.inv (G.inv a)).continuous

/-- Pullback of a left-invariant vector field under `G.inv` is the negated right-invariant
vector field on `G.domain`. -/
theorem pullback_invariantFieldL_eq_neg_invariantFieldR {a : Fin n → B} (ha : a ∈ G.domain)
    (v₀ : Fin n → B) :
    VectorField.pullback ℝ G.inv (invariantFieldL G v₀) a = -invariantFieldR G v₀ a := by
  have hm : (invFDerivEquiv G ha : (Fin n → B) →L[ℝ] (Fin n → B)) = fderiv ℝ G.inv a := rfl
  rw [VectorField.pullback_eq_of_fderiv_eq hm, invariantFieldL_apply, invariantFieldR_apply]
  change fderiv ℝ G.inv (G.inv a) (G.coordPsiL (G.inv a) v₀) = _
  rw [fderiv_coordInv_coordPsiL G (G.inv_mem a ha) v₀, G.inv_inv_coord ha]

/-- Anti-isomorphism of structure brackets (`structureBracketR = -structureBracketL`) at `G.e`,
proved on arbitrary normed spaces without requiring `[CompleteSpace B]`. -/
theorem lieBracket_R_eq_neg_L (v₀ w₀ : Fin n → B) :
    structureBracketR G G.e v₀ w₀ = -structureBracketL G G.e v₀ w₀ := by
  have hinv_c2 : ContDiffAt ℝ 2 G.inv G.e :=
    G.contDiffOn_inv.contDiffAt (G.open_domain.mem_nhds G.e_mem)
  have hd_inv := (hinv_c2.hasFDerivAt_fderiv (by norm_num)).differentiableAt
  have key (u w : Fin n → B) : fderiv ℝ (fderiv ℝ G.inv) G.e w u -
      fderiv ℝ G.coordPsiR G.e w u = fderiv ℝ G.coordPsiL G.e w u := by
    have hev : (fun x ↦ fderiv ℝ G.inv x (G.coordPsiR x u)) =ᶠ[𝓝 G.e]
        fun x ↦ -G.coordPsiL (G.inv x) u :=
      eventuallyEq_of_mem (G.open_domain.mem_nhds G.e_mem) fun _ hx ↦
        fderiv_coordInv_coordPsiR G hx u
    have hL : fderiv ℝ (fun x ↦ fderiv ℝ G.inv x (G.coordPsiR x u)) G.e w =
        fderiv ℝ (fderiv ℝ G.inv) G.e w u - fderiv ℝ G.coordPsiR G.e w u := by
      have hbil := fderiv_bilinear_comp_apply
        (ContinuousLinearMap.id ℝ ((Fin n → B) →L[ℝ] Fin n → B)) hd_inv
        ((G.differentiableAt_coordPsiR G.e_mem).clm_apply (differentiableAt_const u)) w
      simp only [ContinuousLinearMap.id_apply, G.fderiv_coordInv_e, neg_apply, G.coordPsiR_e,
        (fderiv_clm_apply (G.differentiableAt_coordPsiR G.e_mem) u).2 w] at hbil
      rw [hbil]; abel
    have hR : fderiv ℝ (fun x ↦ -G.coordPsiL (G.inv x) u) G.e w =
        fderiv ℝ G.coordPsiL G.e w u := by
      have hpsi : DifferentiableAt ℝ (fun y ↦ G.coordPsiL y u) (G.inv G.e) := by
        rw [G.inv_e]
        exact (G.differentiableAt_coordPsiL G.e_mem).clm_apply (differentiableAt_const u)
      have hcomp : fderiv ℝ (fun x ↦ -G.coordPsiL (G.inv x) u) G.e =
          -(fderiv ℝ (fun y ↦ G.coordPsiL y u) (G.inv G.e)).comp (fderiv ℝ G.inv G.e) :=
        (hpsi.hasFDerivAt.comp G.e (G.differentiableAt_inv G.e_mem).hasFDerivAt).neg.fderiv
      rw [hcomp, neg_apply, ContinuousLinearMap.comp_apply, G.fderiv_coordInv_e, neg_apply,
        ContinuousLinearMap.id_apply, G.inv_e, map_neg, neg_neg,
        (fderiv_clm_apply (G.differentiableAt_coordPsiL G.e_mem) u).2 w]
    rw [hev.fderiv_eq] at hL; exact hL.symm.trans hR
  have hsymm : fderiv ℝ (fderiv ℝ G.inv) G.e v₀ w₀ = fderiv ℝ (fderiv ℝ G.inv) G.e w₀ v₀ :=
    ((fderiv_clm_apply hd_inv w₀).2 v₀).symm.trans ((TauCeti.fderiv_fderiv_apply_comm hinv_c2
      (by rw [minSmoothness_of_isRCLikeNormedField]) w₀ v₀).trans
      ((fderiv_clm_apply hd_inv v₀).2 w₀))
  have hdiff := congrArg Neg.neg (congrArg₂ (· - ·) (key w₀ v₀) (key v₀ w₀))
  simp only [structureBracketR_def, structureTermR_def, structureBracketL_def, structureTermL_def,
    G.coordLambdaR_e, G.coordPsiR_e, G.coordLambdaL_e, G.coordPsiL_e, ContinuousLinearMap.id_apply]
  rw [← hdiff, hsymm]; abel

theorem structureBracketR_eq_neg_L {c : Fin n → B} (hc : c ∈ G.domain) (v₀ w₀ : Fin n → B) :
    structureBracketR G c v₀ w₀ = -structureBracketL G c v₀ w₀ := by
  rw [structureBracketR_const G hc, structureBracketL_const G hc, lieBracket_R_eq_neg_L G]

/-- Lie-algebra isomorphism `LieAlgebraR G ≃ₗ⁅ℝ⁆ LieAlgebraL G` given by `x ↦ ⟨-x.val⟩`
(`x ↦ x` is an anti-isomorphism `[x, y]_R = -[x, y]_L`). -/
noncomputable def lieAlgebraREquivL [G.IsC3] : LieAlgebraR G ≃ₗ⁅ℝ⁆ LieAlgebraL G where
  toFun x := ⟨-x.val⟩; invFun y := ⟨-y.val⟩
  left_inv _ := by ext i; simp
  right_inv _ := by ext i; simp
  map_add' _ _ := by ext i; simp [add_comm]
  map_smul' _ _ := by ext i; simp
  map_lie' {x y} := by
    ext i; simp only [LieAlgebraL.bracket_val, LieAlgebraR.bracket_val]
    rw [← neg_one_smul ℝ x.val, ← neg_one_smul ℝ y.val, structureBracketL_smul_left,
      structureBracketL_smul_right, smul_smul, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_smul,
      lieBracket_R_eq_neg_L G, neg_neg]
@[simp] theorem lieAlgebraREquivL_apply [G.IsC3] (x : LieAlgebraR G) :
    (lieAlgebraREquivL G x).val = -x.val := rfl
@[simp] theorem lieAlgebraREquivL_symm_apply [G.IsC3] (y : LieAlgebraL G) :
    ((lieAlgebraREquivL G).symm y).val = -y.val := rfl

end AntiIsomorphism

/-! ### Part 6: Bridge to Mathlib's `GroupLieAlgebra` -/

section GroupLieAlgebraBridge
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ}

/-- On any Lie group modeled on `Fin n → B`, Mathlib's `mulInvariantVectorField` coincides
definitionally with `basicMapL` from `LieGroupShifts`. -/
theorem mulInvariantVectorField_eq_basicMapL {G : Type*} [TopologicalSpace G]
    [ChartedSpace (Fin n → B) G] [Group G] (v : GroupLieAlgebra 𝓘(ℝ, Fin n → B) G) (g : G) :
    mulInvariantVectorField (I := 𝓘(ℝ, Fin n → B)) v g = basicMapL (B := B) (n := n) g v := rfl
/-- For a Lie group structure directly on `Fin n → B`, `mulInvariantVectorField v g` equals
`invariantFieldL (CoordLieGroup.ofLieGroup) v g`. -/
theorem mulInvariantVectorField_eq_invariantFieldL [Group (Fin n → B)]
    [LieGroup 𝓘(ℝ, Fin n → B) 2 (Fin n → B)]
    (v : GroupLieAlgebra 𝓘(ℝ, Fin n → B) (Fin n → B)) (g : Fin n → B) :
    mulInvariantVectorField (I := 𝓘(ℝ, Fin n → B)) v g =
      invariantFieldL (CoordLieGroup.ofLieGroup (B := B) (n := n)) v g :=
  congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g * 1))
    (DFunLike.congr_fun
      (mfderiv_eq_fderiv (𝕜 := ℝ) (f := fun x : Fin n → B ↦ g * x) (x := 1)) v)

private theorem mlieBracket_invariantFieldL_eq [Group (Fin n → B)]
    (G : CoordLieGroup B n) (hmul : ∀ a b, G.mul a b = a * b) (he : G.e = 1)
    (v w : GroupLieAlgebra 𝓘(ℝ, Fin n → B) (Fin n → B)) :
    VectorField.mlieBracket 𝓘(ℝ, Fin n → B)
      (mulInvariantVectorField (I := 𝓘(ℝ, Fin n → B)) v)
      (mulInvariantVectorField (I := 𝓘(ℝ, Fin n → B)) w) 1 =
      structureBracketL G G.e
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : Fin n → B) v)
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : Fin n → B) w) := by
  let cast1 := NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : Fin n → B)
  have hinv (u : GroupLieAlgebra 𝓘(ℝ, Fin n → B) (Fin n → B)) :
      (mulInvariantVectorField (I := 𝓘(ℝ, Fin n → B)) u :
        ∀ g, TangentSpace 𝓘(ℝ, Fin n → B) g) = fun g ↦ invariantFieldL G (cast1 u) g := by
    funext g
    have hm := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g * 1))
      (DFunLike.congr_fun
        (mfderiv_eq_fderiv (𝕜 := ℝ) (f := fun x : Fin n → B ↦ g * x) (x := 1)) u)
    have hL : invariantFieldL G (cast1 u) g = fderiv ℝ (fun x : Fin n → B ↦ g * x) 1 (cast1 u) := by
      rw [invariantFieldL_apply, G.coordPsiL_def, G.coordAL_def]
      congr 1; rw [← he]; congr 1; exact funext (hmul g)
    exact hm.trans hL.symm
  have hm := congrFun (VectorField.mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ) (E := Fin n → B)
    (V := fun g ↦ (invariantFieldL G (cast1 v) g : TangentSpace 𝓘(ℝ, Fin n → B) g))
    (W := fun g ↦ (invariantFieldL G (cast1 w) g : TangentSpace 𝓘(ℝ, Fin n → B) g)) (s := univ)) 1
  have hb : VectorField.lieBracket ℝ (invariantFieldL G (cast1 v))
      (invariantFieldL G (cast1 w)) 1 = structureBracketL G G.e (cast1 v) (cast1 w) := by
    conv_lhs => rw [← he]
    rw [lieBracket_invariantFieldL G G.e_mem, invariantFieldL_e G]; rfl
  rw [← VectorField.mlieBracketWithin_univ, hinv v, hinv w]
  exact hm.trans (by rw [VectorField.lieBracketWithin_univ]; exact hb)

/-- Under `LieGroup 𝓘(ℝ, Fin n → B) 2 (Fin n → B)`, Mathlib's `GroupLieAlgebra` bracket agrees
with `structureBracketL` on `CoordLieGroup.ofLieGroup`. -/
theorem groupLieAlgebra_bracket_eq_structureBracketL [Group (Fin n → B)]
    [LieGroup 𝓘(ℝ, Fin n → B) 2 (Fin n → B)]
    (v w : GroupLieAlgebra 𝓘(ℝ, Fin n → B) (Fin n → B)) :
    ⁅v, w⁆ = structureBracketL (CoordLieGroup.ofLieGroup (B := B) (n := n)) 1 v w :=
  (GroupLieAlgebra.bracket_def v w).trans
    (mlieBracket_invariantFieldL_eq (CoordLieGroup.ofLieGroup) (fun _ _ ↦ rfl) rfl v w)

/-- For a global `C³` coordinate Lie group `G` (`G.domain = Set.univ`), Mathlib's
`GroupLieAlgebra` bracket agrees with `structureBracketL G G.e`. -/
theorem groupLieAlgebra_bracket_eq_structureBracketL_of_univ
    (G : CoordLieGroup B n) (huniv : G.domain = Set.univ) [G.IsC3]
    (v w : let _ := G.toGroup huniv; GroupLieAlgebra 𝓘(ℝ, Fin n → B) (Fin n → B)) :
    let _ := G.toGroup huniv; let _ := G.toLieGroup_three huniv
    ⁅v, w⁆ = structureBracketL G G.e
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : Fin n → B) v)
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : Fin n → B) w) := by
  let _ := G.toGroup huniv; let _ := G.toLieGroup_three huniv
  exact (GroupLieAlgebra.bracket_def v w).trans
    (mlieBracket_invariantFieldL_eq G (fun _ _ ↦ rfl) rfl v w)

/-- Lie-algebra equivalence identifying `LieAlgebraL (CoordLieGroup.ofLieGroup)` with Mathlib's
`GroupLieAlgebra 𝓘(ℝ, Fin n → B) (Fin n → B)` when `B` is complete. -/
noncomputable def lieAlgebraLEquivGroupLieAlgebra [CompleteSpace B] [Group (Fin n → B)]
    [LieGroup 𝓘(ℝ, Fin n → B) 2 (Fin n → B)]
    [LieGroup 𝓘(ℝ, Fin n → B) (minSmoothness ℝ 3) (Fin n → B)] :
    let _ : (CoordLieGroup.ofLieGroup (B := B) (n := n)).IsC3 := CoordLieGroup.ofLieGroup_isC3
    LieAlgebraL (CoordLieGroup.ofLieGroup (B := B) (n := n)) ≃ₗ⁅ℝ⁆
      GroupLieAlgebra 𝓘(ℝ, Fin n → B) (Fin n → B) :=
  let _ : (CoordLieGroup.ofLieGroup (B := B) (n := n)).IsC3 := CoordLieGroup.ofLieGroup_isC3
  let c := NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : Fin n → B)
  { toFun := fun x ↦ c.symm x.val, invFun := fun v ↦ ⟨c v⟩
    left_inv := fun _ ↦ by ext i; rfl, right_inv := c.symm_apply_apply
    map_add' := fun x y ↦ map_add c.symm x.val y.val
    map_smul' := fun r x ↦ map_smul c.symm r x.val
    map_lie' := fun {x y} ↦
      (groupLieAlgebra_bracket_eq_structureBracketL (c.symm x.val) (c.symm y.val)).symm }

/-- Lie-algebra equivalence identifying `LieAlgebraL G` of a global `C³` coordinate Lie group
(`G.domain = Set.univ`) with Mathlib's `GroupLieAlgebra 𝓘(ℝ, Fin n → B) (Fin n → B)`. -/
noncomputable def lieAlgebraLEquivGroupLieAlgebra_of_univ [CompleteSpace B]
    (G : CoordLieGroup B n) (huniv : G.domain = Set.univ) [G.IsC3] :
    let _ := G.toGroup huniv; let _ := G.toLieGroup_three huniv
    LieAlgebraL G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, Fin n → B) (Fin n → B) :=
  let _ := G.toGroup huniv; let _ := G.toLieGroup_three huniv
  let c := NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : Fin n → B)
  { toFun := fun x ↦ c.symm x.val, invFun := fun v ↦ ⟨c v⟩
    left_inv := fun _ ↦ by ext i; rfl, right_inv := c.symm_apply_apply
    map_add' := fun x y ↦ map_add c.symm x.val y.val
    map_smul' := fun r x ↦ map_smul c.symm r x.val
    map_lie' := fun {x y} ↦ by
      have h := groupLieAlgebra_bracket_eq_structureBracketL_of_univ G huniv
        (c.symm x.val) (c.symm y.val)
      dsimp only at h
      change ⁅c.symm x.val, c.symm y.val⁆ =
        structureBracketL G G.e (c (c.symm x.val)) (c (c.symm y.val)) at h
      rw [c.apply_symm_apply, c.apply_symm_apply] at h; exact h.symm }

end GroupLieAlgebraBridge

end Papers.arxiv_2510_15925
