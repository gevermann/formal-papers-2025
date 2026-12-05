module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan-Hung Kuan, Jr-Shin Li, "EBIF: Exact
   Bilinearization Iterative Form for Control-Affine Nonlinear Systems", arXiv:2512.17036v1,
   https://arxiv.org/abs/2512.17036v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17036.Defs
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Analysis.Calculus.VectorField

import Mathlib.Algebra.Lie.Prod
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Lie-Bracket Preservation and Pointwise Lie Algebra Rank

This module formalizes the Lie-bracket preservation lemma and pointwise Lie-algebra dimension
equivalence from Section IV and the Appendix of Kuan and Li (`arXiv:2512.17036`).

## Main declarations

- `isPsiRelated_lieBracket`: $\Psi$-relatedness is preserved under the Lie bracket of smooth
  vector fields (`lemma:dimpreserve`).
- `SmoothVectorField`: the real Lie algebra $\mathfrak{X}(\mathbb{R}^n)$ of smooth vector fields
  under `VectorField.lieBracket ℝ`.
- `lieAlgebraAt`: the pointwise Lie algebra $\mathrm{Lie}_x(S) \subseteq \mathbb{R}^n$ generated
  by a set $S$ of smooth vector fields evaluated at $x$.
- `finrank_lieAlgebraAt_eq`: preservation of pointwise Lie algebra dimension under exact
  bilinearization (`lemma:dimpreserve2`).

## Source correspondence

- Appendix Lemma `lemma:dimpreserve`: `isPsiRelated_lieBracket`.
- Lemma 2 (`lemma:dimpreserve2`): `SmoothVectorField`, `lieAlgebraAt`, `finrank_lieAlgebraAt_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2512_17036

open scoped Manifold ContDiff
open Set

/-- **Appendix Lemma `lemma:dimpreserve`**: If smooth vector fields $(f_1, g_1)$ and $(f_2, g_2)$
are $\Psi$-related for a smooth map $\Psi : \mathbb{R}^n \to \mathbb{R}^r$, then their Lie
brackets $[f_1, f_2]$ and $[g_1, g_2]$ are also $\Psi$-related:
$D\Psi(x)([f_1, f_2](x)) = [g_1, g_2](\Psi(x))$. -/
theorem isPsiRelated_lieBracket {n r : ℕ} {Ψ : (Fin n → ℝ) → (Fin r → ℝ)}
    {f₁ f₂ : (Fin n → ℝ) → (Fin n → ℝ)} {g₁ g₂ : (Fin r → ℝ) → (Fin r → ℝ)}
    (hΨ : ContDiff ℝ ∞ Ψ) (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂)
    (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
    (h₁ : IsPsiRelated Ψ f₁ g₁) (h₂ : IsPsiRelated Ψ f₂ g₂) :
    IsPsiRelated Ψ (VectorField.lieBracket ℝ f₁ f₂) (VectorField.lieBracket ℝ g₁ g₂) := by
  intro x
  rw [VectorField.fderiv_apply_lieBracket (𝕜 := ℝ) (n := ∞) hΨ.contDiffAt (by simp)
    (hf₁.differentiable (by simp) x) (hf₂.differentiable (by simp) x)]
  rw [show (fun y ↦ fderiv ℝ Ψ y (f₂ y)) = g₂ ∘ Ψ from funext h₂,
    show (fun y ↦ fderiv ℝ Ψ y (f₁ y)) = g₁ ∘ Ψ from funext h₁]
  have hchain₂ : fderiv ℝ (g₂ ∘ Ψ) x = (fderiv ℝ g₂ (Ψ x)).comp (fderiv ℝ Ψ x) :=
    (((hg₂.differentiable (by simp) (Ψ x)).hasFDerivAt).comp x
      (hΨ.differentiable (by simp) x).hasFDerivAt).fderiv
  have hchain₁ : fderiv ℝ (g₁ ∘ Ψ) x = (fderiv ℝ g₁ (Ψ x)).comp (fderiv ℝ Ψ x) :=
    (((hg₁.differentiable (by simp) (Ψ x)).hasFDerivAt).comp x
      (hΨ.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [hchain₂, hchain₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h₁ x, h₂ x]
  rfl

/-- The real Lie algebra $\mathfrak{X}(\mathbb{R}^n)$ of smooth vector fields on $\mathbb{R}^n$,
equipped with the canonical `VectorField.lieBracket ℝ`. -/
@[ext]
structure SmoothVectorField (n : ℕ) where
  /-- The underlying vector field $\mathbb{R}^n \to \mathbb{R}^n$. -/
  toFun : (Fin n → ℝ) → (Fin n → ℝ)
  /-- Smoothness of the vector field. -/
  contDiff : ContDiff ℝ ∞ toFun

namespace SmoothVectorField

instance {n : ℕ} : Zero (SmoothVectorField n) := ⟨⟨0, contDiff_const⟩⟩
instance {n : ℕ} : Add (SmoothVectorField n) :=
  ⟨fun V W ↦ ⟨V.toFun + W.toFun, V.contDiff.add W.contDiff⟩⟩
instance {n : ℕ} : Neg (SmoothVectorField n) := ⟨fun V ↦ ⟨-V.toFun, V.contDiff.neg⟩⟩
instance {n : ℕ} : Sub (SmoothVectorField n) :=
  ⟨fun V W ↦ ⟨V.toFun - W.toFun, V.contDiff.sub W.contDiff⟩⟩
instance {n : ℕ} : SMul ℝ (SmoothVectorField n) :=
  ⟨fun c V ↦ ⟨c • V.toFun, V.contDiff.const_smul c⟩⟩

instance {n : ℕ} : AddCommGroup (SmoothVectorField n) where
  add_assoc _ _ _ := SmoothVectorField.ext <| add_assoc _ _ _
  zero_add _ := SmoothVectorField.ext <| zero_add _
  add_zero _ := SmoothVectorField.ext <| add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := SmoothVectorField.ext <| neg_add_cancel _
  add_comm _ _ := SmoothVectorField.ext <| add_comm _ _
  sub_eq_add_neg _ _ := SmoothVectorField.ext <| sub_eq_add_neg _ _

instance {n : ℕ} : Module ℝ (SmoothVectorField n) where
  one_smul _ := SmoothVectorField.ext <| one_smul ℝ _
  mul_smul _ _ _ := SmoothVectorField.ext <| mul_smul _ _ _
  smul_zero _ := SmoothVectorField.ext <| smul_zero _
  smul_add _ _ _ := SmoothVectorField.ext <| smul_add _ _ _
  add_smul _ _ _ := SmoothVectorField.ext <| add_smul _ _ _
  zero_smul _ := SmoothVectorField.ext <| zero_smul ℝ _

noncomputable instance {n : ℕ} : Bracket (SmoothVectorField n) (SmoothVectorField n) :=
  ⟨fun V W ↦ ⟨VectorField.lieBracket ℝ V.toFun W.toFun,
    V.contDiff.lieBracket_vectorField W.contDiff (by simp)⟩⟩

noncomputable instance {n : ℕ} : LieRing (SmoothVectorField n) where
  add_lie V₁ V₂ W := SmoothVectorField.ext <| funext fun x ↦
    VectorField.lieBracket_add_left (V₁.contDiff.differentiable (by simp) x)
      (V₂.contDiff.differentiable (by simp) x)
  lie_add V W₁ W₂ := SmoothVectorField.ext <| funext fun x ↦
    VectorField.lieBracket_add_right (W₁.contDiff.differentiable (by simp) x)
      (W₂.contDiff.differentiable (by simp) x)
  lie_self V := SmoothVectorField.ext <| VectorField.lieBracket_self
  leibniz_lie U V W := SmoothVectorField.ext <| funext fun x ↦
    VectorField.leibniz_identity_lieBracket (𝕜 := ℝ) (n := ∞) (by simp)
      U.contDiff.contDiffAt V.contDiff.contDiffAt W.contDiff.contDiffAt

noncomputable instance {n : ℕ} : LieAlgebra ℝ (SmoothVectorField n) where
  lie_smul c V W := SmoothVectorField.ext <| funext fun x ↦
    VectorField.lieBracket_const_smul_right (W.contDiff.differentiable (by simp) x)

@[simp] theorem zero_toFun {n : ℕ} : (0 : SmoothVectorField n).toFun = 0 := rfl
@[simp] theorem add_toFun {n : ℕ} (V W : SmoothVectorField n) :
    (V + W).toFun = V.toFun + W.toFun := rfl
@[simp] theorem smul_toFun {n : ℕ} (c : ℝ) (V : SmoothVectorField n) :
    (c • V).toFun = c • V.toFun := rfl
@[simp] theorem lie_toFun {n : ℕ} (V W : SmoothVectorField n) :
    ⁅V, W⁆.toFun = VectorField.lieBracket ℝ V.toFun W.toFun := rfl

/-- Pointwise evaluation $V \mapsto V(x)$ as an $\mathbb{R}$-linear map
$\mathfrak{X}(\mathbb{R}^n) \to \mathbb{R}^n$. -/
def evalAtLinearMap {n : ℕ} (x : Fin n → ℝ) :
    SmoothVectorField n →ₗ[ℝ] (Fin n → ℝ) where
  toFun V := V.toFun x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end SmoothVectorField

/-- The pointwise Lie algebra $\mathrm{Lie}_x(S) \subseteq \mathbb{R}^n$ generated by a set $S$ of
smooth vector fields and evaluated at $x \in \mathbb{R}^n$. -/
noncomputable def lieAlgebraAt {n : ℕ} (S : Set (SmoothVectorField n)) (x : Fin n → ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  (LieSubalgebra.lieSpan ℝ (SmoothVectorField n) S).toSubmodule.map
    (SmoothVectorField.evalAtLinearMap x)

/-- The generating family $\{f, g_1, \dots, g_m\} \subset \mathfrak{X}(\mathbb{R}^n)$ of a smooth
control-affine system as a subset of `SmoothVectorField n`. -/
def ControlAffineSystem.smoothVectorFieldSet {n m : ℕ} (sys : ControlAffineSystem n m) :
    Set (SmoothVectorField n) :=
  Set.range (fun i : Option (Fin m) ↦ ⟨sys.vectorFields i, sys.contDiff_vectorFields i⟩)

/-- **Lemma 2 (`lemma:dimpreserve2`)**: For any exact bilinearization pair $(\Sigma, \Sigma_b)$
under a smooth embedding $\Psi : \mathbb{R}^n \hookrightarrow \mathbb{R}^r$, the pointwise
dimension of the Lie algebra generated by the system vector fields is preserved:
$$\dim\bigl(\mathrm{Lie}_x\{f, g_1, \dots, g_m\}\bigr) =
  \dim\bigl(\mathrm{Lie}_{\Psi(x)}\{\bar{f}, \bar{g}_1, \dots, \bar{g}_m\}\bigr)$$
for all $x \in \mathbb{R}^n$. -/
theorem finrank_lieAlgebraAt_eq {n r m : ℕ} {sys : ControlAffineSystem n m}
    {bsys : BilinearSystem r m} {Ψ : (Fin n → ℝ) → (Fin r → ℝ)}
    (hpair : IsExactBilinearizationPair sys bsys Ψ) (x : Fin n → ℝ) :
    Module.finrank ℝ (lieAlgebraAt sys.smoothVectorFieldSet x) =
      Module.finrank ℝ (lieAlgebraAt bsys.toControlAffine.smoothVectorFieldSet (Ψ x)) := by
  have hΨ_cd : ContDiff ℝ ∞ Ψ := contMDiff_iff_contDiff.mp hpair.1.contMDiff
  have hrel := isPsiRelated_of_isExactBilinearizationPair hpair
  let P : LieSubalgebra ℝ (SmoothVectorField n × SmoothVectorField r) :=
    { carrier := {p | IsPsiRelated Ψ p.1.toFun p.2.toFun}
      zero_mem' := fun y ↦ by simp [SmoothVectorField.zero_toFun]
      add_mem' := fun hp hq y ↦ by
        simpa [SmoothVectorField.add_toFun, map_add] using congrArg₂ (· + ·) (hp y) (hq y)
      smul_mem' := fun c _ hp y ↦ by
        simpa [SmoothVectorField.smul_toFun, map_smul] using congrArg (c • ·) (hp y)
      lie_mem' := fun {p q} hp hq ↦
        isPsiRelated_lieBracket hΨ_cd p.1.contDiff q.1.contDiff p.2.contDiff q.2.contDiff hp hq }
  let genPairs : Set (SmoothVectorField n × SmoothVectorField r) :=
    Set.range fun i : Option (Fin m) ↦
      (⟨sys.vectorFields i, sys.contDiff_vectorFields i⟩,
        ⟨bsys.toControlAffine.vectorFields i, bsys.toControlAffine.contDiff_vectorFields i⟩)
  let Lpair : LieSubalgebra ℝ (SmoothVectorField n × SmoothVectorField r) :=
    LieSubalgebra.lieSpan ℝ _ genPairs
  have hLpair_le : Lpair ≤ P := by
    rw [LieSubalgebra.lieSpan_le]; rintro _ ⟨i, rfl⟩
    cases i with | none => exact hrel.1 | some j => exact hrel.2 j
  let fstHom : SmoothVectorField n × SmoothVectorField r →ₗ⁅ℝ⁆ SmoothVectorField n :=
    { toLinearMap := LinearMap.fst ℝ _ _, map_lie' := fun {_ _} ↦ rfl }
  let sndHom : SmoothVectorField n × SmoothVectorField r →ₗ⁅ℝ⁆ SmoothVectorField r :=
    { toLinearMap := LinearMap.snd ℝ _ _, map_lie' := fun {_ _} ↦ rfl }
  have hfst_map :
      Lpair.map fstHom =
        LieSubalgebra.lieSpan ℝ (SmoothVectorField n) sys.smoothVectorFieldSet := by
    refine le_antisymm ?_ ?_
    · rw [LieSubalgebra.map_le_iff_le_comap, LieSubalgebra.lieSpan_le]
      rintro _ ⟨i, rfl⟩; exact LieSubalgebra.subset_lieSpan ⟨i, rfl⟩
    · rw [LieSubalgebra.lieSpan_le]
      rintro _ ⟨i, rfl⟩; exact ⟨_, LieSubalgebra.subset_lieSpan ⟨i, rfl⟩, rfl⟩
  have hsnd_map :
      Lpair.map sndHom =
        LieSubalgebra.lieSpan ℝ (SmoothVectorField r)
          bsys.toControlAffine.smoothVectorFieldSet := by
    refine le_antisymm ?_ ?_
    · rw [LieSubalgebra.map_le_iff_le_comap, LieSubalgebra.lieSpan_le]
      rintro _ ⟨i, rfl⟩; exact LieSubalgebra.subset_lieSpan ⟨i, rfl⟩
    · rw [LieSubalgebra.lieSpan_le]
      rintro _ ⟨i, rfl⟩; exact ⟨_, LieSubalgebra.subset_lieSpan ⟨i, rfl⟩, rfl⟩
  have hmap_eq :
      lieAlgebraAt bsys.toControlAffine.smoothVectorFieldSet (Ψ x) =
        (lieAlgebraAt sys.smoothVectorFieldSet x).map (fderiv ℝ Ψ x).toLinearMap := by
    ext w
    simp only [lieAlgebraAt, Submodule.mem_map, LieSubalgebra.mem_toSubmodule,
      SmoothVectorField.evalAtLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨W, hW, rfl⟩; rw [← hsnd_map] at hW; obtain ⟨p, hp, rfl⟩ := hW
      exact ⟨p.1.toFun x, ⟨p.1, hfst_map ▸ ⟨p, hp, rfl⟩, rfl⟩, hLpair_le hp x⟩
    · rintro ⟨v, ⟨V, hV, rfl⟩, rfl⟩; rw [← hfst_map] at hV; obtain ⟨p, hp, rfl⟩ := hV
      exact ⟨p.2, hsnd_map ▸ ⟨p, hp, rfl⟩, (hLpair_le hp x).symm⟩
  have hinj : Function.Injective (fderiv ℝ Ψ x).toLinearMap :=
    (hΨ_cd.contDiffOn.isImmersionAt_iff_injective_fderiv isOpen_univ (mem_univ x)
      (by simp)).mp (TauCeti.isImmersion_iff_forall_isImmersionAt.mp hpair.1.isImmersion x)
  rw [hmap_eq]
  exact (Submodule.equivMapOfInjective (fderiv ℝ Ψ x).toLinearMap hinj _).finrank_eq

end Papers.arxiv_2512_17036
