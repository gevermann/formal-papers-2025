module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peigen Cao, "Modules determined by their
   Newton polytopes", arXiv:2501.07310, https://arxiv.org/abs/2501.07310, DOI:
   https://doi.org/10.1016/j.jpaa.2026.108310. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2501_07310.ErrataAlgebra

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Translate
import TauCeti.Algebra.Module.AuslanderReiten.HomCokernel
import TauCeti.Algebra.Module.ProjectiveCover.Simple

/-!
# Errata Part 2: Counterexample to Unweighted $\delta$-Vector Semistability Over Non-Splitting
Fields

Constructs the 4-dimensional brick `triRealComplexModU` and basic $\tau$-tilting pair
`(triRealComplexModM, 0)` over `TriRealComplex` inside `namespace Papers.arxiv_2501_07310`,
showing that $\delta = (3, -2)$ satisfies $P_1 \notin \mathrm{Fac}(M)$ while every quotient
$X$ of $P_1$ has unweighted $\langle \delta, \underline{\dim}(X) \rangle \ge 0$.

## Main declarations

* `Papers.arxiv_2501_07310.triRealComplexModU`,
  `Papers.arxiv_2501_07310.isBrick_triRealComplexModU`,
  `Papers.arxiv_2501_07310.triRealComplexModM`,
  `Papers.arxiv_2501_07310.isBasicModule_triRealComplexModM`,
  `Papers.arxiv_2501_07310.numIndecSummands_triRealComplexModM`,
  `Papers.arxiv_2501_07310.numIndecSummands_triRealComplexRegular`,
  `Papers.arxiv_2501_07310.deltaVector_triRealComplexModM`,
  `Papers.arxiv_2501_07310.isTauRigid_triRealComplexModM`.
* `Papers.arxiv_2501_07310.not_facClass_triRealComplexProjOne`,
  `Papers.arxiv_2501_07310.forall_quotient_deltaPairing_nonneg_triRealComplexProjOne`,
  `Papers.arxiv_2501_07310.not_facClass_eq_unweighted_semistable_of_nonSplit`.

## Source correspondence

* `main.tex`: Erratum for Lemma `\ref{lem:delta}` (ii)
  (lines 380–388).

## Formalization Notes

Refutes the unweighted equality $\mathrm{Fac}\, M = \overline{\mathcal{T}}_\delta$ of Lemma
`\ref{lem:delta}` (ii) over non-splitting fields (`TriRealComplex` over $\mathbb{R}$).
-/

@[expose] public section

namespace Papers.arxiv_2501_07310

open CategoryTheory CategoryTheory.Limits ModuleCat PaperLib.ModuleCat TauCeti
open MulOpposite (op unop)
open scoped ModuleCat ZeroObject

/-! ### 3. The 4-Dimensional Brick `U` and Basic $\tau$-Tilting Module `M = U ⊞ S₁` -/

section BrickAndTauTiltingModule

/-- Carrier of the 4-dimensional brick `U = ℝ × ℝ × ℂ` in `ModuleCat.{0} TriRealComplexᵐᵒᵖ`. -/
@[ext] structure TriModU where
  /-- First real coordinate. -/
  r₁ : ℝ
  /-- Second real coordinate. -/
  r₂ : ℝ
  /-- Complex coordinate. -/
  v : ℂ

/-- Additive commutative group structure on `TriModU`. -/
instance instAddCommGroupTriModU : AddCommGroup TriModU where
  add x y := ⟨x.r₁ + y.r₁, x.r₂ + y.r₂, x.v + y.v⟩; zero := ⟨0, 0, 0⟩; neg x := ⟨-x.r₁, -x.r₂, -x.v⟩
  sub x y := ⟨x.r₁ - y.r₁, x.r₂ - y.r₂, x.v - y.v⟩; nsmul n x := ⟨n • x.r₁, n • x.r₂, n • x.v⟩
  zsmul n x := ⟨n • x.r₁, n • x.r₂, n • x.v⟩
  add_assoc _ _ _ := (by ext <;> exact add_assoc _ _ _)
  zero_add _ := (by ext <;> exact zero_add _); add_zero _ := (by ext <;> exact add_zero _)
  nsmul_zero _ := (by ext <;> exact zero_nsmul _)
  nsmul_succ _ _ := (by ext <;> exact succ_nsmul _ _)
  sub_eq_add_neg _ _ := (by ext <;> exact sub_eq_add_neg _ _)
  zsmul_zero' _ := (by ext <;> exact zero_zsmul _)
  zsmul_succ' n _ := (by ext <;> exact SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := (by ext <;> exact SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := (by ext <;> exact neg_add_cancel _)
  add_comm _ _ := (by ext <;> exact add_comm _ _)

/-- Right `TriRealComplex`-module structure on `TriModU`. -/
instance instModuleTriModU : Module TriRealComplexᵐᵒᵖ TriModU where
  smul a x := ⟨x.r₁ * a.unop.r, x.r₂ * a.unop.r,
    ((x.r₂ : ℂ) - Complex.I * (x.r₁ : ℂ)) * a.unop.w + x.v * a.unop.z⟩
  one_smul _ := TriModU.ext (mul_one _) (mul_one _) (by change _ * 0 + _ * 1 = _; simp)
  mul_smul _ _ _ := TriModU.ext (by change _ * (_ * _) = (_ * _) * _; ring)
    (by change _ * (_ * _) = (_ * _) * _; ring) (by
      change ((_ : ℂ) - _ * _) * (_ * _ + _ * _) + _ * (_ * _) =
        (((_ * _ : ℝ) : ℂ) - _ * ((_ * _ : ℝ) : ℂ)) * _ + (_ * _ + _ * _) * _; push_cast; ring)
  smul_zero _ := TriModU.ext (zero_mul _) (zero_mul _) (by
    change (((0 : ℝ) : ℂ) - _ * ((0 : ℝ) : ℂ)) * _ + 0 * _ = 0; simp)
  smul_add _ _ _ := TriModU.ext (add_mul _ _ _) (add_mul _ _ _) (by
    change (((_ + _ : ℝ) : ℂ) - _ * ((_ + _ : ℝ) : ℂ)) * _ + (_ + _) * _ =
      (((_ : ℂ) - _ * _) * _ + _ * _) + (((_ : ℂ) - _ * _) * _ + _ * _); push_cast; ring)
  add_smul _ _ _ := TriModU.ext (mul_add _ _ _) (mul_add _ _ _) (by
    change ((_ : ℂ) - _ * _) * (_ + _) + _ * (_ + _) =
      ((_ : ℂ) * _ + _ * _) + ((_ : ℂ) * _ + _ * _); ring)
  zero_smul _ := TriModU.ext (mul_zero _) (mul_zero _) (by
    change ((_ : ℂ) - _ * _) * 0 + _ * 0 = 0; simp)

/-- The 4-dimensional brick `U` in `ModuleCat.{0} TriRealComplexᵐᵒᵖ`. -/
def triRealComplexModU : ModuleCat.{0} TriRealComplexᵐᵒᵖ := ModuleCat.of _ TriModU

private lemma modU_ext {x y : triRealComplexModU} (h1 : x.r₁ = y.r₁) (h2 : x.r₂ = y.r₂)
    (h3 : x.v = y.v) : x = y := TriModU.ext h1 h2 h3
@[simp] private lemma modU_smul_r₁ (a : TriRealComplexᵐᵒᵖ) (x : triRealComplexModU) :
    (a • x).r₁ = x.r₁ * a.unop.r := rfl
@[simp] private lemma modU_smul_r₂ (a : TriRealComplexᵐᵒᵖ) (x : triRealComplexModU) :
    (a • x).r₂ = x.r₂ * a.unop.r := rfl
@[simp] private lemma modU_smul_v (a : TriRealComplexᵐᵒᵖ) (x : triRealComplexModU) :
    (a • x).v = ((x.r₂ : ℂ) - Complex.I * (x.r₁ : ℂ)) * a.unop.w + x.v * a.unop.z := rfl

private def modULinearEquiv : (triRealComplexModU : Type) ≃ₗ[ℝ] ℝ × ℝ × ℂ where
  toFun x := (x.r₁, x.r₂, x.v); invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl
  map_smul' c x := by
    ext
    · change x.r₁ * c = c * x.r₁; ring
    · change x.r₂ * c = c * x.r₂; ring
    · change ((x.r₂ : ℂ) - Complex.I * (x.r₁ : ℂ)) * 0 + x.v * (c : ℂ) = c • x.v
      rw [Complex.real_smul]; ring

/-- `U` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalTriModU : FiniteDimensional ℝ triRealComplexModU :=
  modULinearEquiv.symm.finiteDimensional
/-- `U` is finitely generated over `TriRealComplexᵐᵒᵖ`. -/
instance instModuleFiniteTriModU : Module.Finite TriRealComplexᵐᵒᵖ triRealComplexModU :=
  Module.Finite.of_restrictScalars_finite ℝ _ triRealComplexModU

private lemma triModU_decomp (x : triRealComplexModU) :
    x = (algebraMap ℝ TriRealComplexᵐᵒᵖ x.r₁) • (⟨1, 0, 0⟩ : triRealComplexModU) +
      (algebraMap ℝ TriRealComplexᵐᵒᵖ x.r₂) • (⟨0, 1, 0⟩ : triRealComplexModU) +
      op (⟨0, x.v, 0⟩ : TriRealComplex) • (⟨0, 0, 1⟩ : triRealComplexModU) :=
  modU_ext (by change x.r₁ = 1 * x.r₁ + 0 * x.r₂ + 0 * 0; ring)
    (by change x.r₂ = 0 * x.r₁ + 1 * x.r₂ + 0 * 0; ring)
    (by change x.v = ((0 : ℂ) - _ * 1) * 0 + 0 * (x.r₁ : ℂ) +
      (((1 : ℂ) - _ * 0) * 0 + 0 * (x.r₂ : ℂ)) + (((0 : ℂ) - _ * 0) * 0 + 1 * x.v); simp)

private def modUEndOfComplex (c : ℂ) : triRealComplexModU ⟶ triRealComplexModU :=
  ModuleCat.ofHom
    { toFun := fun x ↦ ⟨c.re * x.r₁ - c.im * x.r₂, c.im * x.r₁ + c.re * x.r₂, c * x.v⟩
      map_add' := fun x y ↦ modU_ext
        (by change c.re * (x.r₁ + y.r₁) - c.im * (x.r₂ + y.r₂) =
          (c.re * x.r₁ - c.im * x.r₂) + (c.re * y.r₁ - c.im * y.r₂); ring)
        (by change c.im * (x.r₁ + y.r₁) + c.re * (x.r₂ + y.r₂) =
          (c.im * x.r₁ + c.re * x.r₂) + (c.im * y.r₁ + c.re * y.r₂); ring)
        (by change c * (x.v + y.v) = c * x.v + c * y.v; ring)
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
        refine modU_ext
          (by change c.re * (x.r₁ * a.r) - c.im * (x.r₂ * a.r) =
            (c.re * x.r₁ - c.im * x.r₂) * a.r; ring)
          (by change c.im * (x.r₁ * a.r) + c.re * (x.r₂ * a.r) =
            (c.im * x.r₁ + c.re * x.r₂) * a.r; ring) ?_
        have hcomp : ((c.im * x.r₁ + c.re * x.r₂ : ℝ) : ℂ) -
            Complex.I * ((c.re * x.r₁ - c.im * x.r₂ : ℝ) : ℂ) =
            c * ((x.r₂ : ℂ) - Complex.I * (x.r₁ : ℂ)) := by apply Complex.ext <;> simp <;> ring
        change c * (((x.r₂ : ℂ) - Complex.I * (x.r₁ : ℂ)) * a.w + x.v * a.z) =
          (((c.im * x.r₁ + c.re * x.r₂ : ℝ) : ℂ) -
            Complex.I * ((c.re * x.r₁ - c.im * x.r₂ : ℝ) : ℂ)) * a.w + (c * x.v) * a.z
        rw [hcomp]; ring }

private lemma modU_e1_u1 :
    op (⟨1, 0, 0⟩ : TriRealComplex) • (⟨1, 0, 0⟩ : triRealComplexModU) = ⟨1, 0, 0⟩ :=
  modU_ext (by change (1 : ℝ) * 1 = 1; ring) (by change (0 : ℝ) * 1 = 0; ring)
    (by change ((0 : ℂ) - _ * 1) * 0 + 0 * 0 = 0; simp)

private lemma modU_e1_u2 :
    op (⟨1, 0, 0⟩ : TriRealComplex) • (⟨0, 1, 0⟩ : triRealComplexModU) = ⟨0, 1, 0⟩ :=
  modU_ext (by change (0 : ℝ) * 1 = 0; ring) (by change (1 : ℝ) * 1 = 1; ring)
    (by change ((1 : ℂ) - _ * 0) * 0 + 0 * 0 = 0; simp)

private lemma modU_e2_u3 :
    op (⟨0, 1, 0⟩ : TriRealComplex) • (⟨0, 0, 1⟩ : triRealComplexModU) = ⟨0, 0, 1⟩ :=
  modU_ext (by change (0 : ℝ) * 0 = 0; ring) (by change (0 : ℝ) * 0 = 0; ring)
    (by change ((0 : ℂ) - _ * 0) * 0 + 1 * 1 = 1; simp)

private lemma modU_w_u2 :
    op (⟨0, 0, 1⟩ : TriRealComplex) • (⟨0, 1, 0⟩ : triRealComplexModU) = ⟨0, 0, 1⟩ :=
  modU_ext (by change (0 : ℝ) * 0 = 0; ring) (by change (1 : ℝ) * 0 = 0; ring)
    (by change ((1 : ℂ) - _ * 0) * 1 + 0 * 0 = 1; simp)

private lemma modU_w_u1 :
    op (⟨0, 0, 1⟩ : TriRealComplex) • (⟨1, 0, 0⟩ : triRealComplexModU) =
      op (⟨0, -Complex.I, 0⟩ : TriRealComplex) • ⟨0, 0, 1⟩ :=
  modU_ext (by change (1 : ℝ) * 0 = 0 * 0; ring) (by change (0 : ℝ) * 0 = 0 * 0; ring)
    (by change ((0 : ℂ) - Complex.I * 1) * 1 + 0 * 0 =
          ((0 : ℂ) - _ * 0) * 0 + 1 * (-Complex.I); simp)

/-- `U` is a brick (`End(U) ≅ ℂ`). -/
theorem isBrick_triRealComplexModU : IsBrick triRealComplexModU := by
  refine ⟨fun hz ↦ ?_, fun f hf ↦ ?_⟩
  · let _ := ModuleCat.isZero_iff_subsingleton.mp hz
    exact one_ne_zero (congrArg TriModU.r₁ (@Subsingleton.elim ↑triRealComplexModU _ ⟨1, 0, 0⟩ 0))
  · let u₁ : triRealComplexModU := ⟨1, 0, 0⟩; let u₂ : triRealComplexModU := ⟨0, 1, 0⟩
    let u₃ : triRealComplexModU := ⟨0, 0, 1⟩
    have hf1_v : (f.hom u₁).v = 0 :=
      (congrArg (fun z : triRealComplexModU ↦ z.v)
        ((f.hom.map_smul (op (⟨1, 0, 0⟩ : TriRealComplex)) u₁).symm.trans
          (congrArg f.hom modU_e1_u1))).symm.trans (by simp)
    have hf2_v : (f.hom u₂).v = 0 :=
      (congrArg (fun z : triRealComplexModU ↦ z.v)
        ((f.hom.map_smul (op (⟨1, 0, 0⟩ : TriRealComplex)) u₂).symm.trans
          (congrArg f.hom modU_e1_u2))).symm.trans (by simp)
    have hf3_r : (f.hom u₃).r₁ = 0 ∧ (f.hom u₃).r₂ = 0 := by
      have h' := (f.hom.map_smul (op (⟨0, 1, 0⟩ : TriRealComplex)) u₃).symm.trans
        (congrArg f.hom modU_e2_u3)
      exact ⟨(congrArg (fun z : triRealComplexModU ↦ z.r₁) h').symm.trans (by simp),
        (congrArg (fun z : triRealComplexModU ↦ z.r₂) h').symm.trans (by simp)⟩
    let c : ℂ := (f.hom u₃).v
    have hc2 : ((f.hom u₂).r₂ : ℂ) - Complex.I * ((f.hom u₂).r₁ : ℂ) = c := by
      have hv := congrArg (fun z : triRealComplexModU ↦ z.v) <|
        (f.hom.map_smul (op (⟨0, 0, 1⟩ : TriRealComplex)) u₂).symm.trans (congrArg f.hom modU_w_u2)
      simpa [c, hf2_v] using hv
    have ha2 : (f.hom u₂).r₂ = c.re ∧ (f.hom u₂).r₁ = -c.im := by
      have := Complex.ext_iff.mp hc2
      exact ⟨by simpa using this.1,
        by linarith [show -(f.hom u₂).r₁ = c.im from by simpa using this.2]⟩
    have hc1 : ((f.hom u₁).r₂ : ℂ) - Complex.I * ((f.hom u₁).r₁ : ℂ) = c * (-Complex.I) := by
      have hv := congrArg (fun z : triRealComplexModU ↦ z.v)
        (((f.hom.map_smul (op (⟨0, 0, 1⟩ : TriRealComplex)) u₁).symm.trans
          (congrArg f.hom modU_w_u1)).trans (f.hom.map_smul _ _))
      simpa [c, hf1_v] using hv
    have ha1 : (f.hom u₁).r₁ = c.re ∧ (f.hom u₁).r₂ = c.im := by
      have h := Complex.ext_iff.mp hc1
      have hre : (f.hom u₁).r₂ = c.im := by simpa [Complex.mul_re] using h.1
      have him : -(f.hom u₁).r₁ = -c.re := by simpa [Complex.mul_im] using h.2
      exact ⟨by linarith, hre⟩
    have hf_eq : f = modUEndOfComplex c := by
      apply ModuleCat.hom_ext; refine LinearMap.ext fun (x : triRealComplexModU) ↦ ?_
      have hfx : f.hom x = (algebraMap ℝ TriRealComplexᵐᵒᵖ x.r₁) • f.hom u₁ +
          (algebraMap ℝ TriRealComplexᵐᵒᵖ x.r₂) • f.hom u₂ +
          op (⟨0, x.v, 0⟩ : TriRealComplex) • f.hom u₃ := by
        have hx := congrArg f.hom (triModU_decomp x)
        erw [map_add, map_add, f.hom.map_smul, f.hom.map_smul, f.hom.map_smul] at hx; exact hx
      rw [hfx]; refine modU_ext ?_ ?_ ?_
      · change (f.hom u₁).r₁ * x.r₁ + (f.hom u₂).r₁ * x.r₂ + (f.hom u₃).r₁ * 0 =
          c.re * x.r₁ - c.im * x.r₂; rw [ha1.1, ha2.2]; ring
      · change (f.hom u₁).r₂ * x.r₁ + (f.hom u₂).r₂ * x.r₂ + (f.hom u₃).r₂ * 0 =
          c.im * x.r₁ + c.re * x.r₂; rw [ha1.2, ha2.1]; ring
      · change (((f.hom u₁).r₂ : ℂ) - _ * _) * 0 + (f.hom u₁).v * (x.r₁ : ℂ) +
          ((((f.hom u₂).r₂ : ℂ) - _ * _) * 0 + (f.hom u₂).v * (x.r₂ : ℂ)) +
          ((((f.hom u₃).r₂ : ℂ) - _ * _) * 0 + (f.hom u₃).v * x.v) = c * x.v
        rw [hf1_v, hf2_v]; simp [c]
    have hc0 : c ≠ 0 := fun hc ↦ hf <| by
      rw [hf_eq, hc]; apply ModuleCat.hom_ext; refine LinearMap.ext fun x ↦ modU_ext
        (by change (0 : ℂ).re * x.r₁ - (0 : ℂ).im * x.r₂ = 0; simp)
        (by change (0 : ℂ).im * x.r₁ + (0 : ℂ).re * x.r₂ = 0; simp)
        (by change (0 : ℂ) * x.v = 0; simp)
    have hcomp : ∀ c₁ c₂ : ℂ,
        modUEndOfComplex c₁ ≫ modUEndOfComplex c₂ = modUEndOfComplex (c₂ * c₁) := fun c₁ c₂ ↦ by
      apply ModuleCat.hom_ext; refine LinearMap.ext fun x ↦ modU_ext ?_ ?_ ?_
      · change c₂.re * (c₁.re * x.r₁ - c₁.im * x.r₂) - c₂.im * (c₁.im * x.r₁ + c₁.re * x.r₂) =
          (c₂ * c₁).re * x.r₁ - (c₂ * c₁).im * x.r₂; simp [Complex.mul_re, Complex.mul_im]; ring
      · change c₂.im * (c₁.re * x.r₁ - c₁.im * x.r₂) + c₂.re * (c₁.im * x.r₁ + c₁.re * x.r₂) =
          (c₂ * c₁).im * x.r₁ + (c₂ * c₁).re * x.r₂; simp [Complex.mul_re, Complex.mul_im]; ring
      · change c₂ * (c₁ * x.v) = (c₂ * c₁) * x.v; ring
    have hone : modUEndOfComplex 1 = 𝟙 triRealComplexModU := by
      apply ModuleCat.hom_ext; refine LinearMap.ext fun x ↦ modU_ext
        (by change 1 * x.r₁ - 0 * x.r₂ = x.r₁; ring) (by change 0 * x.r₁ + 1 * x.r₂ = x.r₂; ring)
        (by change (1 : ℂ) * x.v = x.v; ring)
    refine ⟨⟨modUEndOfComplex c⁻¹,
      by rw [hf_eq, hcomp, inv_mul_cancel₀ hc0, hone],
      by rw [hf_eq, hcomp, mul_inv_cancel₀ hc0, hone]⟩⟩

/-- `U` is indecomposable. -/
theorem indecomposable_triRealComplexModU : Indecomposable triRealComplexModU :=
  isBrick_triRealComplexModU.indecomposable

private lemma s1_ext {x y : triRealComplexSimpleOne} (h : x.val = y.val) : x = y :=
  TriSimpleOne.ext h
private lemma s2_ext {x y : triRealComplexSimpleTwo} (h : x.val = y.val) : x = y :=
  TriSimpleTwo.ext h
private lemma p1_ext {x y : triRealComplexProjOne} (hr : x.r = y.r) (hw : x.w = y.w) : x = y :=
  TriProjOne.ext hr hw

private lemma dimVector_simple_eq (i : Fin 2)
    [IsNoetherian TriRealComplexᵐᵒᵖ (triRealComplexSimpleFamily i)]
    [IsArtinian TriRealComplexᵐᵒᵖ (triRealComplexSimpleFamily i)] :
    dimVector triRealComplexSimpleFamily (triRealComplexSimpleFamily i) =
      fun j ↦ if j = i then 1 else 0 := by
  have : ∀ j, FiniteDimensional ℝ (triRealComplexSimpleFamily j) :=
    finiteDimensional_triRealComplexSimpleFamily
  fin_cases i
  · change dimVector triRealComplexSimpleFamily triRealComplexSimpleOne = _
    funext j; rw [dimVector_apply]; have := isSimpleModule_triRealComplexSimpleFamily j
    fin_cases j
    · change TauCeti.jordanHolderMultiplicity TriRealComplexᵐᵒᵖ triRealComplexSimpleOne
          triRealComplexSimpleOne = 1
      exact TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _
        (LinearEquiv.refl _ _)
    · change TauCeti.jordanHolderMultiplicity TriRealComplexᵐᵒᵖ triRealComplexSimpleOne
          triRealComplexSimpleTwo = 0
      exact TauCeti.jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _
        ⟨fun e ↦ triRealComplexSimple_not_iso 1 0 (by decide)
          ⟨{ hom := ModuleCat.ofHom e.symm.toLinearMap
             inv := ModuleCat.ofHom e.toLinearMap
             hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ e.right_inv _)
             inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ e.left_inv _) }⟩⟩
  · change dimVector triRealComplexSimpleFamily triRealComplexSimpleTwo = _
    funext j; rw [dimVector_apply]; have := isSimpleModule_triRealComplexSimpleFamily j
    fin_cases j
    · change TauCeti.jordanHolderMultiplicity TriRealComplexᵐᵒᵖ triRealComplexSimpleTwo
          triRealComplexSimpleOne = 0
      exact TauCeti.jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _
        ⟨fun e ↦ triRealComplexSimple_not_iso 0 1 (by decide)
          ⟨{ hom := ModuleCat.ofHom e.symm.toLinearMap
             inv := ModuleCat.ofHom e.toLinearMap
             hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ e.right_inv _)
             inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ e.left_inv _) }⟩⟩
    · change TauCeti.jordanHolderMultiplicity TriRealComplexᵐᵒᵖ triRealComplexSimpleTwo
          triRealComplexSimpleTwo = 1
      exact TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _
        (LinearEquiv.refl _ _)

/-- `U` is not isomorphic to `S₁`. -/
theorem triRealComplexModU_not_iso_simpleOne :
    ¬ Nonempty (triRealComplexModU ≅ triRealComplexSimpleOne) := fun ⟨e⟩ ↦ by
  have h4 : Module.finrank ℝ triRealComplexModU = 4 := by
    rw [modULinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_self, Complex.finrank_real_complex]
  have h1 : Module.finrank ℝ triRealComplexSimpleOne = 1 := by
    let e1 : (triRealComplexSimpleOne : Type) ≃ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x.val, invFun := fun r ↦ ⟨r⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun r x ↦ mul_comm x.val r }
    rw [e1.finrank_eq, Module.finrank_self]
  have := (e.toLinearEquiv.restrictScalars ℝ).finrank_eq; omega

/-- The basic `τ`-tilting module `M = U ⊞ S₁` in `ModuleCat.{0} TriRealComplexᵐᵒᵖ`. -/
noncomputable def triRealComplexModM : ModuleCat.{0} TriRealComplexᵐᵒᵖ :=
  triRealComplexModU ⊞ triRealComplexSimpleOne

/-- `M = U ⊞ S₁` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalTriModM : FiniteDimensional ℝ triRealComplexModM :=
  (finDimProp_iff ℝ TriRealComplexᵐᵒᵖ _).mp ((finDimProp ℝ TriRealComplexᵐᵒᵖ).prop_biprod
    ((finDimProp_iff ℝ _ _).mpr inferInstance) ((finDimProp_iff ℝ _ _).mpr inferInstance))
/-- `M = U ⊞ S₁` is finitely generated over `TriRealComplexᵐᵒᵖ`. -/
instance instModuleFiniteTriModM : Module.Finite TriRealComplexᵐᵒᵖ triRealComplexModM :=
  Module.Finite.of_restrictScalars_finite ℝ _ triRealComplexModM

private noncomputable def biprodIsoBiproduct2 (X Y : ModuleCat.{0} TriRealComplexᵐᵒᵖ) :
    X ⊞ Y ≅ biproduct ![X, Y] where
  hom := biprod.desc (biproduct.ι ![X, Y] 0 : X ⟶ _) (biproduct.ι ![X, Y] 1 : Y ⟶ _)
  inv := biproduct.desc fun i ↦ match i with | ⟨0, _⟩ => biprod.inl | ⟨1, _⟩ => biprod.inr
  hom_inv_id := by
    apply biprod.hom_ext' <;> [erw [biprod.inl_desc_assoc, biproduct.ι_desc];
      erw [biprod.inr_desc_assoc, biproduct.ι_desc]] <;> simp
  inv_hom_id := by
    apply biproduct.hom_ext'; intro i; fin_cases i
    · erw [biproduct.ι_desc_assoc, biprod.inl_desc]; exact (Category.comp_id _).symm
    · erw [biproduct.ι_desc_assoc, biprod.inr_desc]; exact (Category.comp_id _).symm

/-- `M = U ⊞ S₁` is a basic module. -/
theorem isBasicModule_triRealComplexModM :
    let : IsArtinian TriRealComplexᵐᵒᵖ triRealComplexModM := isArtinian_of_tower ℝ inferInstance
    IsBasic triRealComplexModM := by
  refine (isBasicModule_iff_exists_biproduct (k := ℝ) triRealComplexModM).mpr
    ⟨2, ![triRealComplexModU, triRealComplexSimpleOne], ?_, ?_, ⟨biprodIsoBiproduct2 _ _⟩⟩
  · intro i; fin_cases i
    · exact indecomposable_triRealComplexModU
    · exact (IsBrick.of_simple triRealComplexSimpleOne).indecomposable
  · intro i j hij ⟨e⟩; fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact triRealComplexModU_not_iso_simpleOne ⟨e⟩
    · exact triRealComplexModU_not_iso_simpleOne ⟨e.symm⟩
    · exact hij rfl

/-- `|M| = 2`. -/
theorem numIndecSummands_triRealComplexModM : numIndecSummands triRealComplexModM = 2 := by
  rw [show triRealComplexModM = (triRealComplexModU ⊞ triRealComplexSimpleOne) from rfl,
    numIndecSummands_of_iso (biprodIsoBiproduct2 triRealComplexModU triRealComplexSimpleOne)]
  refine numIndecSummands_biproduct_eq (k := ℝ) ![triRealComplexModU, triRealComplexSimpleOne]
    ?_ ?_ ?_
  · intro i; fin_cases i <;> [exact instFiniteDimensionalTriModU;
      exact instFiniteDimensionalTriSimpleOne]
  · intro i; fin_cases i <;> [exact indecomposable_triRealComplexModU;
      exact (IsBrick.of_simple triRealComplexSimpleOne).indecomposable]
  · intro i j hij ⟨e⟩; fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact triRealComplexModU_not_iso_simpleOne ⟨e⟩
    · exact triRealComplexModU_not_iso_simpleOne ⟨e.symm⟩
    · exact hij rfl

/-- `|TriRealComplexᵐᵒᵖ| = 2`. -/
theorem numIndecSummands_triRealComplexRegular :
    numIndecSummands (ModuleCat.of TriRealComplexᵐᵒᵖ TriRealComplexᵐᵒᵖ) = 2 :=
  numIndecSummands_regular_eq_card_simples (k := ℝ) triRealComplexSimpleFamily
    isSimpleModule_triRealComplexSimpleFamily triRealComplexSimple_not_iso
    triRealComplexSimpleFamily_exhaustive

private def pUMap : (triRealComplexSimpleTwo : Type) →ₗ[TriRealComplexᵐᵒᵖ]
    (Prod triRealComplexProjOne triRealComplexProjOne) :=
  { toFun := fun x ↦ (⟨0, x.val⟩, ⟨0, Complex.I * x.val⟩)
    map_add' := fun _ _ ↦ Prod.ext (p1_ext (add_zero 0).symm rfl)
      (p1_ext (add_zero 0).symm (mul_add _ _ _))
    map_smul' := fun r x ↦ by
      obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
      exact Prod.ext (p1_ext (by change 0 = (0 : ℝ) * a.r; simp)
          (by change x.val * a.z = (0 : ℂ) * a.w + x.val * a.z; simp))
        (p1_ext (by change 0 = (0 : ℝ) * a.r; simp)
          (by change Complex.I * (x.val * a.z) = (0 : ℂ) * a.w + (Complex.I * x.val) * a.z; ring)) }

private def piUMap : (Prod triRealComplexProjOne triRealComplexProjOne) →ₗ[TriRealComplexᵐᵒᵖ]
    (triRealComplexModU : Type) :=
  { toFun := fun p ↦ ⟨p.1.r, p.2.r, p.2.w - Complex.I * p.1.w⟩
    map_add' := fun p q ↦ modU_ext rfl rfl (by
      change (p.2.w + q.2.w) - Complex.I * (p.1.w + q.1.w) =
        (p.2.w - Complex.I * p.1.w) + (q.2.w - Complex.I * q.1.w); ring)
    map_smul' := fun r p ↦ by
      obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r; refine modU_ext rfl rfl ?_
      change ((p.2.r : ℂ) * a.w + p.2.w * a.z) - Complex.I * ((p.1.r : ℂ) * a.w + p.1.w * a.z) =
        ((p.2.r : ℂ) - Complex.I * (p.1.r : ℂ)) * a.w + (p.2.w - Complex.I * p.1.w) * a.z; ring }

private lemma isSuperfluous_prod_mod {A B : Type} [AddCommGroup A] [Module TriRealComplexᵐᵒᵖ A]
    [AddCommGroup B] [Module TriRealComplexᵐᵒᵖ B]
    {KA : Submodule TriRealComplexᵐᵒᵖ A} {KB : Submodule TriRealComplexᵐᵒᵖ B}
    (hA : TauCeti.IsSuperfluous KA) (hB : TauCeti.IsSuperfluous KB) :
    TauCeti.IsSuperfluous (KA.prod KB) := by
  rw [TauCeti.isSuperfluous_iff]; intro L hL
  have hprod : KA.prod KB = KA.map (LinearMap.inl _ A B) ⊔ KB.map (LinearMap.inr _ A B) := by
    ext ⟨a, b⟩; simp only [Submodule.mem_prod, Submodule.mem_sup, Submodule.mem_map,
      LinearMap.inl_apply, LinearMap.inr_apply]
    refine ⟨fun ⟨ha, hb⟩ ↦ ⟨(a, 0), ⟨a, ha, rfl⟩, (0, b), ⟨b, hb, rfl⟩, by ext <;> simp⟩,
      fun ⟨_, ⟨a', ha', rfl⟩, _, ⟨b', hb', rfl⟩, h⟩ ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ : a' = a ∧ b' = b := by simpa using Prod.ext_iff.mp h
    exact ⟨ha', hb'⟩
  rw [hprod, sup_assoc] at hL
  exact (hB.map (LinearMap.inr _ A B)).eq_top_of_sup_eq_top
    ((hA.map (LinearMap.inl _ A B)).eq_top_of_sup_eq_top hL)

private lemma isMinimal_U : TauCeti.IsMinimalProjectivePresentation pUMap piUMap := by
  have hsurj : Function.Surjective piUMap := fun y ↦ ⟨(⟨y.r₁, 0⟩, ⟨y.r₂, y.v⟩),
    modU_ext rfl rfl (by change y.v - Complex.I * 0 = y.v; simp)⟩
  have hrange : LinearMap.range pUMap = LinearMap.ker piUMap := by
    ext ⟨x₁, x₂⟩; constructor
    · rintro ⟨⟨z⟩, h⟩; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
      exact modU_ext rfl rfl (by change Complex.I * z - Complex.I * z = 0; ring)
    · intro hx; refine ⟨⟨x₁.w⟩, Prod.ext (p1_ext (congrArg TriModU.r₁ hx).symm rfl)
        (p1_ext (congrArg TriModU.r₂ hx).symm (sub_eq_zero.mp (congrArg TriModU.v hx)).symm)⟩
  have hsup0 : TauCeti.IsSuperfluous (LinearMap.ker piUMap) := by
    rw [TauCeti.isSuperfluous_iff]; intro K hK
    have hm : ∀ (a₁ a₂ : ℝ), ∃ p ∈ K, p.1.r = a₁ ∧ p.2.r = a₂ := fun a₁ a₂ ↦ by
      have hmem : ((⟨a₁, 0⟩, ⟨a₂, 0⟩) : Prod triRealComplexProjOne triRealComplexProjOne) ∈
          LinearMap.ker piUMap ⊔ K := hK ▸ Submodule.mem_top
      obtain ⟨k, hk, m, hmK, hkm⟩ := Submodule.mem_sup.mp hmem
      have hk1 : k.1.r = 0 := congrArg TriModU.r₁ hk; have hk2 : k.2.r = 0 := congrArg TriModU.r₂ hk
      exact ⟨m, hmK,
        (by have h := congrArg (fun q ↦ q.1.r) hkm; change k.1.r + m.1.r = a₁ at h; linarith),
        (by have h := congrArg (fun q ↦ q.2.r) hkm; change k.2.r + m.2.r = a₂ at h; linarith)⟩
    obtain ⟨m₁, hm₁, hm₁1, hm₁2⟩ := hm 1 0; obtain ⟨m₂, hm₂, hm₂1, hm₂2⟩ := hm 0 1
    have hg₁ : ((⟨1, 0⟩, ⟨0, 0⟩) : Prod triRealComplexProjOne triRealComplexProjOne) ∈ K := by
      have hs : op (⟨1, 0, 0⟩ : TriRealComplex) • m₁ = (⟨1, 0⟩, ⟨0, 0⟩) :=
        Prod.ext
          (p1_ext (by change m₁.1.r * 1 = 1; rw [hm₁1, mul_one])
            (by change (m₁.1.r : ℂ) * 0 + m₁.1.w * 0 = 0; simp))
          (p1_ext (by change m₁.2.r * 1 = 0; rw [hm₁2, mul_one])
            (by change (m₁.2.r : ℂ) * 0 + m₁.2.w * 0 = 0; simp))
      exact hs ▸ K.smul_mem _ hm₁
    have hg₂ : ((⟨0, 0⟩, ⟨1, 0⟩) : Prod triRealComplexProjOne triRealComplexProjOne) ∈ K := by
      have hs : op (⟨1, 0, 0⟩ : TriRealComplex) • m₂ = (⟨0, 0⟩, ⟨1, 0⟩) :=
        Prod.ext
          (p1_ext (by change m₂.1.r * 1 = 0; rw [hm₂1, mul_one])
            (by change (m₂.1.r : ℂ) * 0 + m₂.1.w * 0 = 0; simp))
          (p1_ext (by change m₂.2.r * 1 = 1; rw [hm₂2, mul_one])
            (by change (m₂.2.r : ℂ) * 0 + m₂.2.w * 0 = 0; simp))
      exact hs ▸ K.smul_mem _ hm₂
    refine eq_top_iff.mpr fun ⟨x₁, x₂⟩ _ ↦ ?_
    have hsum : op (⟨x₁.r, 0, x₁.w⟩ : TriRealComplex) • ((⟨1, 0⟩, ⟨0, 0⟩) :
        Prod triRealComplexProjOne triRealComplexProjOne) + op (⟨x₂.r, 0, x₂.w⟩ : TriRealComplex) •
        ((⟨0, 0⟩, ⟨1, 0⟩) : Prod triRealComplexProjOne triRealComplexProjOne) = (x₁, x₂) :=
      Prod.ext (p1_ext (by change 1 * x₁.r + 0 * x₂.r = x₁.r; ring)
          (by change ((1 : ℂ) * x₁.w + 0 * 0) + ((0 : ℂ) * x₂.w + 0 * 0) = x₁.w; simp))
        (p1_ext (by change 0 * x₁.r + 1 * x₂.r = x₂.r; ring)
          (by change ((0 : ℂ) * x₁.w + 0 * 0) + ((1 : ℂ) * x₂.w + 0 * 0) = x₂.w; simp))
    exact hsum ▸ K.add_mem (K.smul_mem _ hg₁) (K.smul_mem _ hg₂)
  have hsup1 : TauCeti.IsSuperfluous (LinearMap.ker pUMap) := by
    have hk : LinearMap.ker pUMap = ⊥ := by
      rw [eq_bot_iff]; rintro ⟨z⟩ hz; exact s2_ext (congrArg (fun q ↦ q.1.w) hz)
    rw [hk]; exact TauCeti.isSuperfluous_bot
  refine
    { isProjectiveCover :=
        { projective := inferInstance, surjective := hsurj, isSuperfluous_ker := hsup0 }
      projective := inferInstance, range_eq_ker := hrange, isSuperfluous_ker := hsup1 }

private lemma isMinimal_S1 :
    TauCeti.IsMinimalProjectivePresentation triRealComplexSimpleTwoIncl.hom
      triRealComplexProjOneCover.hom :=
  { isProjectiveCover := isProjectiveCover_triRealComplexProjCover 0, projective := inferInstance
    range_eq_ker := by
      simpa [eq_comm] using triRealComplexProjOne_shortExact.exact.moduleCat_range_eq_ker
    isSuperfluous_ker := by
      have hk : LinearMap.ker triRealComplexSimpleTwoIncl.hom = ⊥ := by
        rw [eq_bot_iff]; rintro ⟨z⟩ hz; exact s2_ext (congrArg TriProjOne.w hz)
      rw [hk]; exact TauCeti.isSuperfluous_bot }

private lemma mult_triProj_0 :
    TauCeti.indecomposableMultiplicity TriRealComplexᵐᵒᵖ triRealComplexProjOne
        triRealComplexProjOne = 1 ∧
      TauCeti.indecomposableMultiplicity TriRealComplexᵐᵒᵖ triRealComplexProjTwo
        triRealComplexProjOne = 0 :=
  have hP1 := (TauCeti.indecomposable_iff_isIndecomposableModule _).mp
    (indecomposable_triRealComplexProjFamily 0)
  have hP2 := (TauCeti.indecomposable_iff_isIndecomposableModule _).mp
    (indecomposable_triRealComplexProjFamily 1)
  ⟨TauCeti.indecomposableMultiplicity_self hP1 (LinearEquiv.refl _ _),
    TauCeti.indecomposableMultiplicity_eq_zero_of_isEmpty_linearEquiv hP2
      ⟨fun e ↦ triRealComplexProj_not_iso 0 1 (by decide) ⟨e.toModuleIso.symm⟩⟩⟩

private lemma mult_triProj_1 :
    TauCeti.indecomposableMultiplicity TriRealComplexᵐᵒᵖ triRealComplexProjOne
        triRealComplexProjTwo = 0 ∧
      TauCeti.indecomposableMultiplicity TriRealComplexᵐᵒᵖ triRealComplexProjTwo
        triRealComplexProjTwo = 1 :=
  have hP1 := (TauCeti.indecomposable_iff_isIndecomposableModule _).mp
    (indecomposable_triRealComplexProjFamily 0)
  have hP2 := (TauCeti.indecomposable_iff_isIndecomposableModule _).mp
    (indecomposable_triRealComplexProjFamily 1)
  ⟨TauCeti.indecomposableMultiplicity_eq_zero_of_isEmpty_linearEquiv hP1
      ⟨fun e ↦ triRealComplexProj_not_iso 0 1 (by decide) ⟨e.toModuleIso⟩⟩,
    TauCeti.indecomposableMultiplicity_self hP2 (LinearEquiv.refl _ _)⟩

/-- `deltaVector ![P₁, P₂] M = ![3, -2]`. -/
theorem deltaVector_triRealComplexModM :
    let : IsArtinianRing TriRealComplexᵐᵒᵖ := IsArtinianRing.of_finite ℝ _
    let : Module.Finite TriRealComplexᵐᵒᵖ triRealComplexModM :=
      Module.Finite.of_restrictScalars_finite ℝ TriRealComplexᵐᵒᵖ triRealComplexModM
    deltaVector triRealComplexProjFamily triRealComplexModM = ![3, -2] := by
  dsimp only
  have : IsArtinianRing TriRealComplexᵐᵒᵖ := IsArtinianRing.of_finite ℝ _
  have : IsArtinian TriRealComplexᵐᵒᵖ (ModuleCat.of TriRealComplexᵐᵒᵖ
      (Prod triRealComplexProjOne triRealComplexProjOne)) := inferInstance
  have hU : deltaVector triRealComplexProjFamily triRealComplexModU = ![2, -1] := by
    rw [deltaVector_eq_of_isMinimalProjectivePresentation (Q₀ := ModuleCat.of _
        (Prod triRealComplexProjOne triRealComplexProjOne))
        (Q₁ := triRealComplexProjTwo) triRealComplexProjFamily isMinimal_U]
    funext i; fin_cases i
    · change (TauCeti.indecomposableMultiplicity TriRealComplexᵐᵒᵖ (triRealComplexProjOne ×
        triRealComplexProjOne) triRealComplexProjOne : ℤ) - TauCeti.indecomposableMultiplicity
          TriRealComplexᵐᵒᵖ triRealComplexProjTwo triRealComplexProjOne = 2
      rw [TauCeti.indecomposableMultiplicity_prod, mult_triProj_0.1, mult_triProj_0.2]; norm_num
    · change (TauCeti.indecomposableMultiplicity TriRealComplexᵐᵒᵖ (triRealComplexProjOne ×
        triRealComplexProjOne) triRealComplexProjTwo : ℤ) - TauCeti.indecomposableMultiplicity
          TriRealComplexᵐᵒᵖ triRealComplexProjTwo triRealComplexProjTwo = -1
      rw [TauCeti.indecomposableMultiplicity_prod, mult_triProj_1.1, mult_triProj_1.2]; norm_num
  have hS1 : deltaVector triRealComplexProjFamily triRealComplexSimpleOne = ![1, -1] := by
    rw [deltaVector_eq_of_isMinimalProjectivePresentation (Q₀ := triRealComplexProjOne)
      (Q₁ := triRealComplexProjTwo) triRealComplexProjFamily isMinimal_S1]
    funext i; fin_cases i
    · change (TauCeti.indecomposableMultiplicity TriRealComplexᵐᵒᵖ triRealComplexProjOne
        triRealComplexProjOne : ℤ) - TauCeti.indecomposableMultiplicity TriRealComplexᵐᵒᵖ
          triRealComplexProjTwo triRealComplexProjOne = 1
      rw [mult_triProj_0.1, mult_triProj_0.2]; norm_num
    · change (TauCeti.indecomposableMultiplicity TriRealComplexᵐᵒᵖ triRealComplexProjOne
        triRealComplexProjTwo : ℤ) - TauCeti.indecomposableMultiplicity TriRealComplexᵐᵒᵖ
          triRealComplexProjTwo triRealComplexProjTwo = -1
      rw [mult_triProj_1.1, mult_triProj_1.2]; norm_num
  have : Module.Finite TriRealComplexᵐᵒᵖ ↑(triRealComplexModU ⊞ triRealComplexSimpleOne) :=
    instModuleFiniteTriModM
  change deltaVector triRealComplexProjFamily
    (triRealComplexModU ⊞ triRealComplexSimpleOne) = ![3, -2]
  rw [deltaVector_biprod, hU, hS1]; funext i; fin_cases i <;> rfl

/-- `M = U ⊞ S₁` is `τ`-rigid (`Hom(M, τ M) = 0`). -/
theorem isTauRigid_triRealComplexModM :
    let : Module.Finite TriRealComplexᵐᵒᵖ triRealComplexModM :=
      Module.Finite.of_restrictScalars_finite ℝ TriRealComplexᵐᵒᵖ triRealComplexModM
    IsTauRigid ℝ triRealComplexModM := by
  dsimp only
  let Mprod := ModuleCat.of TriRealComplexᵐᵒᵖ (Prod triRealComplexModU triRealComplexSimpleOne)
  let eM : triRealComplexModM ≅ Mprod :=
    ModuleCat.biprodIsoProd triRealComplexModU triRealComplexSimpleOne
  let pres : TauCeti.FiniteProjectivePresentation Mprod :=
    { P₀ := ModuleCat.of _
        (Prod (Prod triRealComplexProjOne triRealComplexProjOne) triRealComplexProjOne)
      P₁ := ModuleCat.of _ (Prod triRealComplexSimpleTwo triRealComplexSimpleTwo)
      p := pUMap.prodMap triRealComplexSimpleTwoIncl.hom
      π := piUMap.prodMap triRealComplexProjOneCover.hom
      exact := LinearMap.exact_iff.mpr <| Submodule.ext fun (p :
          Prod (Prod triRealComplexProjOne triRealComplexProjOne) triRealComplexProjOne) ↦ by
        constructor
        · intro h; change piUMap.prodMap triRealComplexProjOneCover.hom p = 0 at h
          obtain ⟨x, hx⟩ := (SetLike.ext_iff.mp isMinimal_U.range_eq_ker p.1).mpr
            (congrArg Prod.fst h)
          obtain ⟨y, hy⟩ := (SetLike.ext_iff.mp isMinimal_S1.range_eq_ker p.2).mpr
            (congrArg Prod.snd h)
          exact ⟨(x, y), Prod.ext hx hy⟩
        · rintro ⟨q, h⟩; exact Prod.ext
            ((SetLike.ext_iff.mp isMinimal_U.range_eq_ker p.1).mp ⟨q.1, congrArg Prod.fst h⟩)
            ((SetLike.ext_iff.mp isMinimal_S1.range_eq_ker p.2).mp ⟨q.2, congrArg Prod.snd h⟩)
      surjective := fun ⟨u, s⟩ ↦ let ⟨x, hx⟩ := isMinimal_U.surjective u
        let ⟨y, hy⟩ := isMinimal_S1.surjective s; ⟨(x, y), Prod.ext hx hy⟩ }
  have hmin : TauCeti.IsMinimalProjectivePresentation pres.p pres.π :=
    { isProjectiveCover :=
        { projective := inferInstance
          surjective := pres.surjective
          isSuperfluous_ker := by
            have hk : LinearMap.ker pres.π =
                (LinearMap.ker piUMap).prod (LinearMap.ker triRealComplexProjOneCover.hom) := by
              ext ⟨a, b⟩; exact Prod.ext_iff
            rw [hk]; exact isSuperfluous_prod_mod isMinimal_U.isProjectiveCover.isSuperfluous_ker
              isMinimal_S1.isProjectiveCover.isSuperfluous_ker }
      projective := inferInstance
      range_eq_ker := (LinearMap.exact_iff.mp pres.exact).symm
      isSuperfluous_ker := by
        have hk : LinearMap.ker pres.p =
            (LinearMap.ker pUMap).prod (LinearMap.ker triRealComplexSimpleTwoIncl.hom) := by
          ext ⟨a, b⟩; exact Prod.ext_iff
        rw [hk]; exact isSuperfluous_prod_mod
          isMinimal_U.isSuperfluous_ker isMinimal_S1.isSuperfluous_ker }
  have hsurj : Function.Surjective (pres.p.lcomp ℝ (Mprod : Type)) := fun g ↦ by
    have hS1_zero : ∀ (h : (triRealComplexSimpleTwo : Type) →ₗ[TriRealComplexᵐᵒᵖ]
        (triRealComplexSimpleOne : Type)) (x : triRealComplexSimpleTwo), h x = 0 := fun h x ↦
      ((congrArg h (s2_ext (mul_one _))).symm.trans (h.map_smul (op ⟨0, 1, 0⟩) x)).trans
        (s1_ext (mul_zero _))
    have hU_form : ∀ (h : (triRealComplexSimpleTwo : Type) →ₗ[TriRealComplexᵐᵒᵖ]
        (triRealComplexModU : Type)) (c : ℂ), (h ⟨1⟩).v = c → ∀ z : ℂ, h ⟨z⟩ = ⟨0, 0, c * z⟩ :=
      fun h c hc z ↦
        have h1 := (h.map_smul (op ⟨0, 1, 0⟩) ⟨1⟩).symm.trans (congrArg h (s2_ext (mul_one 1)))
        have hr1 : (h ⟨1⟩).r₁ = 0 :=
          (congrArg (fun u : triRealComplexModU ↦ u.r₁) h1).symm.trans (by simp)
        have hr2 : (h ⟨1⟩).r₂ = 0 :=
          (congrArg (fun u : triRealComplexModU ↦ u.r₂) h1).symm.trans (by simp)
        ((congrArg h (s2_ext (one_mul z))).symm.trans (h.map_smul (op ⟨0, z, 0⟩) ⟨1⟩)).trans
          (modU_ext (by change (h ⟨1⟩).r₁ * 0 = 0; simp [hr1])
            (by change (h ⟨1⟩).r₂ * 0 = 0; simp [hr2])
            (by change (((h ⟨1⟩).r₂ : ℂ) - Complex.I * ((h ⟨1⟩).r₁ : ℂ)) * 0 + (h ⟨1⟩).v * z = c * z
                simp [hc]))
    let g₁ := (LinearMap.fst _ (triRealComplexModU : Type) (triRealComplexSimpleOne : Type)).comp
      (g.comp (LinearMap.inl _ (triRealComplexSimpleTwo : Type) (triRealComplexSimpleTwo : Type)))
    let g₂ := (LinearMap.fst _ (triRealComplexModU : Type) (triRealComplexSimpleOne : Type)).comp
      (g.comp (LinearMap.inr _ (triRealComplexSimpleTwo : Type) (triRealComplexSimpleTwo : Type)))
    let c₁ := (g₁ ⟨1⟩).v; let c₂ := (g₂ ⟨1⟩).v
    let f₁ : (Prod triRealComplexProjOne triRealComplexProjOne) →ₗ[TriRealComplexᵐᵒᵖ]
        (triRealComplexModU : Type) :=
      { toFun := fun p ↦ ⟨0, c₁.re * p.1.r + c₁.im * p.2.r,
          (c₁.re : ℂ) * p.1.w + (c₁.im : ℂ) * p.2.w⟩
        map_add' := fun p q ↦ modU_ext (by change (0 : ℝ) = 0 + 0; ring)
          (by change c₁.re * (p.1.r + q.1.r) + c₁.im * (p.2.r + q.2.r) =
            (c₁.re * p.1.r + c₁.im * p.2.r) + (c₁.re * q.1.r + c₁.im * q.2.r); ring)
          (by change (c₁.re : ℂ) * (p.1.w + q.1.w) + (c₁.im : ℂ) * (p.2.w + q.2.w) =
            ((c₁.re : ℂ) * p.1.w + (c₁.im : ℂ) * p.2.w) +
              ((c₁.re : ℂ) * q.1.w + (c₁.im : ℂ) * q.2.w); ring)
        map_smul' := fun r p ↦ by
          obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
          refine modU_ext (by change 0 = 0 * a.r; simp)
            (by change c₁.re * (p.1.r * a.r) + c₁.im * (p.2.r * a.r) =
              (c₁.re * p.1.r + c₁.im * p.2.r) * a.r; ring)
            (by change (c₁.re : ℂ) * ((p.1.r : ℂ) * a.w + p.1.w * a.z) +
              (c₁.im : ℂ) * ((p.2.r : ℂ) * a.w + p.2.w * a.z) =
              (((c₁.re * p.1.r + c₁.im * p.2.r : ℝ) : ℂ) - Complex.I * 0) * a.w +
                ((c₁.re : ℂ) * p.1.w + (c₁.im : ℂ) * p.2.w) * a.z; push_cast; ring) }
    let f₂ : (triRealComplexProjOne : Type) →ₗ[TriRealComplexᵐᵒᵖ] (triRealComplexModU : Type) :=
      { toFun := fun p ↦ ⟨-c₂.im * p.r, c₂.re * p.r, c₂ * p.w⟩
        map_add' := fun p q ↦ modU_ext
          (by change -c₂.im * (p.r + q.r) = (-c₂.im * p.r) + (-c₂.im * q.r); ring)
          (by change c₂.re * (p.r + q.r) = (c₂.re * p.r) + (c₂.re * q.r); ring)
          (by change c₂ * (p.w + q.w) = c₂ * p.w + c₂ * q.w; ring)
        map_smul' := fun r p ↦ by
          obtain ⟨a, rfl⟩ := MulOpposite.op_surjective r
          refine modU_ext (by change -c₂.im * (p.r * a.r) = (-c₂.im * p.r) * a.r; ring)
            (by change c₂.re * (p.r * a.r) = (c₂.re * p.r) * a.r; ring) (by
            have hcc : ((c₂.re * p.r : ℝ) : ℂ) - Complex.I * ((-c₂.im * p.r : ℝ) : ℂ) =
                c₂ * (p.r : ℂ) := Complex.ext (by simp) (by simp)
            change c₂ * ((p.r : ℂ) * a.w + p.w * a.z) =
              (((c₂.re * p.r : ℝ) : ℂ) - Complex.I * ((-c₂.im * p.r : ℝ) : ℂ)) * a.w +
                (c₂ * p.w) * a.z
            rw [hcc]; ring) }
    refine ⟨(LinearMap.inl TriRealComplexᵐᵒᵖ (triRealComplexModU : Type)
        (triRealComplexSimpleOne : Type)).comp (f₁.coprod f₂), LinearMap.ext fun ⟨⟨z₁⟩, ⟨z₂⟩⟩ ↦ ?_⟩
    have hg12 : g (⟨z₁⟩, ⟨z₂⟩) = g (⟨z₁⟩, 0) + g (0, ⟨z₂⟩) := by
      rw [← map_add]; congr 1; exact Prod.ext (add_zero _).symm (zero_add _).symm
    have hS1_fst : (g (⟨z₁⟩, 0)).2 = 0 := hS1_zero
      ((LinearMap.snd _ (triRealComplexModU : Type) (triRealComplexSimpleOne : Type)).comp
        (g.comp (LinearMap.inl _ (triRealComplexSimpleTwo : Type) _))) ⟨z₁⟩
    have hS1_snd : (g (0, ⟨z₂⟩)).2 = 0 := hS1_zero
      ((LinearMap.snd _ (triRealComplexModU : Type) (triRealComplexSimpleOne : Type)).comp
        (g.comp (LinearMap.inr _ (triRealComplexSimpleTwo : Type) _))) ⟨z₂⟩
    have hc1z : f₁ (pUMap ⟨z₁⟩) = g₁ ⟨z₁⟩ := by
      rw [hU_form g₁ c₁ rfl z₁]
      refine modU_ext (by change 0 = 0; rfl) (by change c₁.re * 0 + c₁.im * 0 = 0; ring) ?_
      change (c₁.re : ℂ) * z₁ + (c₁.im : ℂ) * (Complex.I * z₁) = c₁ * z₁
      rw [← mul_assoc, ← add_mul, Complex.re_add_im]
    have hc2z : f₂ (triRealComplexSimpleTwoIncl.hom ⟨z₂⟩) = g₂ ⟨z₂⟩ := by
      rw [hU_form g₂ c₂ rfl z₂]
      exact modU_ext (by change -c₂.im * 0 = 0; ring) (by change c₂.re * 0 = 0; ring) rfl
    change (f₁ (pUMap ⟨z₁⟩) + f₂ (triRealComplexSimpleTwoIncl.hom ⟨z₂⟩),
      (0 : triRealComplexSimpleOne)) = g (⟨z₁⟩, ⟨z₂⟩)
    rw [hg12, hc1z, hc2z]; exact Prod.ext rfl (by
      change (0 : triRealComplexSimpleOne) = (g (⟨z₁⟩, 0)).2 + (g (0, ⟨z₂⟩)).2
      rw [hS1_fst, hS1_snd, add_zero])
  have : Subsingleton ((pres.P₁ →ₗ[TriRealComplexᵐᵒᵖ] (Mprod : Type)) ⧸
      LinearMap.range (pres.p.lcomp ℝ (Mprod : Type))) :=
    Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr hsurj)
  have : Subsingleton ((Mprod : Type) →ₗ[TriRealComplexᵐᵒᵖ] AuslanderReitenTranslate ℝ pres.p) :=
    (LinearMap.auslanderReitenHomCokernelDualEquiv (k := ℝ) (N := (Mprod : Type)) pres.p).toEquiv
      |>.subsingleton_congr.mp inferInstance
  have : Module.Finite TriRealComplexᵐᵒᵖ Mprod := Module.Finite.equiv eM.toLinearEquiv
  obtain ⟨eT1⟩ := nonempty_iso_arTranslate_of_iso ℝ eM
  obtain ⟨eT2⟩ := nonempty_iso_arTranslate ℝ Mprod pres hmin
  let eT := eT1 ≪≫ eT2
  rw [isTauRigid_iff]; refine ⟨fun f g ↦ ?_⟩
  have hfg : eM.inv ≫ f ≫ eT.hom = eM.inv ≫ g ≫ eT.hom := ModuleCat.hom_ext (Subsingleton.elim _ _)
  simpa [Category.assoc] using (cancel_epi eM.inv).mp ((cancel_mono eT.hom).mp hfg)

end BrickAndTauTiltingModule

/-! ### 4. Refutation of Unweighted $\mathrm{Fac}\, M = \overline{\mathcal{T}}_\delta$ -/

section Counterexample

/-- `P₁ ∉ Fac(M)` because `Hom(U, P₁) = 0`, `Hom(S₁, P₁) = 0`, and `P₁ ≠ 0`. -/
theorem not_facClass_triRealComplexProjOne :
    ¬ facClass ℝ triRealComplexModM triRealComplexProjOne := by
  have hU_P1 : Subsingleton (triRealComplexModU ⟶ triRealComplexProjOne) := ⟨fun f g ↦ by
    suffices hz : ∀ φ : triRealComplexModU ⟶ triRealComplexProjOne, φ = 0 by rw [hz f, hz g]
    intro φ
    have h1_w : (φ.hom ⟨1, 0, 0⟩).w = 0 := by
      have h := congrArg (fun z : triRealComplexProjOne ↦ z.w)
        ((φ.hom.map_smul (op (⟨1, 0, 0⟩ : TriRealComplex))
          (⟨1, 0, 0⟩ : triRealComplexModU)).symm.trans (congrArg φ.hom modU_e1_u1))
      change ((φ.hom ⟨1, 0, 0⟩).r : ℂ) * 0 + (φ.hom ⟨1, 0, 0⟩).w * 0 =
        (φ.hom ⟨1, 0, 0⟩).w at h
      rw [← h]; ring
    have h2_w : (φ.hom ⟨0, 1, 0⟩).w = 0 := by
      have h := congrArg (fun z : triRealComplexProjOne ↦ z.w)
        ((φ.hom.map_smul (op (⟨1, 0, 0⟩ : TriRealComplex))
          (⟨0, 1, 0⟩ : triRealComplexModU)).symm.trans (congrArg φ.hom modU_e1_u2))
      change ((φ.hom ⟨0, 1, 0⟩).r : ℂ) * 0 + (φ.hom ⟨0, 1, 0⟩).w * 0 =
        (φ.hom ⟨0, 1, 0⟩).w at h
      rw [← h]; ring
    have h3_r : (φ.hom ⟨0, 0, 1⟩).r = 0 := by
      have h := congrArg (fun z : triRealComplexProjOne ↦ z.r)
        ((φ.hom.map_smul (op (⟨0, 1, 0⟩ : TriRealComplex))
          (⟨0, 0, 1⟩ : triRealComplexModU)).symm.trans (congrArg φ.hom modU_e2_u3))
      change (φ.hom ⟨0, 0, 1⟩).r * 0 = (φ.hom ⟨0, 0, 1⟩).r at h
      rw [← h]; ring
    have hc : (φ.hom ⟨0, 0, 1⟩).w = ((φ.hom ⟨0, 1, 0⟩).r : ℂ) := by
      have h23 := (φ.hom.map_smul (op (⟨0, 0, 1⟩ : TriRealComplex))
        (⟨0, 1, 0⟩ : triRealComplexModU)).symm.trans (congrArg φ.hom modU_w_u2)
      have h23' := congrArg (fun z : triRealComplexProjOne ↦ z.w) h23
      change ((φ.hom ⟨0, 1, 0⟩).r : ℂ) * 1 + (φ.hom ⟨0, 1, 0⟩).w * 0 =
        (φ.hom ⟨0, 0, 1⟩).w at h23'
      simpa [h2_w] using h23'.symm
    have hre_im : ((φ.hom ⟨0, 1, 0⟩).r : ℂ) * (-Complex.I) = ((φ.hom ⟨1, 0, 0⟩).r : ℂ) := by
      have h13 := ((φ.hom.map_smul (op (⟨0, 0, 1⟩ : TriRealComplex))
        (⟨1, 0, 0⟩ : triRealComplexModU)).symm.trans (congrArg φ.hom modU_w_u1)).trans
        (φ.hom.map_smul _ _)
      have h13' := congrArg (fun z : triRealComplexProjOne ↦ z.w) h13
      change ((φ.hom ⟨1, 0, 0⟩).r : ℂ) * 1 + (φ.hom ⟨1, 0, 0⟩).w * 0 =
        ((φ.hom ⟨0, 0, 1⟩).r : ℂ) * 0 + (φ.hom ⟨0, 0, 1⟩).w * (-Complex.I) at h13'
      simpa [h1_w, hc] using h13'.symm
    have ha1 : (φ.hom ⟨1, 0, 0⟩).r = 0 := by simpa using (Complex.ext_iff.mp hre_im).1.symm
    have ha2 : (φ.hom ⟨0, 1, 0⟩).r = 0 := by simpa using (Complex.ext_iff.mp hre_im).2
    have hc0 : (φ.hom ⟨0, 0, 1⟩).w = 0 := by rw [hc, ha2, Complex.ofReal_zero]
    apply ModuleCat.hom_ext; refine LinearMap.ext fun (x : triRealComplexModU) ↦ ?_
    erw [triModU_decomp x, map_add, map_add, φ.hom.map_smul, φ.hom.map_smul, φ.hom.map_smul]
    refine p1_ext ?_ ?_
    · change (φ.hom ⟨1, 0, 0⟩).r * x.r₁ + (φ.hom ⟨0, 1, 0⟩).r * x.r₂ + (φ.hom ⟨0, 0, 1⟩).r * 0 = 0
      rw [ha1, ha2]; simp
    · change ((φ.hom ⟨1, 0, 0⟩).r : ℂ) * 0 + (φ.hom ⟨1, 0, 0⟩).w * (x.r₁ : ℂ) +
        (((φ.hom ⟨0, 1, 0⟩).r : ℂ) * 0 + (φ.hom ⟨0, 1, 0⟩).w * (x.r₂ : ℂ)) +
        (((φ.hom ⟨0, 0, 1⟩).r : ℂ) * 0 + (φ.hom ⟨0, 0, 1⟩).w * x.v) = 0
      rw [h1_w, h2_w, hc0]; simp⟩
  have hS1_P1 : Subsingleton (triRealComplexSimpleOne ⟶ triRealComplexProjOne) := ⟨fun f g ↦ by
    suffices hz : ∀ φ : triRealComplexSimpleOne ⟶ triRealComplexProjOne, φ = 0 by rw [hz f, hz g]
    intro φ
    have hw : (φ.hom ⟨1⟩).w = 0 := by
      have h : op (⟨1, 0, 0⟩ : TriRealComplex) • (⟨1⟩ : triRealComplexSimpleOne) = ⟨1⟩ :=
        s1_ext (mul_one 1)
      have h' := congrArg (fun z : triRealComplexProjOne ↦ z.w)
        ((φ.hom.map_smul (op (⟨1, 0, 0⟩ : TriRealComplex))
          (⟨1⟩ : triRealComplexSimpleOne)).symm.trans (congrArg φ.hom h))
      change ((φ.hom ⟨1⟩).r : ℂ) * 0 + (φ.hom ⟨1⟩).w * 0 = (φ.hom ⟨1⟩).w at h'
      rw [← h']; ring
    have hr : (φ.hom ⟨1⟩).r = 0 := by
      have h0 : op (⟨0, 0, 1⟩ : TriRealComplex) • (⟨1⟩ : triRealComplexSimpleOne) = 0 :=
        s1_ext (mul_zero 1)
      have h' := ((φ.hom.map_smul (op (⟨0, 0, 1⟩ : TriRealComplex))
        (⟨1⟩ : triRealComplexSimpleOne)).symm.trans (congrArg φ.hom h0)).trans (map_zero φ.hom)
      have h'' := congrArg (fun z : triRealComplexProjOne ↦ z.w) h'
      change ((φ.hom ⟨1⟩).r : ℂ) * 1 + (φ.hom ⟨1⟩).w * 0 = 0 at h''
      simpa [Complex.ofReal_eq_zero] using h''
    apply ModuleCat.hom_ext; refine LinearMap.ext fun (x : triRealComplexSimpleOne) ↦ ?_
    have hx : x = op (⟨x.val, 0, 0⟩ : TriRealComplex) • (⟨1⟩ : triRealComplexSimpleOne) :=
      s1_ext (one_mul _).symm
    erw [hx, φ.hom.map_smul]
    exact p1_ext (by change (φ.hom ⟨1⟩).r * x.val = 0; simp [hr])
      (by change ((φ.hom ⟨1⟩).r : ℂ) * 0 + (φ.hom ⟨1⟩).w * 0 = 0; simp)⟩
  rintro ⟨⟨m, π, _⟩, _⟩
  have hM_P1 : Subsingleton (triRealComplexModM ⟶ triRealComplexProjOne) := ⟨fun f g ↦
    biprod.hom_ext' f g (hU_P1.elim _ _) (hS1_P1.elim _ _)⟩
  have hsum_P1 : Subsingleton ((⨁ fun _ : Fin m ↦ triRealComplexModM) ⟶ triRealComplexProjOne) :=
    ⟨fun f g ↦ biproduct.hom_ext' f g fun _ ↦ hM_P1.elim _ _⟩
  have hπ0 : π = 0 := hsum_P1.elim π 0
  have hz : IsZero triRealComplexProjOne := by
    rw [IsZero.iff_id_eq_zero]; exact (cancel_epi π).mp (by rw [hπ0, zero_comp, comp_zero])
  let _ := ModuleCat.isZero_iff_subsingleton.mp hz
  exact one_ne_zero (congrArg TriProjOne.r (@Subsingleton.elim ↑triRealComplexProjOne _ ⟨1, 0⟩ 0))

/-- Every quotient `X` of `P₁` satisfies unweighted `0 ≤ δ(X)` for `δ = ![3, -2]`. -/
theorem forall_quotient_deltaPairing_nonneg_triRealComplexProjOne :
    ∀ (X : ModuleCat.{0} TriRealComplexᵐᵒᵖ) (p : triRealComplexProjOne ⟶ X) [Epi p]
      [IsNoetherian TriRealComplexᵐᵒᵖ X] [IsArtinian TriRealComplexᵐᵒᵖ X],
      0 ≤ deltaPairing ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![3, -2])
        triRealComplexSimpleFamily X := by
  intro X p _ _ _; have hsurj := (ModuleCat.epi_iff_surjective p).mp inferInstance
  let N : Submodule TriRealComplexᵐᵒᵖ triRealComplexProjOne := LinearMap.ker p.hom
  have heX : X ≅ ModuleCat.of TriRealComplexᵐᵒᵖ (triRealComplexProjOne ⧸ N) :=
    (LinearMap.quotKerEquivOfSurjective p.hom hsurj).toModuleIso.symm
  have : Module.Finite TriRealComplexᵐᵒᵖ triRealComplexProjOne :=
    Module.Finite.of_restrictScalars_finite ℝ TriRealComplexᵐᵒᵖ triRealComplexProjOne
  have : IsNoetherian TriRealComplexᵐᵒᵖ (triRealComplexProjOne ⧸ N) := inferInstance
  have : IsArtinian TriRealComplexᵐᵒᵖ (triRealComplexProjOne ⧸ N) := inferInstance
  rw [deltaPairing_eq_sum]; rcases triRealComplexProjOne_submodule_cases N with hbot | hrange | htop
  · have eP1 : X ≅ triRealComplexProjOne := heX ≪≫ (Submodule.quotEquivOfEqBot N hbot).toModuleIso
    simp_rw [dimVector_of_iso triRealComplexSimpleFamily eP1, dimVector_triRealComplexProjOne]
    norm_num [Fin.sum_univ_two]
  · have hker : N = LinearMap.ker triRealComplexProjOneCover.hom :=
      hrange.trans triRealComplexProjOne_shortExact.exact.moduleCat_range_eq_ker
    have eS1 : X ≅ triRealComplexSimpleOne := heX ≪≫ ((Submodule.quotEquivOfEq N _ hker).trans
      (triRealComplexProjOneCover.hom.quotKerEquivOfSurjective
        ((ModuleCat.epi_iff_surjective _).mp triRealComplexProjOne_shortExact.epi_g))).toModuleIso
    have : FiniteDimensional ℝ (triRealComplexSimpleFamily 0) :=
      finiteDimensional_triRealComplexSimpleFamily 0
    have : IsNoetherian TriRealComplexᵐᵒᵖ (triRealComplexSimpleFamily 0) :=
      isNoetherian_of_tower ℝ inferInstance
    have : IsArtinian TriRealComplexᵐᵒᵖ (triRealComplexSimpleFamily 0) :=
      isArtinian_of_tower ℝ (inferInstance : IsArtinian ℝ (triRealComplexSimpleFamily 0))
    simp_rw [dimVector_of_iso triRealComplexSimpleFamily eS1]
    change 0 ≤ ∑ i : Fin 2, _ *
      (dimVector triRealComplexSimpleFamily (triRealComplexSimpleFamily 0) i : ℝ)
    rw [dimVector_simple_eq 0]
    norm_num [Fin.sum_univ_two]
  · have hsub : Subsingleton (ModuleCat.of TriRealComplexᵐᵒᵖ (triRealComplexProjOne ⧸ N)) :=
      Submodule.Quotient.subsingleton_iff.mpr htop
    have hz : IsZero X := (ModuleCat.isZero_iff_subsingleton.mpr hsub).of_iso heX
    have hsub0 : Subsingleton (0 : ModuleCat.{0} TriRealComplexᵐᵒᵖ) :=
      ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
    have : IsNoetherian TriRealComplexᵐᵒᵖ (0 : ModuleCat.{0} TriRealComplexᵐᵒᵖ) :=
      ⟨fun s ↦ ⟨∅, by ext x; simp [hsub0.elim x 0]⟩⟩
    have : IsArtinian TriRealComplexᵐᵒᵖ (0 : ModuleCat.{0} TriRealComplexᵐᵒᵖ) :=
      ⟨fun s ↦ Acc.intro s fun y h ↦ absurd (by ext x; simp [hsub0.elim x 0]) (ne_of_lt h)⟩
    simp_rw [dimVector_of_iso triRealComplexSimpleFamily (hz.iso (isZero_zero _)), dimVector_zero]
    norm_num [Fin.sum_univ_two]

/-- **Erratum counterexample over non-splitting fields**: there exist a field `K` (`ℝ`), a
finite-dimensional basic `K`-algebra `A` (`TriRealComplex`), paired exhaustive indecomposable
projectives `P` and simples `S` with projective covers, and a basic $\tau$-tilting pair `(M, 0)`
with $\delta$-vector `δ = deltaVector P M` (`![3, -2]`) such that `P 0 ∉ facClass K M`, whereas
every quotient `X` of `P 0` satisfies the unweighted inequality `0 ≤ deltaPairing δ S X`. -/
theorem not_facClass_eq_unweighted_semistable_of_nonSplit :
    ∃ (K : Type) (_ : Field K) (A : Type) (_ : Ring A) (_ : Algebra K A)
      (_ : FiniteDimensional K A) (_ : TauCeti.IsBasic A) (_ : TauCeti.IsBasic Aᵐᵒᵖ)
      (P S : Fin 2 → ModuleCat.{0} Aᵐᵒᵖ)
      (π : ∀ i, (P i : Type) →ₗ[Aᵐᵒᵖ] (S i : Type))
      (_ : ∀ i, FiniteDimensional K (P i)) (_ : ∀ i, Projective (P i))
      (_ : ∀ i, Indecomposable (P i)) (_ : ∀ i j, i ≠ j → ¬ Nonempty (P i ≅ P j))
      (_ : ∀ Q : ModuleCat.{0} Aᵐᵒᵖ, FiniteDimensional K Q → Projective Q → Indecomposable Q →
        ∃ i, Nonempty (Q ≅ P i))
      (_ : ∀ i, FiniteDimensional K (S i)) (_ : ∀ i, IsSimpleModule Aᵐᵒᵖ (S i))
      (_ : ∀ i j, i ≠ j → ¬ Nonempty (S i ≅ S j))
      (_ : ∀ T : ModuleCat.{0} Aᵐᵒᵖ, IsSimpleModule Aᵐᵒᵖ T → ∃ i, Nonempty (T ≅ S i))
      (_ : ∀ i, TauCeti.IsProjectiveCover (π i))
      (M : ModuleCat.{0} Aᵐᵒᵖ) (_ : FiniteDimensional K M)
      (_ : let : Module.Finite Aᵐᵒᵖ M := Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ M
        IsTauRigid K M)
      (_ : let : IsArtinian Aᵐᵒᵖ M := isArtinian_of_tower K inferInstance
        IsBasic M)
      (_ : numIndecSummands M = numIndecSummands (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ)),
      let : IsArtinianRing Aᵐᵒᵖ := IsArtinianRing.of_finite K Aᵐᵒᵖ
      let : Module.Finite Aᵐᵒᵖ M := Module.Finite.of_restrictScalars_finite K Aᵐᵒᵖ M
      ¬ facClass K M (P 0) ∧
        (∀ (X : ModuleCat.{0} Aᵐᵒᵖ) (p : P 0 ⟶ X) [Epi p]
          [IsNoetherian Aᵐᵒᵖ X] [IsArtinian Aᵐᵒᵖ X],
          0 ≤ deltaPairing ((EuclideanSpace.equiv (Fin 2) ℝ).symm
            (fun i ↦ (deltaVector P M i : ℝ))) S X) := by
  have : IsArtinianRing TriRealComplexᵐᵒᵖ := IsArtinianRing.of_finite ℝ _
  have : Module.Finite TriRealComplexᵐᵒᵖ triRealComplexModM :=
    Module.Finite.of_restrictScalars_finite ℝ TriRealComplexᵐᵒᵖ triRealComplexModM
  refine ⟨ℝ, inferInstance, TriRealComplex, inferInstance, inferInstance, inferInstance,
    isBasic_triRealComplex, isBasic_op_triRealComplex, triRealComplexProjFamily,
    triRealComplexSimpleFamily, triRealComplexProjCover, finiteDimensional_triRealComplexProjFamily,
    projective_triRealComplexProjFamily, indecomposable_triRealComplexProjFamily,
    triRealComplexProj_not_iso, triRealComplexProjFamily_exhaustive,
    finiteDimensional_triRealComplexSimpleFamily, isSimpleModule_triRealComplexSimpleFamily,
    triRealComplexSimple_not_iso, triRealComplexSimpleFamily_exhaustive,
    isProjectiveCover_triRealComplexProjCover, triRealComplexModM, inferInstance,
    isTauRigid_triRealComplexModM, isBasicModule_triRealComplexModM,
    numIndecSummands_triRealComplexModM.trans numIndecSummands_triRealComplexRegular.symm,
    not_facClass_triRealComplexProjOne, fun X p _ _ _ ↦ ?_⟩
  have hδ : (fun i ↦ (deltaVector triRealComplexProjFamily triRealComplexModM i : ℝ)) =
      ![3, -2] := by
    funext i; rw [deltaVector_triRealComplexModM]; fin_cases i <;> norm_num
  rw [hδ]; exact @forall_quotient_deltaPairing_nonneg_triRealComplexProjOne X p ‹_› _ _

end Counterexample

end Papers.arxiv_2501_07310
