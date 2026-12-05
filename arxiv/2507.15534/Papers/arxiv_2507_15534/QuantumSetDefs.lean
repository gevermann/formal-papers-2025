module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Kiefer, Björn Schäfer, "Complete
   Classification of Directed Quantum Graphs on M2", arXiv:2507.15534 (v2),
   https://arxiv.org/abs/2507.15534v2, DOI: https://doi.org/10.1007/s11005-026-02052-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Quantum Sets, GNS Comultiplication, and Matrix Density Functionals

Foundational theory of finite-dimensional complex quantum sets $(B, \psi)$, GNS inner products and
comultiplication maps $m^\ast$, $\delta$-forms, quantum set isomorphisms and automorphism groups,
and matrix density functionals $\psi = \mathrm{Tr}(\rho \,\cdot)$ on $M_n(\mathbb{C})$ under
standard Lean axioms (`arXiv:2507.15534v2`, Section 2.2).

## Main declarations
* `Papers.arxiv_2507_15534.mulLinearMap`, `Papers.arxiv_2507_15534.unitLinearMap`,
  `Papers.arxiv_2507_15534.IsFaithfulPosFunctional`, `Papers.arxiv_2507_15534.gnsInner`,
  `Papers.arxiv_2507_15534.gnsInnerTensor`, `Papers.arxiv_2507_15534.comul`: GNS inner product
  and comultiplication $m^\ast$.
* `Papers.arxiv_2507_15534.IsQuantumSet`, `Papers.arxiv_2507_15534.IsDeltaForm`,
  `Papers.arxiv_2507_15534.IsTracialFunctional`, `Papers.arxiv_2507_15534.IsQuantumSetIso`,
  `Papers.arxiv_2507_15534.QuantumSetAut`: quantum sets, $\delta$-forms, isomorphisms, and
  automorphism subgroups.
* `Papers.arxiv_2507_15534.traceFunctional`, `Papers.arxiv_2507_15534.densityMatrix`,
  `Papers.arxiv_2507_15534.comul_single_mul_inv`,
  `Papers.arxiv_2507_15534.mul_comp_comul_smul_traceFunctional`,
  `Papers.arxiv_2507_15534.isDeltaForm_iff_isQuantumSet_smul`: matrix density functionals and
  $\delta$-forms.

## Source correspondence
* `\label{sec::pre:quantum_sets}` (`Chapter/2_preliminaries.tex`):
  `mulLinearMap`, `unitLinearMap`, `IsFaithfulPosFunctional`, `gnsInner`, `gnsInnerTensor`,
  `comul`, `IsQuantumSet`, `IsTracialFunctional`, `IsDeltaForm`, `QuantumSetAut`.
* `\label{pre::prop:delta_form_versus_mm*=Id}`: `comul_single_mul_inv`,
  `mul_comp_comul_smul_traceFunctional`, `isDeltaForm_iff_isQuantumSet_smul`.
* `\label{pre::def:isomorphism_of_qgraphs}` (part 1): `IsQuantumSetIso`.

## Formalization Notes
* In `\label{pre::prop:delta_form_versus_mm*=Id}` (`arXiv:2507.15534v2`,
  `Chapter/2_preliminaries.tex`, lines 31–34), the equivalence between $\psi$ being a
  $\delta$-form and $\delta^2 \psi$ satisfying $m m^\ast = \mathrm{Id}_n$ omits the state
  normalization $\psi(1) = 1$ (and $\delta \ge 0$) required by the definition of a $\delta$-form
  on line 19; `isDeltaForm_iff_isQuantumSet_smul` includes $\psi(1) = 1 \land 0 \le \delta$, and
  `M2QuantumSets.lean` provides the concrete counterexample $(\psi, \delta) = (\tau, 1)$ on $M_2$.
-/

public section

open Matrix Complex
open scoped TensorProduct InnerProductSpace ComplexOrder

namespace Papers.arxiv_2507_15534

/-! ### General finite-dimensional $\mathbb{C}$-$\ast$-algebra quantum sets -/

section AlgebraMaps
/-- Multiplication map $m : B \otimes_{\mathbb{C}} B \to B$, $x \otimes y \mapsto x y$. -/
def mulLinearMap (B : Type*) [Ring B] [Algebra ℂ B] : B ⊗[ℂ] B →ₗ[ℂ] B := LinearMap.mul' ℂ B
theorem mulLinearMap_def (B : Type*) [Ring B] [Algebra ℂ B] :
    mulLinearMap B = LinearMap.mul' ℂ B := by rfl
@[simp, grind =] theorem mulLinearMap_tmul {B : Type*} [Ring B] [Algebra ℂ B] (x y : B) :
    mulLinearMap B (x ⊗ₜ[ℂ] y) = x * y := by rfl

/-- Unit map $\varepsilon : \mathbb{C} \to B$, $\lambda \mapsto \lambda 1_B$. -/
def unitLinearMap (B : Type*) [Ring B] [Algebra ℂ B] : ℂ →ₗ[ℂ] B := Algebra.linearMap ℂ B
theorem unitLinearMap_def (B : Type*) [Ring B] [Algebra ℂ B] :
    unitLinearMap B = Algebra.linearMap ℂ B := by rfl
@[simp, grind =] theorem unitLinearMap_apply {B : Type*} [Ring B] [Algebra ℂ B] (c : ℂ) :
    unitLinearMap B c = c • (1 : B) := Algebra.algebraMap_eq_smul_one c
end AlgebraMaps

section FaithfulPosFunctional
variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]

/-- A $\mathbb{C}$-linear functional $\psi : B \to \mathbb{C}$ is a **faithful positive
functional** if $\psi(x^\ast x)$ is a nonnegative real number for all $x \in B$ and
$\psi(x^\ast x) = 0 \implies x = 0$. -/
def IsFaithfulPosFunctional (ψ : B →ₗ[ℂ] ℂ) : Prop :=
  (∀ x : B, 0 ≤ (ψ (star x * x)).re ∧ (ψ (star x * x)).im = 0) ∧
    (∀ x : B, ψ (star x * x) = 0 → x = 0)
theorem isFaithfulPosFunctional_def (ψ : B →ₗ[ℂ] ℂ) :
    IsFaithfulPosFunctional ψ =
      ((∀ x : B, 0 ≤ (ψ (star x * x)).re ∧ (ψ (star x * x)).im = 0) ∧
        (∀ x : B, ψ (star x * x) = 0 → x = 0)) := by rfl
theorem IsFaithfulPosFunctional.re_star_mul_self_nonneg {ψ : B →ₗ[ℂ] ℂ}
    (hψ : IsFaithfulPosFunctional ψ) (x : B) : 0 ≤ (ψ (star x * x)).re := (hψ.1 x).1
theorem IsFaithfulPosFunctional.im_star_mul_self_eq_zero {ψ : B →ₗ[ℂ] ℂ}
    (hψ : IsFaithfulPosFunctional ψ) (x : B) : (ψ (star x * x)).im = 0 := (hψ.1 x).2
theorem IsFaithfulPosFunctional.apply_star_mul_self_eq_zero_iff {ψ : B →ₗ[ℂ] ℂ}
    (hψ : IsFaithfulPosFunctional ψ) {x : B} : ψ (star x * x) = 0 ↔ x = 0 :=
  ⟨hψ.2 x, fun hx ↦ by simp [hx]⟩
theorem IsFaithfulPosFunctional.re_star_mul_self_pos {ψ : B →ₗ[ℂ] ℂ}
    (hψ : IsFaithfulPosFunctional ψ) {x : B} (hx : x ≠ 0) : 0 < (ψ (star x * x)).re :=
  lt_of_le_of_ne (hψ.re_star_mul_self_nonneg x) fun hre ↦
    hx (hψ.2 x (Complex.ext hre.symm (hψ.im_star_mul_self_eq_zero x)))
theorem IsFaithfulPosFunctional.smul {ψ : B →ₗ[ℂ] ℂ} (hψ : IsFaithfulPosFunctional ψ)
    {c : ℝ} (hc : 0 < c) : IsFaithfulPosFunctional ((c : ℂ) • ψ) := by
  refine ⟨fun x ↦ ?_, fun x hx ↦ hψ.2 x (by simpa [hc.ne'] using hx)⟩
  simp only [LinearMap.smul_apply, smul_eq_mul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    mul_im, add_zero, hψ.im_star_mul_self_eq_zero x, mul_zero, and_true]
  exact mul_nonneg hc.le (hψ.re_star_mul_self_nonneg x)
theorem IsFaithfulPosFunctional.star_apply_star_mul [StarModule ℂ B] {ψ : B →ₗ[ℂ] ℂ}
    (hψ : IsFaithfulPosFunctional ψ) (x y : B) : star (ψ (star x * y)) = ψ (star y * x) := by
  have him : ∀ z : B, (ψ (star z * z)).im = 0 := hψ.im_star_mul_self_eq_zero
  have h1 := him (x + y); have h2 := him (x + Complex.I • y)
  simp only [star_add, star_smul, Complex.star_def, conj_I, add_mul, mul_add, neg_smul, neg_mul,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_add, map_neg, map_smul, smul_eq_mul, add_im,
    neg_im, mul_im, mul_re, I_re, I_im, zero_mul, one_mul, zero_add, zero_sub, neg_re, him,
    neg_zero] at h1 h2
  apply Complex.ext <;> simp only [Complex.star_def, conj_re, conj_im] <;> linarith
theorem IsFaithfulPosFunctional.map_star [StarModule ℂ B] {ψ : B →ₗ[ℂ] ℂ}
    (hψ : IsFaithfulPosFunctional ψ) (x : B) : ψ (star x) = star (ψ x) := by
  simpa using (hψ.star_apply_star_mul 1 x).symm

/-- GNS sesquilinear inner product $\langle x, y \rangle_{\mathrm{GNS}} = \psi(x^\ast y)$. -/
def gnsInner (ψ : B →ₗ[ℂ] ℂ) (x y : B) : ℂ := ψ (star x * y)
theorem gnsInner_def (ψ : B →ₗ[ℂ] ℂ) (x y : B) : gnsInner ψ x y = ψ (star x * y) := by rfl
@[simp, grind =] theorem gnsInner_zero_left (ψ : B →ₗ[ℂ] ℂ) (y : B) :
    gnsInner ψ 0 y = 0 := by simp [gnsInner]
@[simp, grind =] theorem gnsInner_zero_right (ψ : B →ₗ[ℂ] ℂ) (x : B) :
    gnsInner ψ x 0 = 0 := by simp [gnsInner]
@[simp, grind =] theorem gnsInner_add_left (ψ : B →ₗ[ℂ] ℂ) (x₁ x₂ y : B) :
    gnsInner ψ (x₁ + x₂) y = gnsInner ψ x₁ y + gnsInner ψ x₂ y := by simp [gnsInner, add_mul]
@[simp, grind =] theorem gnsInner_add_right (ψ : B →ₗ[ℂ] ℂ) (x y₁ y₂ : B) :
    gnsInner ψ x (y₁ + y₂) = gnsInner ψ x y₁ + gnsInner ψ x y₂ := by simp [gnsInner, mul_add]
@[simp, grind =] theorem gnsInner_sub_left (ψ : B →ₗ[ℂ] ℂ) (x₁ x₂ y : B) :
    gnsInner ψ (x₁ - x₂) y = gnsInner ψ x₁ y - gnsInner ψ x₂ y := by simp [gnsInner, sub_mul]
@[simp, grind =] theorem gnsInner_sub_right (ψ : B →ₗ[ℂ] ℂ) (x y₁ y₂ : B) :
    gnsInner ψ x (y₁ - y₂) = gnsInner ψ x y₁ - gnsInner ψ x y₂ := by simp [gnsInner, mul_sub]
@[simp, grind =] theorem gnsInner_smul_left [StarModule ℂ B] (ψ : B →ₗ[ℂ] ℂ) (c : ℂ) (x y : B) :
    gnsInner ψ (c • x) y = star c * gnsInner ψ x y := by simp [gnsInner]
@[simp, grind =] theorem gnsInner_smul_right (ψ : B →ₗ[ℂ] ℂ) (c : ℂ) (x y : B) :
    gnsInner ψ x (c • y) = c * gnsInner ψ x y := by simp [gnsInner, Algebra.mul_smul_comm]
theorem gnsInner_conj_symm [StarModule ℂ B] {ψ : B →ₗ[ℂ] ℂ}
    (hψ : IsFaithfulPosFunctional ψ) (x y : B) : star (gnsInner ψ x y) = gnsInner ψ y x :=
  hψ.star_apply_star_mul x y
theorem gnsInner_self_re_nonneg {ψ : B →ₗ[ℂ] ℂ} (hψ : IsFaithfulPosFunctional ψ) (x : B) :
    0 ≤ (gnsInner ψ x x).re := hψ.re_star_mul_self_nonneg x
theorem gnsInner_self_im_eq_zero {ψ : B →ₗ[ℂ] ℂ} (hψ : IsFaithfulPosFunctional ψ) (x : B) :
    (gnsInner ψ x x).im = 0 := hψ.im_star_mul_self_eq_zero x
theorem gnsInner_self_eq_zero_iff {ψ : B →ₗ[ℂ] ℂ} (hψ : IsFaithfulPosFunctional ψ) {x : B} :
    gnsInner ψ x x = 0 ↔ x = 0 := hψ.apply_star_mul_self_eq_zero_iff

end FaithfulPosFunctional

section TensorAndComul

private noncomputable def tensorFunctional {B : Type*} [Ring B] [Algebra ℂ B]
    (ψ : B →ₗ[ℂ] ℂ) : B ⊗[ℂ] B →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap.comp (TensorProduct.map ψ ψ)
@[simp] private theorem tensorFunctional_tmul {B : Type*} [Ring B] [Algebra ℂ B]
    (ψ : B →ₗ[ℂ] ℂ) (a b : B) : tensorFunctional ψ (a ⊗ₜ[ℂ] b) = ψ a * ψ b := by rfl
private theorem exists_fin_sum_tmul {B : Type*} [Ring B] [Algebra ℂ B] (u : B ⊗[ℂ] B) :
    ∃ (m : ℕ) (x y : Fin m → B), u = ∑ i : Fin m, x i ⊗ₜ[ℂ] y i := by
  refine u.inductionOn (fun a b ↦ ⟨1, fun _ ↦ a, fun _ ↦ b, by simp⟩) ?_
  rintro u₁ u₂ ⟨m₁, x₁, y₁, rfl⟩ ⟨m₂, x₂, y₂, rfl⟩
  exact ⟨m₁ + m₂, Fin.addCases x₁ x₂, Fin.addCases y₁ y₂, by simp [Fin.sum_univ_add]⟩
variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- Sesquilinear GNS inner product on $B \otimes_{\mathbb{C}} B$. -/
noncomputable def gnsInnerTensor (ψ : B →ₗ[ℂ] ℂ) (u v : B ⊗[ℂ] B) : ℂ :=
  gnsInner (tensorFunctional ψ) u v
theorem gnsInnerTensor_def (ψ : B →ₗ[ℂ] ℂ) (u v : B ⊗[ℂ] B) :
    gnsInnerTensor ψ u v = (TensorProduct.lid ℂ ℂ) (TensorProduct.map ψ ψ (star u * v)) := by rfl
@[simp, grind =] theorem gnsInnerTensor_tmul (ψ : B →ₗ[ℂ] ℂ) (a₁ b₁ a₂ b₂ : B) :
    gnsInnerTensor ψ (a₁ ⊗ₜ[ℂ] b₁) (a₂ ⊗ₜ[ℂ] b₂) = gnsInner ψ a₁ a₂ * gnsInner ψ b₁ b₂ := by
  simp [gnsInnerTensor, gnsInner]
@[simp, grind =] theorem gnsInnerTensor_zero_left (ψ : B →ₗ[ℂ] ℂ) (v : B ⊗[ℂ] B) :
    gnsInnerTensor ψ 0 v = 0 := gnsInner_zero_left (tensorFunctional ψ) v
@[simp, grind =] theorem gnsInnerTensor_zero_right (ψ : B →ₗ[ℂ] ℂ) (u : B ⊗[ℂ] B) :
    gnsInnerTensor ψ u 0 = 0 := gnsInner_zero_right (tensorFunctional ψ) u
@[simp, grind =] theorem gnsInnerTensor_add_left (ψ : B →ₗ[ℂ] ℂ) (u₁ u₂ v : B ⊗[ℂ] B) :
    gnsInnerTensor ψ (u₁ + u₂) v = gnsInnerTensor ψ u₁ v + gnsInnerTensor ψ u₂ v :=
  gnsInner_add_left (tensorFunctional ψ) u₁ u₂ v
@[simp, grind =] theorem gnsInnerTensor_add_right (ψ : B →ₗ[ℂ] ℂ) (u v₁ v₂ : B ⊗[ℂ] B) :
    gnsInnerTensor ψ u (v₁ + v₂) = gnsInnerTensor ψ u v₁ + gnsInnerTensor ψ u v₂ :=
  gnsInner_add_right (tensorFunctional ψ) u v₁ v₂
@[simp, grind =] theorem gnsInnerTensor_sub_left (ψ : B →ₗ[ℂ] ℂ) (u₁ u₂ v : B ⊗[ℂ] B) :
    gnsInnerTensor ψ (u₁ - u₂) v = gnsInnerTensor ψ u₁ v - gnsInnerTensor ψ u₂ v :=
  gnsInner_sub_left (tensorFunctional ψ) u₁ u₂ v
@[simp, grind =] theorem gnsInnerTensor_smul_left (ψ : B →ₗ[ℂ] ℂ) (c : ℂ) (u v : B ⊗[ℂ] B) :
    gnsInnerTensor ψ (c • u) v = star c * gnsInnerTensor ψ u v :=
  gnsInner_smul_left (tensorFunctional ψ) c u v
@[simp, grind =] theorem gnsInnerTensor_smul_right (ψ : B →ₗ[ℂ] ℂ) (c : ℂ) (u v : B ⊗[ℂ] B) :
    gnsInnerTensor ψ u (c • v) = c * gnsInnerTensor ψ u v :=
  gnsInner_smul_right (tensorFunctional ψ) c u v
private theorem gnsInnerTensor_sum_left {ι : Type*} (ψ : B →ₗ[ℂ] ℂ) (s : Finset ι)
    (f : ι → B ⊗[ℂ] B) (v : B ⊗[ℂ] B) :
    gnsInnerTensor ψ (∑ i ∈ s, f i) v = ∑ i ∈ s, gnsInnerTensor ψ (f i) v := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
private theorem gnsInnerTensor_sum_right {ι : Type*} (ψ : B →ₗ[ℂ] ℂ) (u : B ⊗[ℂ] B)
    (s : Finset ι) (f : ι → B ⊗[ℂ] B) :
    gnsInnerTensor ψ u (∑ i ∈ s, f i) = ∑ i ∈ s, gnsInnerTensor ψ u (f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
private def WithGNS (_ψ : B →ₗ[ℂ] ℂ) (V : Submodule ℂ B) : Type _ := V
private instance (ψ : B →ₗ[ℂ] ℂ) (V : Submodule ℂ B) : AddCommGroup (WithGNS ψ V) :=
  inferInstanceAs (AddCommGroup V)
private instance (ψ : B →ₗ[ℂ] ℂ) (V : Submodule ℂ B) : Module ℂ (WithGNS ψ V) :=
  inferInstanceAs (Module ℂ V)
private instance (ψ : B →ₗ[ℂ] ℂ) (V : Submodule ℂ B) [FiniteDimensional ℂ V] :
    FiniteDimensional ℂ (WithGNS ψ V) := inferInstanceAs (FiniteDimensional ℂ V)
private def toWithGNS (ψ : B →ₗ[ℂ] ℂ) (V : Submodule ℂ B) : V ≃ₗ[ℂ] WithGNS ψ V :=
  LinearEquiv.refl ℂ V
@[instance_reducible]
private def gnsSubCore {ψ : B →ₗ[ℂ] ℂ} (hψ : IsFaithfulPosFunctional ψ) (V : Submodule ℂ B) :
    InnerProductSpace.Core ℂ (WithGNS ψ V) where
  inner x y := gnsInner ψ ((toWithGNS ψ V).symm x).1 ((toWithGNS ψ V).symm y).1
  conj_inner_symm _ _ := gnsInner_conj_symm hψ _ _
  re_inner_nonneg _ := gnsInner_self_re_nonneg hψ _
  add_left _ _ _ := gnsInner_add_left ψ _ _ _
  smul_left _ _ r := gnsInner_smul_left ψ r _ _
  definite _ hx := (toWithGNS ψ V).symm.injective
    (Subtype.ext ((gnsInner_self_eq_zero_iff hψ).mp hx))
@[instance_reducible]
private noncomputable def withGNSNormedAddCommGroup {ψ : B →ₗ[ℂ] ℂ}
    (hψ : IsFaithfulPosFunctional ψ) (V : Submodule ℂ B) : NormedAddCommGroup (WithGNS ψ V) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (WithGNS ψ V) _ _ _ (gnsSubCore hψ V)
@[instance_reducible]
private noncomputable def withGNSInnerProductSpace {ψ : B →ₗ[ℂ] ℂ}
    (hψ : IsFaithfulPosFunctional ψ) (V : Submodule ℂ B) :
    @InnerProductSpace ℂ (WithGNS ψ V) _
      (withGNSNormedAddCommGroup hψ V).toSeminormedAddCommGroup :=
  @InnerProductSpace.ofCore ℂ (WithGNS ψ V) _ _ _ (gnsSubCore hψ V).toCore
private theorem exists_gnsOrthonormalBasis {ψ : B →ₗ[ℂ] ℂ} (hψ : IsFaithfulPosFunctional ψ)
    (V : Submodule ℂ B) [FiniteDimensional ℂ V] :
    ∃ (d : ℕ) (e : Fin d → B),
      (∀ k l : Fin d, gnsInner ψ (e k) (e l) = if k = l then 1 else 0) ∧
      (∀ x ∈ V, ∑ k : Fin d, gnsInner ψ (e k) x • e k = x) := by
  let _ : NormedAddCommGroup (WithGNS ψ V) := withGNSNormedAddCommGroup hψ V
  let _ : InnerProductSpace ℂ (WithGNS ψ V) := withGNSInnerProductSpace hψ V
  let b := stdOrthonormalBasis ℂ (WithGNS ψ V)
  refine ⟨Module.finrank ℂ (WithGNS ψ V), fun k ↦ ((toWithGNS ψ V).symm (b k)).1,
    fun k l ↦ orthonormal_iff_ite.mp b.orthonormal k l, fun x hx ↦ ?_⟩
  have hsum := congrArg (fun w : WithGNS ψ V ↦ ((toWithGNS ψ V).symm w).1)
    (b.sum_repr' (toWithGNS ψ V ⟨x, hx⟩))
  have hsum' : ∑ k, ⟪b k, toWithGNS ψ V ⟨x, hx⟩⟫_ℂ • ((toWithGNS ψ V).symm (b k)).1 = x := by
    simpa [map_sum, LinearEquiv.map_smul] using hsum
  exact hsum'
private theorem isFaithfulPosFunctional_tensorFunctional {ψ : B →ₗ[ℂ] ℂ}
    (hψ : IsFaithfulPosFunctional ψ) : IsFaithfulPosFunctional (tensorFunctional ψ) := by
  have hkey : ∀ u : B ⊗[ℂ] B, ∃ (d : ℕ) (z : Fin d → B),
      tensorFunctional ψ (star u * u) = ∑ k : Fin d, gnsInner ψ (z k) (z k) ∧
      ((∀ k : Fin d, z k = 0) → u = 0) := fun u ↦ by
    obtain ⟨m, x, y, rfl⟩ := exists_fin_sum_tmul u
    let V : Submodule ℂ B := Submodule.span ℂ (Set.range x)
    have _ : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range x)
    obtain ⟨d, e, he_orth, he_repr⟩ := exists_gnsOrthonormalBasis hψ V
    let z : Fin d → B := fun k ↦ ∑ i : Fin m, gnsInner ψ (e k) (x i) • y i
    have hu_eq : (∑ i : Fin m, x i ⊗ₜ[ℂ] y i) = ∑ k : Fin d, e k ⊗ₜ[ℂ] z k := by
      calc (∑ i : Fin m, x i ⊗ₜ[ℂ] y i)
          = ∑ i : Fin m, (∑ k : Fin d, gnsInner ψ (e k) (x i) • e k) ⊗ₜ[ℂ] y i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [he_repr (x i) (Submodule.subset_span ⟨i, rfl⟩)]
        _ = ∑ i : Fin m, ∑ k : Fin d, e k ⊗ₜ[ℂ] (gnsInner ψ (e k) (x i) • y i) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [TensorProduct.sum_tmul]
              exact Finset.sum_congr rfl fun k _ ↦ TensorProduct.smul_tmul _ _ _
        _ = ∑ k : Fin d, e k ⊗ₜ[ℂ] z k := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ (TensorProduct.tmul_sum _ _ _).symm
    refine ⟨d, z, ?_, fun hz ↦ by simp [hu_eq, hz]⟩
    change gnsInnerTensor ψ _ _ = _
    rw [hu_eq, gnsInnerTensor_sum_left]
    simp_rw [gnsInnerTensor_sum_right, gnsInnerTensor_tmul, he_orth]; simp
  refine ⟨fun u ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨d, z, hval, _⟩ := hkey u; rw [hval]
    exact ⟨by rw [re_sum]; exact Finset.sum_nonneg fun k _ ↦ gnsInner_self_re_nonneg hψ (z k),
      by rw [im_sum]; exact Finset.sum_eq_zero fun k _ ↦ gnsInner_self_im_eq_zero hψ (z k)⟩
  · obtain ⟨d, z, hval, hzero⟩ := hkey u
    refine hzero fun k ↦ (gnsInner_self_eq_zero_iff hψ).mp ?_
    have hre : ∑ j : Fin d, (gnsInner ψ (z j) (z j)).re = 0 := by
      simpa [hval, re_sum] using congrArg Complex.re hu
    have hk_re : (gnsInner ψ (z k) (z k)).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ gnsInner_self_re_nonneg hψ (z j)).mp hre k
        (Finset.mem_univ k)
    exact Complex.ext hk_re (gnsInner_self_im_eq_zero hψ (z k))
theorem gnsInnerTensor_self_eq_zero_iff {ψ : B →ₗ[ℂ] ℂ} (hψ : IsFaithfulPosFunctional ψ)
    {u : B ⊗[ℂ] B} : gnsInnerTensor ψ u u = 0 ↔ u = 0 :=
  gnsInner_self_eq_zero_iff (isFaithfulPosFunctional_tensorFunctional hψ)
theorem eq_zero_of_forall_gnsInnerTensor_tmul_eq_zero {ψ : B →ₗ[ℂ] ℂ}
    (hψ : IsFaithfulPosFunctional ψ) {u : B ⊗[ℂ] B}
    (h : ∀ b c : B, gnsInnerTensor ψ u (b ⊗ₜ[ℂ] c) = 0) : u = 0 := by
  refine (gnsInnerTensor_self_eq_zero_iff hψ).mp ?_
  have hall : ∀ w : B ⊗[ℂ] B, gnsInnerTensor ψ u w = 0 := fun w ↦
    w.inductionOn h fun _ _ hw₁ hw₂ ↦ by simp [hw₁, hw₂]
  exact hall u
theorem eq_iff_forall_gnsInnerTensor_tmul_eq {ψ : B →ₗ[ℂ] ℂ}
    (hψ : IsFaithfulPosFunctional ψ) {u₁ u₂ : B ⊗[ℂ] B} :
    u₁ = u₂ ↔ ∀ b c : B, gnsInnerTensor ψ u₁ (b ⊗ₜ[ℂ] c) = gnsInnerTensor ψ u₂ (b ⊗ₜ[ℂ] c) :=
  ⟨fun h _ _ ↦ by rw [h], fun h ↦ sub_eq_zero.mp <|
    eq_zero_of_forall_gnsInnerTensor_tmul_eq_zero hψ fun b c ↦ by
      rw [gnsInnerTensor_sub_left, h b c, sub_self]⟩

section FiniteDimensional

variable [FiniteDimensional ℂ B]
private theorem exists_comul (ψ : B →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ) :
    ∃ f : B →ₗ[ℂ] B ⊗[ℂ] B,
      ∀ a b c : B, gnsInnerTensor ψ (f a) (b ⊗ₜ[ℂ] c) = gnsInner ψ a (b * c) := by
  obtain ⟨d, e, _, he_repr⟩ := exists_gnsOrthonormalBasis hψ (⊤ : Submodule ℂ B)
  let termMap : Fin d → Fin d → (B →ₗ[ℂ] B ⊗[ℂ] B) := fun i j ↦
    { toFun a := gnsInner ψ (e i * e j) a • (e i ⊗ₜ[ℂ] e j)
      map_add' _ _ := by simp [add_smul]
      map_smul' _ _ := by simp [mul_smul] }
  refine ⟨∑ i : Fin d, ∑ j : Fin d, termMap i j, fun a b c ↦ ?_⟩
  have hterm : ∀ i j : Fin d, gnsInnerTensor ψ (termMap i j a) (b ⊗ₜ[ℂ] c) =
      gnsInner ψ a (e i * e j) * (gnsInner ψ (e i) b * gnsInner ψ (e j) c) := fun i j ↦ by
    change gnsInnerTensor ψ (gnsInner ψ (e i * e j) a • (e i ⊗ₜ[ℂ] e j)) (b ⊗ₜ[ℂ] c) = _
    rw [gnsInnerTensor_smul_left, gnsInnerTensor_tmul, gnsInner_conj_symm hψ]
  simp_rw [LinearMap.sum_apply, gnsInnerTensor_sum_left, hterm]
  calc (∑ i : Fin d, ∑ j : Fin d,
          gnsInner ψ a (e i * e j) * (gnsInner ψ (e i) b * gnsInner ψ (e j) c))
      = gnsInner ψ a (∑ i : Fin d, ∑ j : Fin d,
          (gnsInner ψ (e i) b * gnsInner ψ (e j) c) • (e i * e j)) := by
        simp only [gnsInner_def, Finset.mul_sum, map_sum, Algebra.mul_smul_comm, map_smul,
          smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = gnsInner ψ a ((∑ i : Fin d, gnsInner ψ (e i) b • e i) *
          (∑ j : Fin d, gnsInner ψ (e j) c • e j)) := by
        congr 1; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ (smul_mul_smul_comm _ _ _ _).symm
    _ = gnsInner ψ a (b * c) := by rw [he_repr b trivial, he_repr c trivial]

/-- Comultiplication $m^\ast : B \to B \otimes_{\mathbb{C}} B$ adjoint to multiplication $m$
with respect to the GNS inner product. -/
noncomputable def comul (ψ : B →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ) :
    B →ₗ[ℂ] B ⊗[ℂ] B := (exists_comul ψ hψ).choose
@[simp, grind =] theorem comul_spec (ψ : B →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ) (a b c : B) :
    gnsInnerTensor ψ (comul ψ hψ a) (b ⊗ₜ[ℂ] c) = gnsInner ψ a (b * c) :=
  (exists_comul ψ hψ).choose_spec a b c
theorem gnsInnerTensor_comul_left (ψ : B →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ)
    (a : B) (w : B ⊗[ℂ] B) :
    gnsInnerTensor ψ (comul ψ hψ a) w = gnsInner ψ a (mulLinearMap B w) :=
  w.inductionOn (comul_spec ψ hψ a) fun _ _ hw₁ hw₂ ↦ by simp [hw₁, hw₂]
theorem comul_apply_eq_iff {ψ : B →ₗ[ℂ] ℂ} (hψ : IsFaithfulPosFunctional ψ)
    {a : B} {u : B ⊗[ℂ] B} :
    comul ψ hψ a = u ↔ ∀ b c : B, gnsInnerTensor ψ u (b ⊗ₜ[ℂ] c) = gnsInner ψ a (b * c) := by
  rw [eq_iff_forall_gnsInnerTensor_tmul_eq hψ]
  exact forall₂_congr fun _ _ ↦ by rw [comul_spec]; exact eq_comm
theorem eq_comul_of_gnsInnerTensor_eq {ψ : B →ₗ[ℂ] ℂ} (hψ : IsFaithfulPosFunctional ψ)
    {f : B →ₗ[ℂ] B ⊗[ℂ] B}
    (hf : ∀ a b c : B, gnsInnerTensor ψ (f a) (b ⊗ₜ[ℂ] c) = gnsInner ψ a (b * c)) :
    f = comul ψ hψ := LinearMap.ext fun a ↦ ((comul_apply_eq_iff hψ).mpr (hf a)).symm
theorem comul_congr {ψ₁ ψ₂ : B →ₗ[ℂ] ℂ} (h : ψ₁ = ψ₂)
    (h₁ : IsFaithfulPosFunctional ψ₁) (h₂ : IsFaithfulPosFunctional ψ₂) :
    comul ψ₁ h₁ = comul ψ₂ h₂ := by subst h; rfl

/-- A pair $(B, \psi)$ is a **quantum set** if $\psi$ is a faithful positive functional whose
comultiplication $m^\ast$ satisfies $m \circ m^\ast = \mathrm{Id}_B$. -/
def IsQuantumSet (ψ : B →ₗ[ℂ] ℂ) : Prop :=
  ∃ hψ : IsFaithfulPosFunctional ψ, (mulLinearMap B).comp (comul ψ hψ) = LinearMap.id
theorem isQuantumSet_def (ψ : B →ₗ[ℂ] ℂ) :
    IsQuantumSet ψ =
      (∃ hψ : IsFaithfulPosFunctional ψ, (mulLinearMap B).comp (comul ψ hψ) = LinearMap.id) := by
  rfl
theorem IsQuantumSet.isFaithfulPosFunctional {ψ : B →ₗ[ℂ] ℂ} (h : IsQuantumSet ψ) :
    IsFaithfulPosFunctional ψ := h.choose
@[simp, grind =] theorem IsQuantumSet.mul_comp_comul_eq_id {ψ : B →ₗ[ℂ] ℂ} (h : IsQuantumSet ψ)
    (hψ : IsFaithfulPosFunctional ψ) :
    (mulLinearMap B).comp (comul ψ hψ) = LinearMap.id := h.choose_spec

/-- A faithful positive functional $\psi : B \to \mathbb{C}$ is a **$\delta$-form** if
$\delta \ge 0$, $\psi(1) = 1$, and $m \circ m^\ast = \delta^2 \mathrm{Id}_B$. -/
def IsDeltaForm (ψ : B →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ψ 1 = 1 ∧ (mulLinearMap B).comp (comul ψ hψ) = ((δ ^ 2 : ℝ) : ℂ) • LinearMap.id
theorem isDeltaForm_def (ψ : B →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ) (δ : ℝ) :
    IsDeltaForm ψ hψ δ = (0 ≤ δ ∧ ψ 1 = 1 ∧
      (mulLinearMap B).comp (comul ψ hψ) = ((δ ^ 2 : ℝ) : ℂ) • LinearMap.id) := by rfl

end FiniteDimensional

end TensorAndComul

section TracialAndIso

/-- A linear functional $\psi : B \to \mathbb{C}$ is **tracial** if $\psi(x y) = \psi(y x)$. -/
def IsTracialFunctional {B : Type*} [Ring B] [Algebra ℂ B] (ψ : B →ₗ[ℂ] ℂ) : Prop :=
  ∀ x y : B, ψ (x * y) = ψ (y * x)
theorem isTracialFunctional_def {B : Type*} [Ring B] [Algebra ℂ B] (ψ : B →ₗ[ℂ] ℂ) :
    IsTracialFunctional ψ = (∀ x y : B, ψ (x * y) = ψ (y * x)) := by rfl

/-- A $\mathbb{C}$-$\ast$-algebra isomorphism $\pi : B \simeq_{\ast} B'$ is a **quantum set
isomorphism** from $(B, \psi)$ to $(B', \psi')$ if $\psi' \circ \pi = \psi$. -/
def IsQuantumSetIso {B B' : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    [Ring B'] [StarRing B'] [Algebra ℂ B']
    (ψ : B →ₗ[ℂ] ℂ) (ψ' : B' →ₗ[ℂ] ℂ) (π : B ≃⋆ₐ[ℂ] B') : Prop :=
  ψ'.comp π.toAlgEquiv.toLinearMap = ψ
theorem isQuantumSetIso_def {B B' : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    [Ring B'] [StarRing B'] [Algebra ℂ B']
    (ψ : B →ₗ[ℂ] ℂ) (ψ' : B' →ₗ[ℂ] ℂ) (π : B ≃⋆ₐ[ℂ] B') :
    IsQuantumSetIso ψ ψ' π = (ψ'.comp π.toAlgEquiv.toLinearMap = ψ) := by rfl
theorem isQuantumSetIso_iff_forall {B B' : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    [Ring B'] [StarRing B'] [Algebra ℂ B']
    {ψ : B →ₗ[ℂ] ℂ} {ψ' : B' →ₗ[ℂ] ℂ} {π : B ≃⋆ₐ[ℂ] B'} :
    IsQuantumSetIso ψ ψ' π ↔ ∀ x : B, ψ' (π x) = ψ x := by
  rw [isQuantumSetIso_def, LinearMap.ext_iff]; rfl
theorem IsQuantumSetIso.apply {B B' : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    [Ring B'] [StarRing B'] [Algebra ℂ B']
    {ψ : B →ₗ[ℂ] ℂ} {ψ' : B' →ₗ[ℂ] ℂ} {π : B ≃⋆ₐ[ℂ] B'}
    (h : IsQuantumSetIso ψ ψ' π) (x : B) : ψ' (π x) = ψ x := isQuantumSetIso_iff_forall.mp h x
theorem IsQuantumSetIso.symm {B B' : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    [Ring B'] [StarRing B'] [Algebra ℂ B']
    {ψ : B →ₗ[ℂ] ℂ} {ψ' : B' →ₗ[ℂ] ℂ} {π : B ≃⋆ₐ[ℂ] B'}
    (h : IsQuantumSetIso ψ ψ' π) : IsQuantumSetIso ψ' ψ π.symm :=
  isQuantumSetIso_iff_forall.mpr fun y ↦ by simpa using (h.apply (π.symm y)).symm
theorem IsQuantumSetIso.trans {B B' B'' : Type*}
    [Ring B] [StarRing B] [Algebra ℂ B] [Ring B'] [StarRing B'] [Algebra ℂ B']
    [Ring B''] [StarRing B''] [Algebra ℂ B'']
    {ψ : B →ₗ[ℂ] ℂ} {ψ' : B' →ₗ[ℂ] ℂ} {ψ'' : B'' →ₗ[ℂ] ℂ}
    {π₁ : B ≃⋆ₐ[ℂ] B'} {π₂ : B' ≃⋆ₐ[ℂ] B''}
    (h₁ : IsQuantumSetIso ψ ψ' π₁) (h₂ : IsQuantumSetIso ψ' ψ'' π₂) :
    IsQuantumSetIso ψ ψ'' (π₁.trans π₂) :=
  isQuantumSetIso_iff_forall.mpr fun x ↦ (h₂.apply (π₁ x)).trans (h₁.apply x)

/-- Automorphism group $\mathrm{Aut}(B, \psi)$ of a quantum set $(B, \psi)$. -/
def QuantumSetAut (B : Type*) [Ring B] [StarRing B] [Algebra ℂ B]
    (ψ : B →ₗ[ℂ] ℂ) : Subgroup (B ≃⋆ₐ[ℂ] B) where
  carrier := {π : B ≃⋆ₐ[ℂ] B | ψ.comp π.toAlgEquiv.toLinearMap = ψ}
  one_mem' := LinearMap.ext fun _ ↦ rfl
  mul_mem' {π₁ π₂} h₁ h₂ := LinearMap.ext fun x ↦
    (LinearMap.congr_fun h₁ (π₂ x)).trans (LinearMap.congr_fun h₂ x)
  inv_mem' {π} h := LinearMap.ext fun x ↦ by
    change ψ (π.symm x) = ψ x; simpa using (LinearMap.congr_fun h (π.symm x)).symm
@[simp, grind =] theorem mem_quantumSetAut_iff {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    {ψ : B →ₗ[ℂ] ℂ} {π : B ≃⋆ₐ[ℂ] B} :
    π ∈ QuantumSetAut B ψ ↔ ψ.comp π.toAlgEquiv.toLinearMap = ψ := by rfl
theorem mem_quantumSetAut_iff_isQuantumSetIso {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    {ψ : B →ₗ[ℂ] ℂ} {π : B ≃⋆ₐ[ℂ] B} :
    π ∈ QuantumSetAut B ψ ↔ IsQuantumSetIso ψ ψ π := by rfl

end TracialAndIso

/-! ### Matrix quantum sets on $M_n(\mathbb{C})$ and $\delta$-forms -/

section MatrixQuantumSets

/-- Linear functional $X \mapsto \mathrm{Tr}(D X)$ on $M_n(\mathbb{C})$. -/
def traceFunctional {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ where
  toFun X := (D * X).trace
  map_add' X Y := by rw [mul_add, trace_add]
  map_smul' c X := by simp
theorem traceFunctional_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) :
    ⇑(traceFunctional D) = fun X ↦ (D * X).trace := by rfl
@[simp, grind =] theorem traceFunctional_apply {n : ℕ} (D X : Matrix (Fin n) (Fin n) ℂ) :
    traceFunctional D X = (D * X).trace := by rfl
@[grind =] theorem traceFunctional_smul {n : ℕ} (α : ℂ) (D : Matrix (Fin n) (Fin n) ℂ) :
    traceFunctional (α • D) = α • traceFunctional D := by ext X; simp
private theorem trace_mul_single_one {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (D * Matrix.single j i (1 : ℂ)).trace = D i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro k _ hk; simp [hk.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim
theorem traceFunctional_injective {n : ℕ} : Function.Injective (@traceFunctional n) := by
  intro D₁ D₂ h; ext i j
  simpa only [traceFunctional_apply, trace_mul_single_one] using
    LinearMap.congr_fun h (Matrix.single j i 1)
private theorem exists_traceFunctional_eq {n : ℕ} (ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) :
    ∃ D : Matrix (Fin n) (Fin n) ℂ, traceFunctional D = ψ := by
  refine ⟨Matrix.of fun i j ↦ ψ (Matrix.single j i 1), LinearMap.ext fun X ↦ ?_⟩
  conv_rhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [traceFunctional_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
    map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hsmul : Matrix.single j i (X j i) = X j i • Matrix.single j i (1 : ℂ) := by
    ext p q; simp [Matrix.single]
  rw [hsmul, map_smul, smul_eq_mul, mul_comm]

/-- A matrix trace functional $\mathrm{Tr}(D \,\cdot)$ on $M_n(\mathbb{C})$ is faithful and
positive if and only if $D$ is positive definite. -/
@[simp, grind =] theorem isFaithfulPosFunctional_traceFunctional_iff {n : ℕ}
    {D : Matrix (Fin n) (Fin n) ℂ} :
    IsFaithfulPosFunctional (traceFunctional D) ↔ D.PosDef := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ ↦ Matrix.PosDef.of_isEmpty D,
      fun _ ↦ ⟨fun x ↦ by rw [Subsingleton.elim x 0]; simp, fun x _ ↦ Subsingleton.elim x 0⟩⟩
  · refine ⟨fun hψ ↦ ?_, fun hD ↦ ?_⟩
    · have hHerm : D.IsHermitian := by
        ext i j
        simpa [traceFunctional_apply, star_eq_conjTranspose, conjTranspose_single,
          trace_mul_single_one] using (hψ.map_star (Matrix.single i j 1)).symm
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
      let i₀ : Fin n := ⟨0, hn⟩
      let X : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ if i = i₀ then star (v j) else 0
      have hXne : X ≠ 0 := fun hX0 ↦ hv (funext fun j ↦ star_eq_zero.mp (by
        simpa [X] using congrFun (congrFun hX0 i₀) j))
      have hval : traceFunctional D (star X * X) = star v ⬝ᵥ (D *ᵥ v) := by
        simp only [traceFunctional_apply, star_eq_conjTranspose, Matrix.trace, Matrix.diag,
          Matrix.mul_apply, conjTranspose_apply, X, of_apply, dotProduct, mulVec, Pi.star_apply]
        calc (∑ i : Fin n, ∑ j : Fin n, D i j * ∑ k : Fin n,
                star (if k = i₀ then star (v j) else 0) * if k = i₀ then star (v i) else 0)
            = ∑ i : Fin n, ∑ j : Fin n, D i j * (v j * star (v i)) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              congr 1; rw [Finset.sum_eq_single i₀]
              · simp
              · intro k _ hk; simp [hk]
              · intro hi₀; exact (hi₀ (Finset.mem_univ i₀)).elim
          _ = ∑ i : Fin n, star (v i) * ∑ j : Fin n, D i j * v j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [← hval, Complex.pos_iff]
      exact ⟨hψ.re_star_mul_self_pos hXne, (hψ.im_star_mul_self_eq_zero X).symm⟩
    · refine ⟨fun X ↦ ?_, fun X hX ↦ ?_⟩
      · have htr : (D * (star X * X)).trace = (X * D * Xᴴ).trace := by
          rw [star_eq_conjTranspose, ← mul_assoc, trace_mul_comm, ← mul_assoc]
        rw [traceFunctional_apply, htr]
        obtain ⟨hre, him⟩ :=
          Complex.nonneg_iff.mp (hD.posSemidef.mul_mul_conjTranspose_same X).trace_nonneg
        exact ⟨hre, him.symm⟩
      · have htr : (D * (star X * X)).trace = (X * D * Xᴴ).trace := by
          rw [star_eq_conjTranspose, ← mul_assoc, trace_mul_comm, ← mul_assoc]
        rw [traceFunctional_apply, htr] at hX
        have hzero : X * D * Xᴴ = 0 :=
          (hD.posSemidef.mul_mul_conjTranspose_same X).trace_eq_zero_iff.mp hX
        ext i j; change X i j = 0; by_contra hij
        let w : Fin n → ℂ := fun k ↦ star (X i k)
        have hpos := hD.dotProduct_mulVec_pos
          (show w ≠ 0 from fun hw0 ↦ hij (star_eq_zero.mp (congrFun hw0 j)))
        have hdiag : star w ⬝ᵥ (D *ᵥ w) = (X * D * Xᴴ) i i := by
          simp only [w, dotProduct, mulVec, Pi.star_apply, star_star, Matrix.mul_apply,
            conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
        have hdiag0 : star w ⬝ᵥ (D *ᵥ w) = 0 := by simpa [hzero] using hdiag
        rw [hdiag0] at hpos; exact lt_irrefl (0 : ℂ) hpos
theorem existsUnique_densityMatrix {n : ℕ} (ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ)
    (hψ : IsFaithfulPosFunctional ψ) :
    ∃! D : Matrix (Fin n) (Fin n) ℂ, D.PosDef ∧ traceFunctional D = ψ := by
  obtain ⟨D, hD⟩ := exists_traceFunctional_eq ψ
  exact ⟨D, ⟨isFaithfulPosFunctional_traceFunctional_iff.mp (hD ▸ hψ), hD⟩,
    fun _ hD' ↦ traceFunctional_injective (hD'.2.trans hD.symm)⟩

/-- The unique positive-definite density matrix representing $\psi$ on $M_n(\mathbb{C})$. -/
noncomputable def densityMatrix {n : ℕ} (ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ)
    (hψ : IsFaithfulPosFunctional ψ) : Matrix (Fin n) (Fin n) ℂ :=
  (existsUnique_densityMatrix ψ hψ).choose
theorem densityMatrix_posDef {n : ℕ} (ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ)
    (hψ : IsFaithfulPosFunctional ψ) : (densityMatrix ψ hψ).PosDef :=
  (existsUnique_densityMatrix ψ hψ).choose_spec.1.1
@[simp, grind =] theorem traceFunctional_densityMatrix {n : ℕ}
    (ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ) :
    traceFunctional (densityMatrix ψ hψ) = ψ :=
  (existsUnique_densityMatrix ψ hψ).choose_spec.1.2
@[simp, grind =] theorem trace_densityMatrix_mul {n : ℕ}
    (ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ)
    (X : Matrix (Fin n) (Fin n) ℂ) : (densityMatrix ψ hψ * X).trace = ψ X :=
  LinearMap.congr_fun (traceFunctional_densityMatrix ψ hψ) X
theorem eq_densityMatrix_of_traceFunctional_eq {n : ℕ} {ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ}
    (hψ : IsFaithfulPosFunctional ψ) {D : Matrix (Fin n) (Fin n) ℂ}
    (hD : traceFunctional D = ψ) : D = densityMatrix ψ hψ :=
  traceFunctional_injective (hD.trans (traceFunctional_densityMatrix ψ hψ).symm)
private theorem posDef_and_isUnit_det_of_smul_traceFunctional {n : ℕ} [NeZero n]
    {ρ : Matrix (Fin n) (Fin n) ℂ} {α : ℂ}
    (hψ : IsFaithfulPosFunctional (α • traceFunctional ρ)) :
    (α • ρ).PosDef ∧ α ≠ 0 ∧ IsUnit ρ.det := by
  have hPD : (α • ρ).PosDef := by
    rw [← traceFunctional_smul, isFaithfulPosFunctional_traceFunctional_iff] at hψ; exact hψ
  have hDet : IsUnit (α • ρ).det := (Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit
  have hα : α ≠ 0 := fun h0 ↦ by rw [h0, zero_smul, det_zero] at hDet; exact not_isUnit_zero hDet
  have hρ_det : IsUnit ρ.det := by
    rw [det_smul, Fintype.card_fin] at hDet; exact isUnit_of_mul_isUnit_right hDet
  exact ⟨hPD, hα, hρ_det⟩

/-- Explicit comultiplication formula on $M_n(\mathbb{C})$ for
$\psi = \alpha \mathrm{Tr}(\rho \,\cdot)$. -/
theorem comul_single_mul_inv {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} {α : ℂ}
    (hψ : IsFaithfulPosFunctional (α • traceFunctional ρ)) (i j : Fin n) :
    comul (α • traceFunctional ρ) hψ (Matrix.single i j 1 * ρ⁻¹) =
      α⁻¹ • ∑ k : Fin n, (Matrix.single i k 1 * ρ⁻¹) ⊗ₜ[ℂ] (Matrix.single k j 1 * ρ⁻¹) := by
  have _ : NeZero n := ⟨(Fin.pos i).ne'⟩
  obtain ⟨hPD, hα, hρ_det⟩ := posDef_and_isUnit_det_of_smul_traceFunctional hψ
  have hρ_inv_mul : ρ⁻¹ * ρ = 1 := Matrix.nonsing_inv_mul ρ hρ_det
  have hD_star_inv : (α • ρ) * star (ρ⁻¹) = star α • 1 := by
    have hHerm : α • ρ = star (α • ρ) := hPD.isHermitian.symm
    calc (α • ρ) * star (ρ⁻¹) = star (α • ρ) * star (ρ⁻¹) := by rw [← hHerm]
      _ = star (ρ⁻¹ * (α • ρ)) := (star_mul ρ⁻¹ (α • ρ)).symm
      _ = star α • 1 := by rw [mul_smul_comm, hρ_inv_mul, star_smul, star_one]
  have hgns : ∀ (p q : Fin n) (X : Matrix (Fin n) (Fin n) ℂ),
      gnsInner (α • traceFunctional ρ) (Matrix.single p q 1 * ρ⁻¹) X = star α * X p q := by
    intro p q X
    rw [gnsInner_def, ← traceFunctional_smul, traceFunctional_apply, star_mul,
      ← mul_assoc (α • ρ), ← mul_assoc (α • ρ), hD_star_inv]
    have h1 : star (Matrix.single p q (1 : ℂ)) = Matrix.single q p (1 : ℂ) := by
      simp [star_eq_conjTranspose]
    rw [h1, smul_mul_assoc, one_mul, smul_mul_assoc, trace_smul, trace_mul_comm,
      trace_mul_single_one, smul_eq_mul]
  rw [comul_apply_eq_iff hψ]; intro B C
  rw [gnsInnerTensor_smul_left, gnsInnerTensor_sum_left, hgns i j (B * C)]
  simp_rw [gnsInnerTensor_tmul, hgns]; rw [star_inv₀, Matrix.mul_apply]
  have hα' : star α ≠ 0 := star_ne_zero.mpr hα
  calc (star α)⁻¹ * ∑ k : Fin n, star α * B i k * (star α * C k j)
      = ((star α)⁻¹ * star α) * (star α * ∑ k : Fin n, B i k * C k j) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = star α * ∑ k : Fin n, B i k * C k j := by rw [inv_mul_cancel₀ hα', one_mul]

/-- For $\psi = \alpha \mathrm{Tr}(\rho \,\cdot)$ on $M_n(\mathbb{C})$,
$m \circ m^\ast = (\mathrm{Tr}(\rho^{-1}) / \alpha) \mathrm{Id}_n$. -/
theorem mul_comp_comul_smul_traceFunctional {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} {α : ℂ}
    (hψ : IsFaithfulPosFunctional (α • traceFunctional ρ)) :
    (mulLinearMap (Matrix (Fin n) (Fin n) ℂ)).comp (comul (α • traceFunctional ρ) hψ) =
      ((ρ⁻¹).trace / α) • LinearMap.id := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  · have _ : NeZero n := ⟨hn.ne'⟩
    obtain ⟨_, _, hρ_det⟩ := posDef_and_isUnit_det_of_smul_traceFunctional hψ
    have hρ_mul_inv : ρ * ρ⁻¹ = 1 := Matrix.mul_nonsing_inv ρ hρ_det
    have hbase : ∀ i j : Fin n,
        ((mulLinearMap (Matrix (Fin n) (Fin n) ℂ)).comp (comul (α • traceFunctional ρ) hψ))
          (Matrix.single i j (1 : ℂ) * ρ⁻¹) =
          (((ρ⁻¹).trace / α) • (LinearMap.id :
            Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ))
            (Matrix.single i j (1 : ℂ) * ρ⁻¹) := by
      intro i j
      rw [LinearMap.comp_apply, comul_single_mul_inv hψ i j, map_smul, map_sum]
      simp only [mulLinearMap_tmul, LinearMap.smul_apply, LinearMap.id_apply]
      have hmid : ∀ k : Fin n,
          Matrix.single i k (1 : ℂ) * ρ⁻¹ * Matrix.single k j (1 : ℂ) =
            (ρ⁻¹ k k) • Matrix.single i j (1 : ℂ) := fun k ↦ by
        ext p q; simp only [Matrix.mul_apply, Matrix.single_apply]
        by_cases hp : p = i
        · subst hp; by_cases hq : q = j
          · subst hq; simp
          · have hq' : j ≠ q := fun h ↦ hq h.symm; simp [hq']
        · have hp' : i ≠ p := fun h ↦ hp h.symm; simp [hp']
      have hsum : (∑ k : Fin n, (Matrix.single i k (1 : ℂ) * ρ⁻¹) *
            (Matrix.single k j (1 : ℂ) * ρ⁻¹)) =
          (ρ⁻¹).trace • (Matrix.single i j (1 : ℂ) * ρ⁻¹) := by
        calc (∑ k : Fin n, (Matrix.single i k (1 : ℂ) * ρ⁻¹) * (Matrix.single k j (1 : ℂ) * ρ⁻¹))
            = (∑ k : Fin n, Matrix.single i k (1 : ℂ) * ρ⁻¹ * Matrix.single k j (1 : ℂ)) * ρ⁻¹ := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by simp only [mul_assoc]
          _ = ((∑ k : Fin n, ρ⁻¹ k k) • Matrix.single i j (1 : ℂ)) * ρ⁻¹ := by
              simp only [hmid, Finset.sum_smul]
          _ = (ρ⁻¹).trace • (Matrix.single i j (1 : ℂ) * ρ⁻¹) := by rw [smul_mul_assoc]; rfl
      rw [hsum, smul_smul, div_eq_mul_inv, mul_comm]
    refine LinearMap.ext fun X ↦ ?_
    have hX : X = (X * ρ) * ρ⁻¹ := by rw [mul_assoc, hρ_mul_inv, mul_one]
    rw [hX, Matrix.matrix_eq_sum_single (X * ρ)]; simp only [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsmul : Matrix.single i j ((X * ρ) i j) * ρ⁻¹ =
        (X * ρ) i j • (Matrix.single i j (1 : ℂ) * ρ⁻¹) := by
      rw [← smul_mul_assoc]; congr 1; ext p q; simp [Matrix.single]
    rw [hsmul, map_smul, map_smul, hbase i j]

/-- On $M_n(\mathbb{C})$ ($n \ge 1$), $\psi$ is a $\delta$-form iff $\psi(1) = 1$,
$\delta \ge 0$, and $\delta^2 \psi$ defines a quantum set. -/
theorem isDeltaForm_iff_isQuantumSet_smul {n : ℕ} [NeZero n]
    {ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ} (hψ : IsFaithfulPosFunctional ψ) (δ : ℝ) :
    IsDeltaForm ψ hψ δ ↔ ψ 1 = 1 ∧ 0 ≤ δ ∧ IsQuantumSet (((δ ^ 2 : ℝ) : ℂ) • ψ) := by
  let ρ := densityMatrix ψ hψ
  have hψ_eq : ψ = (1 : ℂ) • traceFunctional ρ := by
    rw [one_smul]; exact (traceFunctional_densityMatrix ψ hψ).symm
  have htr_ne : (ρ⁻¹).trace ≠ 0 := (densityMatrix_posDef ψ hψ).inv.trace_pos.ne'
  have hcomul1 : (mulLinearMap (Matrix (Fin n) (Fin n) ℂ)).comp (comul ψ hψ) =
      (ρ⁻¹).trace • LinearMap.id := by
    have hψ1 : IsFaithfulPosFunctional ((1 : ℂ) • traceFunctional ρ) := hψ_eq ▸ hψ
    rw [comul_congr hψ_eq hψ hψ1, mul_comp_comul_smul_traceFunctional hψ1, div_one]
  constructor
  · rintro ⟨hδ_nn, hψ1, hmm⟩; rw [hcomul1] at hmm
    have htr_eq : (ρ⁻¹).trace = ((δ ^ 2 : ℝ) : ℂ) := by
      simpa using congrFun (congrFun (LinearMap.congr_fun hmm 1) ⟨0, NeZero.pos n⟩)
        ⟨0, NeZero.pos n⟩
    have hδ_ne : δ ≠ 0 := fun h0 ↦ htr_ne (by rw [h0] at htr_eq; simpa using htr_eq)
    have hψ' : IsFaithfulPosFunctional (((δ ^ 2 : ℝ) : ℂ) • ψ) :=
      hψ.smul (sq_pos_of_pos (lt_of_le_of_ne hδ_nn hδ_ne.symm))
    refine ⟨hψ1, hδ_nn, hψ', ?_⟩
    have hψ'_eq : (((δ ^ 2 : ℝ) : ℂ) • ψ) = (((δ ^ 2 : ℝ) : ℂ) • traceFunctional ρ) := by
      rw [hψ_eq, one_smul]
    have hψ'' : IsFaithfulPosFunctional (((δ ^ 2 : ℝ) : ℂ) • traceFunctional ρ) := hψ'_eq ▸ hψ'
    rw [comul_congr hψ'_eq hψ' hψ'', mul_comp_comul_smul_traceFunctional hψ'',
      (div_eq_one_iff_eq (by simp [hδ_ne])).mpr htr_eq, one_smul]
  · rintro ⟨hψ1, hδ_nn, hQ⟩
    have hδ_ne : δ ≠ 0 := fun h0 ↦ by
      rw [h0] at hQ
      have h0f : IsFaithfulPosFunctional (0 : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) := by
        simpa using hQ.isFaithfulPosFunctional
      exact (one_ne_zero : (1 : Matrix (Fin n) (Fin n) ℂ) ≠ 0) (h0f.2 1 (by simp))
    have hψ'_eq : (((δ ^ 2 : ℝ) : ℂ) • ψ) = (((δ ^ 2 : ℝ) : ℂ) • traceFunctional ρ) := by
      rw [hψ_eq, one_smul]
    have hψ'' : IsFaithfulPosFunctional (((δ ^ 2 : ℝ) : ℂ) • traceFunctional ρ) :=
      hψ'_eq ▸ hQ.isFaithfulPosFunctional
    have hdiv_id : (((ρ⁻¹).trace / ((δ ^ 2 : ℝ) : ℂ)) •
        (LinearMap.id : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)) =
        LinearMap.id := by
      have hQmm := hQ.mul_comp_comul_eq_id hQ.isFaithfulPosFunctional
      rw [comul_congr hψ'_eq hQ.isFaithfulPosFunctional hψ'',
        mul_comp_comul_smul_traceFunctional hψ''] at hQmm
      exact hQmm
    have hdiv : (ρ⁻¹).trace / ((δ ^ 2 : ℝ) : ℂ) = 1 := by
      simpa using congrFun (congrFun (LinearMap.congr_fun hdiv_id 1) ⟨0, NeZero.pos n⟩)
        ⟨0, NeZero.pos n⟩
    exact ⟨hδ_nn, hψ1, by rw [hcomul1, (div_eq_one_iff_eq (by simp [hδ_ne])).mp hdiv]⟩

end MatrixQuantumSets

end Papers.arxiv_2507_15534
