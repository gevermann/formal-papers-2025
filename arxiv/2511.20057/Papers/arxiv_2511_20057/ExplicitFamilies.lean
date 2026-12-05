module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Geertrui Van de Voorde, Ferdinando Zullo, "On the weight distribution of linear sets with
complementary weights and related constructions", arXiv:2511.20057 (v1),
https://arxiv.org/abs/2511.20057v1. Original paper copyright (c) 2025 Geertrui Van de Voorde,
Ferdinando Zullo, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_20057.WeightCriteria
public import PaperLib.FieldTheory.Finite.LinearizedKernel

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension

/-!
# Explicit Linear Sets of Complementary Type and Their Weight Distributions

Formalization of Section 4 (*"Explicit linear sets of complementary type and their weight
distributions"*) of `arxiv:2511.20057` (*"On the weight distribution of linear sets with
complementary weights and related constructions"* by Geertrui Van de Voorde and Ferdinando Zullo,
`arXiv:2511.20057v1`):

1. **Trace-paired families $S_f \times S_{\mathrm{Tr}}$
   (`Papers.arxiv_2511_20057.traceEndo`,
   `Papers.arxiv_2511_20057.linearSetWeight_offsetGraphSubmodule_traceEndo_le`,
   `Papers.arxiv_2511_20057.linearSetWeight_offsetGraphSubmodule_traceEndo_algebraMap`,
   `Papers.arxiv_2511_20057.linearSetWeight_offsetGraphSubmodule_traceEndo_le_one_of_bijective`,
   `Papers.arxiv_2511_20057.linearSetWeight_traceEndo_prod_ptSlash`,
   `Papers.arxiv_2511_20057.linearSetWeight_frobenius_traceEndo_prod_le`)**:
   general upper bound $\dim_F(\mathrm{Im}(f)) + 1$ outside $K$, exact kernel dimension on $K^*$,
   weight-$\le 1$ criterion from invertibility of $x \mapsto f(\alpha_0 x) - \alpha_1 x$, exact
   weight distribution $\{1, t - 2, t\}$ for $S_{\mathrm{Tr}} \times S_{\mathrm{Tr}}$ when
   $\mathrm{Tr}_{K/F}(A) \ne -2$, and weight bound $\{1, 2\}$ for $S_{x^q} \times S_{\mathrm{Tr}}$.
2. **Frobenius monomial and Lunardon--Polverino binomial self-products
   (`Papers.arxiv_2511_20057.linearSetWeight_frobeniusPow_self_prod`,
   `Papers.arxiv_2511_20057.linearSetWeight_frobeniusPow_self_prod_eq_one_of_norm_ne`,
   `Papers.arxiv_2511_20057.lpMap`,
   `Papers.arxiv_2511_20057.linearSetWeight_lpMap_self_prod`)**:
   weight distribution of $S_{x^{q^s}} \times S_{x^{q^s}}$ for $\gcd(s, t) = 1$ (including exact
   weight $1$ outside $K$ when $\mathrm{N}_{K/F}(B) \ne (-1)^t$), and weights $\le 3, \le 2, t$
   for the Lunardon--Polverino binomial $x^{q^s} + \delta x^{q^{s(t-1)}}$ when $t \ge 5$ and
   $\mathrm{N}_{K/F}(\delta)^2 \ne 1$.
3. **General self-product bound
   (`Papers.arxiv_2511_20057.linearSetWeight_offsetGraphSubmodule_self_prod_bounds`)**:
   weight bound $3 \dim_F(\mathrm{Im}(f))$ outside $K$, exact kernel formula on $K \setminus F$,
   and weight $t$ on $F^*$.
4. **Joint non-vacuity witnesses
   (`Papers.arxiv_2511_20057.tracextrace_nonvacuity`,
   `Papers.arxiv_2511_20057.powerqxpowerq_norm_ne_nonvacuity`,
   `Papers.arxiv_2511_20057.lpMap_self_prod_nonvacuity`)**:
   concrete finite-field towers inhabiting every hypothesis bundle of the constrained families.

## Main declarations

* `Papers.arxiv_2511_20057.traceEndo`
* `Papers.arxiv_2511_20057.linearSetWeight_offsetGraphSubmodule_traceEndo_le`
* `Papers.arxiv_2511_20057.linearSetWeight_offsetGraphSubmodule_traceEndo_algebraMap`
* `Papers.arxiv_2511_20057.linearSetWeight_offsetGraphSubmodule_traceEndo_le_one_of_bijective`
* `Papers.arxiv_2511_20057.linearSetWeight_traceEndo_prod_ptSlash`
* `Papers.arxiv_2511_20057.linearSetWeight_frobenius_traceEndo_prod_le`
* `Papers.arxiv_2511_20057.linearSetWeight_frobeniusPow_self_prod`
* `Papers.arxiv_2511_20057.linearSetWeight_frobeniusPow_self_prod_eq_one_of_norm_ne`
* `Papers.arxiv_2511_20057.lpMap`
* `Papers.arxiv_2511_20057.linearSetWeight_lpMap_self_prod`
* `Papers.arxiv_2511_20057.linearSetWeight_offsetGraphSubmodule_self_prod_bounds`
* `Papers.arxiv_2511_20057.tracextrace_nonvacuity`
* `Papers.arxiv_2511_20057.powerqxpowerq_norm_ne_nonvacuity`
* `Papers.arxiv_2511_20057.lpMap_self_prod_nonvacuity`

## Source correspondence

* `main.tex` (Section 4):
  * `\label{prop:tracewithf}` (lines 387–394):
    `Papers.arxiv_2511_20057.linearSetWeight_offsetGraphSubmodule_traceEndo_le`,
    `Papers.arxiv_2511_20057.linearSetWeight_offsetGraphSubmodule_traceEndo_algebraMap`.
  * `\label{lem:tracewithinvertible}` (lines 414–417):
    `Papers.arxiv_2511_20057.linearSetWeight_offsetGraphSubmodule_traceEndo_le_one_of_bijective`.
  * `\label{prop:tracextrace}` (lines 426–434):
    `Papers.arxiv_2511_20057.linearSetWeight_traceEndo_prod_ptSlash`.
  * `\label{lem:tracewithxq}` (lines 465–474):
    `Papers.arxiv_2511_20057.linearSetWeight_frobenius_traceEndo_prod_le`.
  * `\label{prop:powerqxpowerq}` (lines 506–511):
    `Papers.arxiv_2511_20057.linearSetWeight_frobeniusPow_self_prod`,
    `Papers.arxiv_2511_20057.linearSetWeight_frobeniusPow_self_prod_eq_one_of_norm_ne`.
  * `\label{prop:LPxLP}` (lines 527–537):
    `Papers.arxiv_2511_20057.lpMap`,
    `Papers.arxiv_2511_20057.linearSetWeight_lpMap_self_prod`.
  * `\label{prop:fxf}` (lines 556–565):
    `Papers.arxiv_2511_20057.linearSetWeight_offsetGraphSubmodule_self_prod_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_20057

open scoped LinearAlgebra.Projectivization
open Projectivization

/-! ### 1. Trace-Paired Families $S_f \times S_{\mathrm{Tr}}$ -/

section TraceEndo

variable (F K : Type*) [Field F] [Field K] [Algebra F K]

/-- The relative field trace $K \to_F F$ viewed as an $F$-linear endomorphism of $K$ via
`Algebra.linearMap F K`. -/
noncomputable def traceEndo : K →ₗ[F] K :=
  (Algebra.linearMap F K).comp (Algebra.trace F K)

/-- Definitional unfolding of `Papers.arxiv_2511_20057.traceEndo`. -/
theorem traceEndo_def :
    traceEndo F K = (Algebra.linearMap F K).comp (Algebra.trace F K) := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2511_20057.traceEndo`. -/
@[simp, grind =]
theorem traceEndo_apply (x : K) :
    traceEndo F K x = algebraMap F K (Algebra.trace F K x) := by
  rfl

end TraceEndo

section Helpers

private lemma notMem_range_inv {K E : Type*} [Field K] [Field E] [Algebra K E] {α : E}
    (hα : α ∉ Set.range (algebraMap K E)) :
    α⁻¹ ∉ Set.range (algebraMap K E) := by
  rintro ⟨c, hc⟩
  have hα0 : α ≠ 0 := fun h ↦ hα ⟨0, by rw [h, map_zero]⟩
  have hc0 : c ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hc
    exact hα0 (inv_eq_zero.mp hc.symm)
  exact hα ⟨c⁻¹, by rw [map_inv₀, hc, inv_inv]⟩

private lemma exists_quadratic_rel {K E : Type*} [Field K] [Field E] [Algebra K E]
    (hKE : Module.finrank K E = 2) {ξ : E} (hξ : ξ ∉ Set.range (algebraMap K E)) :
    ∃ A B : K, ξ ^ 2 = algebraMap K E A * ξ + algebraMap K E B := by
  have hquad : Algebra.IsQuadraticExtension K E := ⟨hKE⟩
  obtain ⟨A, B, h⟩ := Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul
    K E hξ (ξ ^ 2)
  exact ⟨A, B, by rw [h]; ring⟩

private lemma exists_inv_repr {K E : Type*} [Field K] [Field E] [Algebra K E]
    (hKE : Module.finrank K E = 2) {ξ : E} (hξ : ξ ∉ Set.range (algebraMap K E)) (α : E) :
    ∃ α₀ α₁ : K, α⁻¹ = algebraMap K E α₀ + algebraMap K E α₁ * ξ := by
  have hquad : Algebra.IsQuadraticExtension K E := ⟨hKE⟩
  obtain ⟨α₁, α₀, h⟩ := Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul
    K E hξ α⁻¹
  exact ⟨α₀, α₁, h⟩

private lemma coeff_one_ne_zero_of_inv_eq {K E : Type*} [Field K] [Field E] [Algebra K E]
    {ξ α : E} {α₀ α₁ : K} (hα : α ∉ Set.range (algebraMap K E))
    (hα_inv : α⁻¹ = algebraMap K E α₀ + algebraMap K E α₁ * ξ) :
    α₁ ≠ 0 := by
  intro h0
  rw [h0, map_zero, zero_mul, add_zero] at hα_inv
  exact notMem_range_inv hα ⟨α₀, hα_inv.symm⟩

private lemma quadratic_const_ne_zero {K E : Type*} [Field K] [Field E] [Algebra K E]
    {ξ : E} {A B : K} (hξ : ξ ∉ Set.range (algebraMap K E))
    (hξ_sq : ξ ^ 2 = algebraMap K E A * ξ + algebraMap K E B) :
    B ≠ 0 := by
  intro hB0
  rw [hB0, map_zero, add_zero, sq] at hξ_sq
  have hξ0 : ξ ≠ 0 := fun h ↦ hξ ⟨0, by rw [h, map_zero]⟩
  have hfac : ξ * (ξ - algebraMap K E A) = 0 := by linear_combination hξ_sq
  rcases mul_eq_zero.mp hfac with h | h
  · exact hξ0 h
  · exact hξ ⟨A, (sub_eq_zero.mp h).symm⟩

private lemma algebraMap_mem_range_iff {F K E : Type*} [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E] (a : K) :
    algebraMap K E a ∈ Set.range (algebraMap F E) ↔ a ∈ Set.range (algebraMap F K) := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, (algebraMap K E).injective (by rw [← IsScalarTower.algebraMap_apply F K E, hc])⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, IsScalarTower.algebraMap_apply F K E c⟩

private lemma finrank_span_singleton_le_one {F K : Type*} [Field F] [Field K] [Algebra F K]
    (x : K) :
    Module.finrank F (Submodule.span F {x}) ≤ 1 := by
  by_cases hx : x = 0
  · subst hx
    rw [Set.singleton_zero, Submodule.span_zero, finrank_bot]
    exact zero_le_one
  · rw [finrank_span_singleton hx]

private lemma finrank_ker_subtype_map {F K L : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup L] [Module F L] (S : Submodule F K) (φ : S →ₗ[F] L) :
    Module.finrank F (LinearMap.ker φ) = Module.finrank F ((LinearMap.ker φ).map S.subtype) :=
  (Submodule.equivMapOfInjective _ (Submodule.subtype_injective S) _).finrank_eq

private lemma pow_natCard_pow_add {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    (m : ℕ) (x y : K) :
    (x + y) ^ (Nat.card F ^ m) = x ^ (Nat.card F ^ m) + y ^ (Nat.card F ^ m) := by
  let _ := Fintype.ofFinite F
  have hf := map_add ((FiniteField.frobeniusAlgHom F K) ^ m) x y
  rwa [TauCeti.FiniteField.frobeniusAlgHom_pow_apply,
    TauCeti.FiniteField.frobeniusAlgHom_pow_apply,
    TauCeti.FiniteField.frobeniusAlgHom_pow_apply] at hf

private lemma pow_natCard_pow_smul {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    (m : ℕ) (c : F) (x : K) :
    (c • x) ^ (Nat.card F ^ m) = c • x ^ (Nat.card F ^ m) := by
  let _ := Fintype.ofFinite F
  have hf := map_smul ((FiniteField.frobeniusAlgHom F K) ^ m) c x
  rwa [TauCeti.FiniteField.frobeniusAlgHom_pow_apply,
    TauCeti.FiniteField.frobeniusAlgHom_pow_apply] at hf

private lemma frobeniusPowComb_one_apply {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] (s : ℕ) (x : K) :
    FiniteField.frobeniusPowComb F K s ![0, 1] x = x ^ (Nat.card F ^ s) := by
  rw [FiniteField.frobeniusPowComb_apply, Fin.sum_univ_two]
  simp

private lemma pow_natCard_pow_eq_self {F : Type*} [Field F] [Finite F] (s : ℕ) (c : F) :
    c ^ (Nat.card F ^ s) = c := by
  let _ := Fintype.ofFinite F
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ, pow_mul, ih, Nat.card_eq_fintype_card, FiniteField.pow_card]

private lemma norm_pow_natCard_pow {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] (s : ℕ) (x : K) :
    Algebra.norm F (x ^ (Nat.card F ^ s)) = Algebra.norm F x := by
  rw [map_pow, pow_natCard_pow_eq_self]

private lemma frobeniusPow_eq_self_iff_mem_range {F K : Type*} [Field F] [Finite F] [Field K]
    [Finite K] [Algebra F K] {s : ℕ} (hs : Nat.Coprime s (Module.finrank F K)) (x : K) :
    x ^ (Nat.card F ^ s) = x ↔ x ∈ Set.range (algebraMap F K) := by
  rw [← IntermediateField.mem_frobeniusPow (K := F) (L := K) (d := s),
    IntermediateField.frobeniusPow_eq_gcd, hs.gcd_eq_one, IntermediateField.frobeniusPow_one,
    IntermediateField.mem_bot]

private lemma norm_neg_one_pow {F K : Type*} [Field F] [Field K] [Algebra F K] :
    Algebra.norm F (-1 : K) = (-1 : F) ^ Module.finrank F K := by
  have h1 : (-1 : K) = algebraMap F K (-1 : F) := by simp
  rw [h1, Algebra.norm_algebraMap]

private lemma offsetWeightMap_traceEndo_apply {F K : Type*} [Field F] [Field K] [Algebra F K]
    (f : K →ₗ[F] K) (A B α₀ α₁ y : K) :
    offsetWeightMap f (traceEndo F K) A B 1 0 α₀ α₁ y =
      (f (α₀ * y) - α₁ * y) - Algebra.trace F K y • ((α₀ + α₁ * A) - f (α₁ * B)) := by
  rw [offsetWeightMap_same]
  have h1 : α₁ * B * traceEndo F K y = Algebra.trace F K y • (α₁ * B) := by
    rw [traceEndo_apply, Algebra.smul_def, mul_comm]
  have h2 : (α₀ + α₁ * A) * traceEndo F K y = Algebra.trace F K y • (α₀ + α₁ * A) := by
    rw [traceEndo_apply, Algebra.smul_def, mul_comm]
  rw [h1, h2, map_add, map_smul, smul_sub]
  ring

private lemma linearSetWeight_offsetGraphSubmodule_prod_algebraMap {F K E : Type*}
    [Field F] [Field K] [Field E] [Algebra F K] [Algebra K E] [Algebra F E]
    [IsScalarTower F K E] (hKE : Module.finrank K E = 2) {ξ : E}
    (hξ : ξ ∉ Set.range (algebraMap K E)) (f g : K →ₗ[F] K) {a : K} (ha : a ≠ 0) :
    linearSetWeight E ((offsetGraphSubmodule f ξ).prod (offsetGraphSubmodule g ξ))
        (ptSlash (algebraMap K E a)) =
      Module.finrank F
        (LinearMap.ker (f.comp (LinearMap.mulLeft F a⁻¹) -
          (LinearMap.mulLeft F a⁻¹).comp g)) := by
  have hα0 : algebraMap K E a ≠ 0 := (map_ne_zero (algebraMap K E)).mpr ha
  obtain ⟨A, B, hξ_sq⟩ := exists_quadratic_rel hKE hξ
  have hα_inv : (algebraMap K E a)⁻¹ = algebraMap K E a⁻¹ + algebraMap K E 0 * ξ := by
    simp [map_inv₀]
  rw [linearSetWeight_offsetGraphSubmodule_self_prod_ptSlash hξ hα0 f g hξ_sq hα_inv]
  have hker : LinearMap.ker (offsetWeightMap f g A B 1 0 a⁻¹ 0) =
      LinearMap.ker (f.comp (LinearMap.mulLeft F a⁻¹) - (LinearMap.mulLeft F a⁻¹).comp g) := by
    ext x
    simp
  rw [hker]

private lemma linearSetWeight_offsetGraphSubmodule_self_prod_base {F K E : Type*}
    [Field F] [Field K] [Field E] [Algebra F K] [Algebra K E] [Algebra F E]
    [IsScalarTower F K E] (hKE : Module.finrank K E = 2) {ξ : E}
    (hξ : ξ ∉ Set.range (algebraMap K E)) (f : K →ₗ[F] K) {c : F} (hc : c ≠ 0) :
    linearSetWeight E ((offsetGraphSubmodule f ξ).prod (offsetGraphSubmodule f ξ))
        (ptSlash (algebraMap F E c)) =
      Module.finrank F K := by
  have ha0 : algebraMap F K c ≠ 0 := (map_ne_zero (algebraMap F K)).mpr hc
  rw [IsScalarTower.algebraMap_apply F K E c,
    linearSetWeight_offsetGraphSubmodule_prod_algebraMap hKE hξ f f ha0]
  have hker_top :
      LinearMap.ker (f.comp (LinearMap.mulLeft F (algebraMap F K c)⁻¹) -
        (LinearMap.mulLeft F (algebraMap F K c)⁻¹).comp f) = ⊤ := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, Submodule.mem_top, iff_true]
    rw [← map_inv₀ (algebraMap F K), ← Algebra.smul_def, map_smul, Algebra.smul_def, sub_self]
  rw [hker_top, finrank_top]

end Helpers

section TraceWithF

variable {F K E : Type*} [Field F] [Field K] [Field E]
  [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]

/-- Bound on point weights outside $K$ for the trace-paired linear set
$L_{S_{f,\xi} \times S_{\mathrm{Tr},\xi}}$: if $\alpha \notin K$, then
$w(\langle(1, \alpha)\rangle) \le \dim_F(\mathrm{Im}(f)) + 1$. -/
theorem linearSetWeight_offsetGraphSubmodule_traceEndo_le [Finite E]
    (hKE : Module.finrank K E = 2) {ξ : E} (hξ : ξ ∉ Set.range (algebraMap K E))
    (f : K →ₗ[F] K) {α : E} (hα : α ∉ Set.range (algebraMap K E)) :
    linearSetWeight E
        ((offsetGraphSubmodule f ξ).prod (offsetGraphSubmodule (traceEndo F K) ξ))
        (ptSlash α) ≤
      Module.finrank F (LinearMap.range f) + 1 := by
  have hfinK : Finite K := Finite.of_injective _ (algebraMap K E).injective
  have hfdFK : FiniteDimensional F K := Module.Finite.of_finite
  have hα0 : α ≠ 0 := fun h ↦ hα ⟨0, by rw [h, map_zero]⟩
  obtain ⟨A, B, hξ_sq⟩ := exists_quadratic_rel hKE hξ
  obtain ⟨α₀, α₁, hα_inv⟩ := exists_inv_repr hKE hξ α
  have hα₁0 : α₁ ≠ 0 := coeff_one_ne_zero_of_inv_eq hα hα_inv
  rw [linearSetWeight_offsetGraphSubmodule_self_prod_ptSlash hξ hα0 f (traceEndo F K) hξ_sq
    hα_inv]
  let G := offsetWeightMap f (traceEndo F K) A B 1 0 α₀ α₁
  let ε : K := f (α₁ * B) - (α₀ + α₁ * A)
  let U : Submodule F K := LinearMap.range f ⊔ Submodule.span F {ε}
  have hU_fin : Module.Finite F U := Module.Finite.of_finite
  have hmap_le : (LinearMap.ker G).map (LinearMap.mulLeft F α₁) ≤ U := by
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hy
    change G y = 0 at hy
    rw [offsetWeightMap_traceEndo_apply] at hy
    have hEq : α₁ * y = f (α₀ * y) + Algebra.trace F K y • ε := by
      dsimp only [ε]
      rw [show f (α₁ * B) - (α₀ + α₁ * A) = -(α₀ + α₁ * A - f (α₁ * B)) by ring, smul_neg]
      linear_combination -hy
    change α₁ * y ∈ U
    rw [hEq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨α₀ * y, rfl⟩)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  have hker_eq : Module.finrank F (LinearMap.ker G) =
      Module.finrank F ((LinearMap.ker G).map (LinearMap.mulLeft F α₁)) :=
    (Submodule.equivMapOfInjective (LinearMap.mulLeft F α₁)
      (fun x y h ↦ mul_left_cancel₀ hα₁0 h) _).finrank_eq
  have hle_U : Module.finrank F (LinearMap.ker G) ≤
      Module.finrank F ↥(LinearMap.range f ⊔ Submodule.span F {ε}) :=
    hker_eq ▸ Submodule.finrank_mono hmap_le
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f)
    (Submodule.span F {ε})
  have hspan_le : Module.finrank F (Submodule.span F {ε}) ≤ 1 := finrank_span_singleton_le_one ε
  change Module.finrank F (LinearMap.ker G) ≤ Module.finrank F (LinearMap.range f) + 1
  omega

/-- Exact weight formula on $K^*$ for the trace-paired linear set
$L_{S_{f,\xi} \times S_{\mathrm{Tr},\xi}}$. -/
theorem linearSetWeight_offsetGraphSubmodule_traceEndo_algebraMap
    (hKE : Module.finrank K E = 2) {ξ : E} (hξ : ξ ∉ Set.range (algebraMap K E))
    (f : K →ₗ[F] K) {a : K} (ha : a ≠ 0) :
    linearSetWeight E
        ((offsetGraphSubmodule f ξ).prod (offsetGraphSubmodule (traceEndo F K) ξ))
        (ptSlash (algebraMap K E a)) =
      Module.finrank F
        (LinearMap.ker (f.comp (LinearMap.mulLeft F a⁻¹) -
          (LinearMap.mulLeft F a⁻¹).comp (traceEndo F K))) :=
  linearSetWeight_offsetGraphSubmodule_prod_algebraMap hKE hξ f (traceEndo F K) ha

/-- Invertibility criterion for weight at most one in $L_{S_{f,\xi} \times S_{\mathrm{Tr},\xi}}$:
if $x \mapsto f(\alpha_0 x) - \alpha_1 x$ is bijective, then
$w(\langle(1,\alpha)\rangle) \le 1$. -/
theorem linearSetWeight_offsetGraphSubmodule_traceEndo_le_one_of_bijective
    (hKE : Module.finrank K E = 2) {ξ : E} (hξ : ξ ∉ Set.range (algebraMap K E))
    (f : K →ₗ[F] K) {α : E} (hα : α ≠ 0) {α₀ α₁ : K}
    (hα_inv : α⁻¹ = algebraMap K E α₀ + algebraMap K E α₁ * ξ)
    (hψ : Function.Bijective (f.comp (LinearMap.mulLeft F α₀) - LinearMap.mulLeft F α₁)) :
    linearSetWeight E
        ((offsetGraphSubmodule f ξ).prod (offsetGraphSubmodule (traceEndo F K) ξ))
        (ptSlash α) ≤ 1 := by
  obtain ⟨A, B, hξ_sq⟩ := exists_quadratic_rel hKE hξ
  rw [linearSetWeight_offsetGraphSubmodule_self_prod_ptSlash hξ hα f (traceEndo F K) hξ_sq
    hα_inv]
  let G := offsetWeightMap f (traceEndo F K) A B 1 0 α₀ α₁
  let ψ := f.comp (LinearMap.mulLeft F α₀) - LinearMap.mulLeft F α₁
  let γ : K := (α₀ + α₁ * A) - f (α₁ * B)
  have hmap_le : (LinearMap.ker G).map ψ ≤ Submodule.span F {γ} := by
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hy
    change G y = 0 at hy
    rw [offsetWeightMap_traceEndo_apply] at hy
    have hEq : ψ y = Algebra.trace F K y • γ := by
      change f (α₀ * y) - α₁ * y = Algebra.trace F K y • ((α₀ + α₁ * A) - f (α₁ * B))
      linear_combination hy
    rw [hEq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hker_eq : Module.finrank F (LinearMap.ker G) =
      Module.finrank F ((LinearMap.ker G).map ψ) :=
    (Submodule.equivMapOfInjective ψ hψ.injective _).finrank_eq
  change Module.finrank F (LinearMap.ker G) ≤ 1
  rw [hker_eq]
  exact (Submodule.finrank_mono hmap_le).trans (finrank_span_singleton_le_one γ)

/-- Weight distribution of $L_{S_{\mathrm{Tr},\xi} \times S_{\mathrm{Tr},\xi}}$ whenever
$\mathrm{Tr}_{K/F}(A) \ne -2$ for $\xi^2 = A\xi + B$: every point $\langle(1, \alpha)\rangle$
in the linear set has weight $1$ if $\alpha \notin K$, $t - 2$ if $\alpha \in K \setminus F$, and
$t$ if $\alpha \in F^*$ (generalizing the source statement by omitting the unnecessary odd-$q$
hypothesis, as $\mathrm{Tr}_{K/F}(A) \ne -2$ already suffices in characteristic $2$ too). -/
theorem linearSetWeight_traceEndo_prod_ptSlash [Finite E]
    (hKE : Module.finrank K E = 2) {ξ : E} (hξ : ξ ∉ Set.range (algebraMap K E))
    {A B : K} (hξ_sq : ξ ^ 2 = algebraMap K E A * ξ + algebraMap K E B)
    (hTrA : Algebra.trace F K A ≠ -2) {α : E} (hα : α ≠ 0)
    (hα_mem : ptSlash α ∈
      linearSet E
        ((offsetGraphSubmodule (traceEndo F K) ξ).prod
          (offsetGraphSubmodule (traceEndo F K) ξ))) :
    (α ∉ Set.range (algebraMap K E) →
      linearSetWeight E
        ((offsetGraphSubmodule (traceEndo F K) ξ).prod
          (offsetGraphSubmodule (traceEndo F K) ξ))
        (ptSlash α) = 1) ∧
    (∀ a : K, a ∉ Set.range (algebraMap F K) → α = algebraMap K E a →
      linearSetWeight E
        ((offsetGraphSubmodule (traceEndo F K) ξ).prod
          (offsetGraphSubmodule (traceEndo F K) ξ))
        (ptSlash α) = Module.finrank F K - 2) ∧
    (∀ c : F, c ≠ 0 → α = algebraMap F E c →
      linearSetWeight E
        ((offsetGraphSubmodule (traceEndo F K) ξ).prod
          (offsetGraphSubmodule (traceEndo F K) ξ))
        (ptSlash α) = Module.finrank F K) := by
  have hfinK : Finite K := Finite.of_injective _ (algebraMap K E).injective
  have hfdFK : FiniteDimensional F K := Module.Finite.of_finite
  let S := offsetGraphSubmodule (traceEndo F K) ξ
  let U := S.prod S
  have hU_fin : Module.Finite F U := Module.Finite.of_finite
  refine ⟨?_, ?_, ?_⟩
  · intro hα_notMem
    have hpos : 0 < linearSetWeight E U (ptSlash α) :=
      (linearSetWeight_pos_iff_mem_linearSet U (ptSlash α)).mpr hα_mem
    have hrange_eq : LinearMap.range (traceEndo F K) = LinearMap.range (Algebra.linearMap F K) := by
      ext y
      simp only [LinearMap.mem_range, traceEndo_apply, Algebra.linearMap_apply]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨Algebra.trace F K x, hx⟩, fun ⟨c, hc⟩ ↦
        let ⟨x, hx⟩ := FiniteField.trace_surjective (K := F) (L := K) c; ⟨x, hx ▸ hc⟩⟩
    have hrange_dim : Module.finrank F (LinearMap.range (traceEndo F K)) = 1 := by
      rw [hrange_eq, LinearMap.finrank_range_of_inj (algebraMap F K).injective, Module.finrank_self]
    have hle2 : linearSetWeight E U (ptSlash α) ≤ 2 := by
      have hle := linearSetWeight_offsetGraphSubmodule_traceEndo_le hKE hξ (traceEndo F K) hα_notMem
      change linearSetWeight E U (ptSlash α) ≤
        Module.finrank F (LinearMap.range (traceEndo F K)) + 1 at hle
      omega
    by_contra hne1
    have hwt2 : linearSetWeight E U (ptSlash α) = 2 := by
      change linearSetWeight E U (ptSlash α) ≠ 1 at hne1; omega
    obtain ⟨α₀, α₁, hα_inv⟩ := exists_inv_repr hKE hξ α
    have hα₁0 : α₁ ≠ 0 := coeff_one_ne_zero_of_inv_eq hα_notMem hα_inv
    rw [linearSetWeight_offsetGraphSubmodule_self_prod_ptSlash hξ hα (traceEndo F K) (traceEndo F K)
      hξ_sq hα_inv] at hwt2
    let G := offsetWeightMap (traceEndo F K) (traceEndo F K) A B 1 0 α₀ α₁
    change Module.finrank F (LinearMap.ker G) = 2 at hwt2
    have hG_eval : ∀ x : K, G x =
        algebraMap F K (Algebra.trace F K (α₀ * x)) +
          Algebra.trace F K x • traceEndo F K (α₁ * B) -
          Algebra.trace F K x • (α₀ + α₁ * A) - α₁ * x := fun x ↦ by
      change offsetWeightMap (traceEndo F K) (traceEndo F K) A B 1 0 α₀ α₁ x = _
      rw [offsetWeightMap_traceEndo_apply, traceEndo_apply, traceEndo_apply, smul_sub]; ring
    let φ : LinearMap.ker G →ₗ[F] F := (Algebra.trace F K).comp (LinearMap.ker G).subtype
    have hkerφ_le : (LinearMap.ker φ).map (LinearMap.ker G).subtype ≤
        Submodule.span F {α₁⁻¹} := by
      rintro _ ⟨⟨x, hxG⟩, hxφ, rfl⟩
      have htr0 : Algebra.trace F K x = 0 := LinearMap.mem_ker.mp hxφ
      have hGx0 : G x = 0 := LinearMap.mem_ker.mp hxG
      rw [hG_eval, htr0, zero_smul, zero_smul, add_zero, sub_zero] at hGx0
      have hx_eq : x = Algebra.trace F K (α₀ * x) • α₁⁻¹ := by
        apply mul_left_cancel₀ hα₁0
        rw [Algebra.smul_def, mul_left_comm, mul_inv_cancel₀ hα₁0, mul_one]
        linear_combination -hGx0
      change x ∈ Submodule.span F {α₁⁻¹}
      rw [hx_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hkerφ_fin : Module.Finite F (LinearMap.ker φ) := Module.Finite.of_finite
    have hkerφ_le1 : Module.finrank F (LinearMap.ker φ) ≤ 1 := by
      rw [finrank_ker_subtype_map]
      exact (Submodule.finrank_mono hkerφ_le).trans (finrank_span_singleton_le_one α₁⁻¹)
    have hrangeφ_le1 : Module.finrank F (LinearMap.range φ) ≤ 1 := by
      simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hwt2] at hrn
    have hkerφ_eq1 : Module.finrank F (LinearMap.ker φ) = 1 := by omega
    have hrangeφ_eq1 : Module.finrank F (LinearMap.range φ) = 1 := by omega
    have hker_eq_span : (LinearMap.ker φ).map (LinearMap.ker G).subtype =
        Submodule.span F {α₁⁻¹} := by
      refine Submodule.eq_of_le_of_finrank_eq hkerφ_le ?_
      rw [← finrank_ker_subtype_map, hkerφ_eq1, finrank_span_singleton (inv_ne_zero hα₁0)]
    obtain ⟨⟨z, hzG⟩, hzφ, hz_eq⟩ : α₁⁻¹ ∈ (LinearMap.ker φ).map (LinearMap.ker G).subtype :=
      hker_eq_span ▸ Submodule.subset_span rfl
    change z = α₁⁻¹ at hz_eq; subst hz_eq
    have hG_αinv : G α₁⁻¹ = 0 := LinearMap.mem_ker.mp hzG
    have hTr_αinv : Algebra.trace F K α₁⁻¹ = 0 := LinearMap.mem_ker.mp hzφ
    have hTr_ratio : Algebra.trace F K (α₀ * α₁⁻¹) = 1 := by
      rw [hG_eval, hTr_αinv, zero_smul, zero_smul, add_zero, sub_zero,
        mul_inv_cancel₀ hα₁0, ← map_one (algebraMap F K), ← map_sub] at hG_αinv
      exact sub_eq_zero.mp ((algebraMap F K).injective (hG_αinv.trans (map_zero _).symm))
    have hrangeφ_top : LinearMap.range φ = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hrangeφ_eq1, Module.finrank_self])
    obtain ⟨⟨x₁, hx₁G⟩, hx₁φ⟩ : ∃ x : LinearMap.ker G, φ x = 1 :=
      LinearMap.mem_range.mp (hrangeφ_top ▸ Submodule.mem_top)
    have hTr_x₁ : Algebra.trace F K x₁ = 1 := hx₁φ
    have hGx₁ : G x₁ = 0 := LinearMap.mem_ker.mp hx₁G
    rw [hG_eval, hTr_x₁, one_smul, one_smul] at hGx₁
    let μ : F := Algebra.trace F K (α₀ * x₁) + Algebra.trace F K (α₁ * B)
    have hmul_x₁ : α₁ * x₁ = algebraMap F K μ - (α₀ + α₁ * A) := by
      rw [traceEndo_apply] at hGx₁
      dsimp only [μ]; rw [map_add]; linear_combination -hGx₁
    have hx₁_eq : x₁ = μ • α₁⁻¹ - α₀ * α₁⁻¹ - A := by
      apply mul_left_cancel₀ hα₁0
      rw [hmul_x₁, mul_sub, mul_sub, Algebra.smul_def, mul_left_comm, mul_inv_cancel₀ hα₁0,
        mul_one, mul_left_comm α₁, mul_inv_cancel₀ hα₁0, mul_one]; ring
    have hTr_contra : (1 : F) = -1 - Algebra.trace F K A := by
      calc (1 : F) = Algebra.trace F K x₁ := hTr_x₁.symm
        _ = Algebra.trace F K (μ • α₁⁻¹ - α₀ * α₁⁻¹ - A) := by rw [hx₁_eq]
        _ = -1 - Algebra.trace F K A := by
            simp only [map_sub, map_smul, smul_eq_mul, hTr_αinv, hTr_ratio, mul_zero, zero_sub]
    exact hTrA (by linear_combination hTr_contra)
  · intro a ha_notMem hα_eq
    have ha0 : a ≠ 0 := fun h ↦ ha_notMem ⟨0, by rw [h, map_zero]⟩
    subst hα_eq
    rw [linearSetWeight_offsetGraphSubmodule_traceEndo_algebraMap hKE hξ (traceEndo F K) ha0]
    let H := (traceEndo F K).comp (LinearMap.mulLeft F a⁻¹) -
      (LinearMap.mulLeft F a⁻¹).comp (traceEndo F K)
    let H₁ := LinearMap.ker (Algebra.trace F K)
    let H₂ := LinearMap.ker ((Algebra.trace F K).comp (LinearMap.mulLeft F a⁻¹))
    have hainv_notMem : a⁻¹ ∉ Set.range (algebraMap F K) := notMem_range_inv ha_notMem
    have hker_eq : LinearMap.ker H = H₁ ⊓ H₂ := by
      ext β
      simp only [LinearMap.mem_ker, Submodule.mem_inf, H, H₁, H₂, LinearMap.sub_apply,
        LinearMap.comp_apply, LinearMap.mulLeft_apply, traceEndo_apply, sub_eq_zero]
      constructor
      · intro heq
        by_cases htrβ : Algebra.trace F K β = 0
        · refine ⟨htrβ, ?_⟩
          rw [htrβ, map_zero, mul_zero] at heq
          exact (algebraMap F K).injective (heq.trans (map_zero _).symm)
        · exfalso
          refine hainv_notMem ⟨Algebra.trace F K (a⁻¹ * β) * (Algebra.trace F K β)⁻¹, ?_⟩
          have hnz : algebraMap F K (Algebra.trace F K β) ≠ 0 :=
            (map_ne_zero (algebraMap F K)).mpr htrβ
          rw [map_mul, map_inv₀]
          apply mul_right_cancel₀ hnz
          rw [mul_assoc, inv_mul_cancel₀ hnz, mul_one, heq]
      · rintro ⟨h1, h2⟩; rw [h1, h2, map_zero, mul_zero]
    have hH₁_dim : Module.finrank F H₁ = Module.finrank F K - 1 := FiniteField.finrank_ker_trace
    have hH₂_dim : Module.finrank F H₂ = Module.finrank F K - 1 := by
      have hmap : H₂.map (LinearMap.mulLeft F a⁻¹) = H₁ := by
        change (H₁.comap (LinearMap.mulLeft F a⁻¹)).map (LinearMap.mulLeft F a⁻¹) = H₁
        rw [Submodule.map_comap_eq_of_surjective]
        exact fun y ↦ ⟨a * y, by rw [LinearMap.mulLeft_apply, ← mul_assoc, inv_mul_cancel₀ ha0,
          one_mul]⟩
      exact (Submodule.equivMapOfInjective _
        (fun x y h ↦ mul_left_cancel₀ (inv_ne_zero ha0) h) H₂).finrank_eq.trans (hmap ▸ hH₁_dim)
    have hne : H₁ ≠ H₂ := by
      intro heq
      obtain ⟨x₀, hx₀⟩ := FiniteField.trace_surjective (K := F) (L := K) 1
      let c : F := Algebra.trace F K (a⁻¹ * x₀)
      have hall : ∀ x : K, Algebra.trace F K ((a⁻¹ - algebraMap F K c) * x) = 0 := by
        intro x
        have hx_mem : x - Algebra.trace F K x • x₀ ∈ H₁ := by
          rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hx₀, mul_one, sub_self]
        rw [heq] at hx_mem
        change Algebra.trace F K (a⁻¹ * (x - Algebra.trace F K x • x₀)) = 0 at hx_mem
        have hmul1 : a⁻¹ * (x - Algebra.trace F K x • x₀) =
            a⁻¹ * x - Algebra.trace F K x • (a⁻¹ * x₀) := by
          rw [mul_sub, Algebra.smul_def, Algebra.smul_def]; ring
        have hmul2 : (a⁻¹ - algebraMap F K c) * x = a⁻¹ * x - c • x := by
          rw [sub_mul, Algebra.smul_def]
        rw [hmul1, map_sub, map_smul, smul_eq_mul] at hx_mem
        rw [hmul2, map_sub, map_smul, smul_eq_mul]
        dsimp only [c] at *; linear_combination hx_mem
      have hne0 : a⁻¹ - algebraMap F K c ≠ 0 := fun h ↦
        hainv_notMem ⟨c, (sub_eq_zero.mp h).symm⟩
      obtain ⟨y, hy⟩ := FiniteField.trace_surjective (K := F) (L := K) 1
      have h0 := hall ((a⁻¹ - algebraMap F K c)⁻¹ * y)
      rw [← mul_assoc, mul_inv_cancel₀ hne0, one_mul, hy] at h0
      exact one_ne_zero h0
    have hdim_ge2 : 2 ≤ Module.finrank F K := by
      by_contra! hlt
      have hdim1 : Module.finrank F K = 1 := by
        have hpos := Module.finrank_pos (R := F) (M := K); omega
      have htop : LinearMap.range (Algebra.linearMap F K) = ⊤ := Submodule.eq_top_of_finrank_eq
        (by rw [LinearMap.finrank_range_of_inj (algebraMap F K).injective, Module.finrank_self,
          hdim1])
      obtain ⟨c, hc⟩ := LinearMap.mem_range.mp (htop ▸ Submodule.mem_top :
        a ∈ LinearMap.range (Algebra.linearMap F K))
      exact ha_notMem ⟨c, hc⟩
    have hlt_sup : H₁ < H₁ ⊔ H₂ := lt_of_le_of_ne le_sup_left fun heq_sup ↦
      hne (Submodule.eq_of_le_of_finrank_eq (le_sup_right.trans heq_sup.symm.le)
        (hH₂_dim.trans hH₁_dim.symm)).symm
    have hsup_dim : Module.finrank F ↥(H₁ ⊔ H₂) = Module.finrank F K := by
      have hlt_dim := Submodule.finrank_lt_finrank_of_lt hlt_sup
      have hle_dim : Module.finrank F ↥(H₁ ⊔ H₂) ≤ Module.finrank F K := Submodule.finrank_le _
      omega
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq H₁ H₂
    rw [hker_eq]; omega
  · intro c hc0 hα_eq
    subst hα_eq
    exact linearSetWeight_offsetGraphSubmodule_self_prod_base hKE hξ (traceEndo F K) hc0

/-- Weight bounds for $L_{S_{x^q,\xi} \times S_{\mathrm{Tr},\xi}}$: for $\alpha \ne 0$,
$w(\langle(1,\alpha)\rangle) \le 1$ if $\alpha \in K^*$, and $w(\langle(1,\alpha)\rangle) \le 2$
in general. -/
theorem linearSetWeight_frobenius_traceEndo_prod_le [Finite F] [Finite E]
    (hKE : Module.finrank K E = 2) {ξ : E} (hξ : ξ ∉ Set.range (algebraMap K E))
    {α : E} (hα : α ≠ 0) :
    (α ∈ Set.range (algebraMap K E) →
      linearSetWeight E
          ((offsetGraphSubmodule (FiniteField.frobeniusPowComb F K 1 ![0, 1]) ξ).prod
            (offsetGraphSubmodule (traceEndo F K) ξ))
          (ptSlash α) ≤ 1) ∧
    linearSetWeight E
        ((offsetGraphSubmodule (FiniteField.frobeniusPowComb F K 1 ![0, 1]) ξ).prod
          (offsetGraphSubmodule (traceEndo F K) ξ))
        (ptSlash α) ≤ 2 := by
  have hfinK : Finite K := Finite.of_injective _ (algebraMap K E).injective
  have hfdFK : FiniteDimensional F K := Module.Finite.of_finite
  let frobMap := FiniteField.frobeniusPowComb F K 1 ![0, 1]
  have hfrob_inj : Function.Injective frobMap := (injective_iff_map_eq_zero frobMap).mpr
    fun x hx ↦ eq_zero_of_pow_eq_zero (by rwa [frobeniusPowComb_one_apply] at hx)
  have hpart1 : α ∈ Set.range (algebraMap K E) →
      linearSetWeight E
          ((offsetGraphSubmodule frobMap ξ).prod (offsetGraphSubmodule (traceEndo F K) ξ))
          (ptSlash α) ≤ 1 := by
    rintro ⟨a, rfl⟩
    have ha0 : a ≠ 0 := fun h ↦ hα (by rw [h, map_zero])
    rw [linearSetWeight_offsetGraphSubmodule_traceEndo_algebraMap hKE hξ frobMap ha0]
    let H := frobMap.comp (LinearMap.mulLeft F a⁻¹) -
      (LinearMap.mulLeft F a⁻¹).comp (traceEndo F K)
    let γ : K := a ^ Nat.card F * a⁻¹
    have hmap_le : (LinearMap.ker H).map frobMap ≤ Submodule.span F {γ} := by
      rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hx
      have hx' : frobMap (a⁻¹ * x) = a⁻¹ * traceEndo F K x := by simpa [H] using sub_eq_zero.mp hx
      rw [frobeniusPowComb_one_apply, pow_one, mul_pow, inv_pow, traceEndo_apply] at hx'
      have hx_pow : frobMap x = Algebra.trace F K x • γ := by
        rw [frobeniusPowComb_one_apply, pow_one]
        have hmul := congrArg (a ^ Nat.card F * ·) hx'
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha0), one_mul] at hmul
        rw [hmul, Algebra.smul_def, mul_comm (algebraMap F K _)]; dsimp only [γ]; ring
      rw [hx_pow]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hker_eq : Module.finrank F (LinearMap.ker H) =
        Module.finrank F ((LinearMap.ker H).map frobMap) :=
      (Submodule.equivMapOfInjective frobMap hfrob_inj _).finrank_eq
    change Module.finrank F (LinearMap.ker H) ≤ 1
    rw [hker_eq]
    exact (Submodule.finrank_mono hmap_le).trans (finrank_span_singleton_le_one γ)
  refine ⟨hpart1, ?_⟩
  by_cases hα_mem : α ∈ Set.range (algebraMap K E)
  · exact (hpart1 hα_mem).trans (by omega)
  · obtain ⟨A, B, hξ_sq⟩ := exists_quadratic_rel hKE hξ
    obtain ⟨α₀, α₁, hα_inv⟩ := exists_inv_repr hKE hξ α
    have hα₁0 : α₁ ≠ 0 := coeff_one_ne_zero_of_inv_eq hα_mem hα_inv
    let ψ : K →ₗ[F] K := frobMap.comp (LinearMap.mulLeft F α₀) - LinearMap.mulLeft F α₁
    by_cases hα₀0 : α₀ = 0
    · have hψ_bij : Function.Bijective ψ := by
        rw [show ψ = LinearMap.mulLeft F (-α₁) by ext x; simp [ψ, hα₀0, neg_mul]]
        exact ⟨fun x y h ↦ mul_left_cancel₀ (neg_ne_zero.mpr hα₁0) h,
          fun y ↦ ⟨(-α₁)⁻¹ * y, by rw [LinearMap.mulLeft_apply,
            mul_inv_cancel_left₀ (neg_ne_zero.mpr hα₁0)]⟩⟩
      exact (linearSetWeight_offsetGraphSubmodule_traceEndo_le_one_of_bijective hKE hξ frobMap hα
        hα_inv hψ_bij).trans (by omega)
    · rw [linearSetWeight_offsetGraphSubmodule_self_prod_ptSlash hξ hα frobMap (traceEndo F K)
        hξ_sq hα_inv]
      let G := offsetWeightMap frobMap (traceEndo F K) A B 1 0 α₀ α₁
      let γ : K := (α₀ + α₁ * A) - frobMap (α₁ * B)
      have hmap_le : (LinearMap.ker G).map ψ ≤ Submodule.span F {γ} := by
        rintro _ ⟨y, hy, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker] at hy
        change G y = 0 at hy
        rw [offsetWeightMap_traceEndo_apply] at hy
        have hEq : ψ y = Algebra.trace F K y • γ := by
          change frobMap (α₀ * y) - α₁ * y =
            Algebra.trace F K y • ((α₀ + α₁ * A) - frobMap (α₁ * B))
          linear_combination hy
        rw [hEq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have hψ_eq : ψ = FiniteField.frobeniusPowComb F K 1 ![-α₁, α₀ ^ Nat.card F] := by
        ext x
        dsimp only [ψ]
        rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          LinearMap.mulLeft_apply, frobeniusPowComb_one_apply, FiniteField.frobeniusPowComb_apply,
          Fin.sum_univ_two]
        simp only [Fin.val_zero, mul_zero, pow_zero, pow_one, Fin.val_one, mul_one,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [mul_pow]; ring
      have hψ_ker_le : Module.finrank F (LinearMap.ker ψ) ≤ 1 := by
        rw [hψ_eq]
        exact FiniteField.finrank_ker_frobeniusPowComb_le (Nat.coprime_one_left _)
          (by simp [pow_ne_zero _ hα₀0])
      let ψr : LinearMap.ker G →ₗ[F] K := ψ.comp (LinearMap.ker G).subtype
      have hker_dim : Module.finrank F (LinearMap.ker ψr) ≤ Module.finrank F (LinearMap.ker ψ) := by
        rw [finrank_ker_subtype_map]
        exact Submodule.finrank_mono (by rintro _ ⟨⟨x, _⟩, hx, rfl⟩; exact hx)
      have hrange_sub : LinearMap.range ψr = (LinearMap.ker G).map ψ := by
        ext z; simp [ψr, LinearMap.mem_range, Submodule.mem_map]
      have hrange_dim : Module.finrank F (LinearMap.range ψr) ≤ 1 :=
        hrange_sub ▸ (Submodule.finrank_mono hmap_le).trans (finrank_span_singleton_le_one γ)
      have hrn := LinearMap.finrank_range_add_finrank_ker ψr
      change Module.finrank F (LinearMap.ker G) ≤ 2
      omega

end TraceWithF

/-! ### 2. Frobenius Monomial and Lunardon--Polverino Binomial Self-Products -/

section FrobeniusAndLPSelfProd

variable {F K E : Type*} [Field F] [Field K] [Field E]
  [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]

private lemma frobeniusPow_offsetWeight_eq [Finite F]
    (s : ℕ) (A B α₀ α₁ : K) :
    offsetWeightMap (FiniteField.frobeniusPowComb F K s ![0, 1])
        (FiniteField.frobeniusPowComb F K s ![0, 1]) A B 1 0 α₀ α₁ =
      FiniteField.frobeniusPowComb F K s
        ![-α₁, α₀ ^ (Nat.card F ^ s) - (α₀ + α₁ * A),
          α₁ ^ (Nat.card F ^ s) * B ^ (Nat.card F ^ s)] := by
  ext x
  rw [offsetWeightMap_same, frobeniusPowComb_one_apply, frobeniusPowComb_one_apply,
    pow_natCard_pow_add, mul_pow, mul_pow, ← pow_mul, ← pow_add,
    FiniteField.frobeniusPowComb_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, mul_zero, pow_zero, pow_one, Fin.val_one, mul_one,
    Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, mul_two]
  ring

/-- Weight distribution of $L_{S_{x^{q^s},\xi} \times S_{x^{q^s},\xi}}$ when $\gcd(s, t) = 1$:
for $\alpha \ne 0$, weight is at most $2$ if $\alpha \notin K$, $0$ if $\alpha \in K \setminus F$,
and $t$ if $\alpha \in F^*$. -/
theorem linearSetWeight_frobeniusPow_self_prod [Finite F] [Finite E]
    (hKE : Module.finrank K E = 2) {ξ : E} (hξ : ξ ∉ Set.range (algebraMap K E))
    {s : ℕ} (hs : Nat.Coprime s (Module.finrank F K)) {α : E} (hα : α ≠ 0) :
    (α ∉ Set.range (algebraMap K E) →
      linearSetWeight E
          ((offsetGraphSubmodule (FiniteField.frobeniusPowComb F K s ![0, 1]) ξ).prod
            (offsetGraphSubmodule (FiniteField.frobeniusPowComb F K s ![0, 1]) ξ))
          (ptSlash α) ≤ 2) ∧
    (α ∈ Set.range (algebraMap K E) → α ∉ Set.range (algebraMap F E) →
      linearSetWeight E
          ((offsetGraphSubmodule (FiniteField.frobeniusPowComb F K s ![0, 1]) ξ).prod
            (offsetGraphSubmodule (FiniteField.frobeniusPowComb F K s ![0, 1]) ξ))
          (ptSlash α) = 0) ∧
    (α ∈ Set.range (algebraMap F E) →
      linearSetWeight E
          ((offsetGraphSubmodule (FiniteField.frobeniusPowComb F K s ![0, 1]) ξ).prod
            (offsetGraphSubmodule (FiniteField.frobeniusPowComb F K s ![0, 1]) ξ))
          (ptSlash α) = Module.finrank F K) := by
  have hfinK : Finite K := Finite.of_injective _ (algebraMap K E).injective
  have hfdFK : FiniteDimensional F K := Module.Finite.of_finite
  obtain ⟨A, B, hξ_sq⟩ := exists_quadratic_rel hKE hξ
  have hB0 : B ≠ 0 := quadratic_const_ne_zero hξ hξ_sq
  let frobS := FiniteField.frobeniusPowComb F K s ![0, 1]
  refine ⟨?_, ?_, ?_⟩
  · intro hα_notMem
    obtain ⟨α₀, α₁, hα_inv⟩ := exists_inv_repr hKE hξ α
    have hα₁0 : α₁ ≠ 0 := coeff_one_ne_zero_of_inv_eq hα_notMem hα_inv
    rw [linearSetWeight_offsetGraphSubmodule_self_prod_ptSlash hξ hα frobS frobS hξ_sq hα_inv,
      frobeniusPow_offsetWeight_eq]
    exact FiniteField.finrank_ker_frobeniusPowComb_le hs
      (by simp [mul_ne_zero (pow_ne_zero _ hα₁0) (pow_ne_zero _ hB0)])
  · rintro ⟨a, rfl⟩ hα_notF
    have hainv_notF : a⁻¹ ∉ Set.range (algebraMap F K) :=
      notMem_range_inv ((algebraMap_mem_range_iff a).not.mp hα_notF)
    have hα_inv : (algebraMap K E a)⁻¹ = algebraMap K E a⁻¹ + algebraMap K E 0 * ξ := by
      simp [map_inv₀]
    rw [linearSetWeight_offsetGraphSubmodule_self_prod_ptSlash hξ hα frobS frobS hξ_sq hα_inv]
    have hcoeff_ne : a⁻¹ ^ (Nat.card F ^ s) - a⁻¹ ≠ 0 :=
      sub_ne_zero.mpr ((frobeniusPow_eq_self_iff_mem_range hs a⁻¹).not.mpr hainv_notF)
    have hker_bot : LinearMap.ker (offsetWeightMap frobS frobS A B 1 0 a⁻¹ 0) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker, offsetWeightMap_same] at hx
      simp only [zero_mul, add_zero, sub_zero] at hx
      rw [frobeniusPowComb_one_apply, frobeniusPowComb_one_apply, mul_pow, ← sub_mul] at hx
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx).resolve_left hcoeff_ne)
    rw [hker_bot, finrank_bot]
  · rintro ⟨c, rfl⟩
    exact linearSetWeight_offsetGraphSubmodule_self_prod_base hKE hξ frobS
      (fun h ↦ hα (by rw [h, map_zero]))

/-- Norm-criterion sharpening of $L_{S_{x^{q^s},\xi} \times S_{x^{q^s},\xi}}$: when
$\xi^2 = A\xi + B$ with $\mathrm{N}_{K/F}(B) \ne (-1)^t$, every point $\langle(1, \alpha)\rangle$
with $\alpha \notin K$ has weight at most $1$ (and exact weight $1$ whenever it lies in the linear
set). -/
theorem linearSetWeight_frobeniusPow_self_prod_eq_one_of_norm_ne [Finite F] [Finite E]
    (hKE : Module.finrank K E = 2) {ξ : E} (hξ : ξ ∉ Set.range (algebraMap K E))
    {s : ℕ} (hs : Nat.Coprime s (Module.finrank F K)) {A B : K}
    (hξ_sq : ξ ^ 2 = algebraMap K E A * ξ + algebraMap K E B)
    (hB : Algebra.norm F B ≠ (-1 : F) ^ Module.finrank F K)
    {α : E} (hα_notMem : α ∉ Set.range (algebraMap K E)) :
    linearSetWeight E
        ((offsetGraphSubmodule (FiniteField.frobeniusPowComb F K s ![0, 1]) ξ).prod
          (offsetGraphSubmodule (FiniteField.frobeniusPowComb F K s ![0, 1]) ξ))
        (ptSlash α) ≤ 1 ∧
    (ptSlash α ∈
      linearSet E
        ((offsetGraphSubmodule (FiniteField.frobeniusPowComb F K s ![0, 1]) ξ).prod
          (offsetGraphSubmodule (FiniteField.frobeniusPowComb F K s ![0, 1]) ξ)) →
      linearSetWeight E
        ((offsetGraphSubmodule (FiniteField.frobeniusPowComb F K s ![0, 1]) ξ).prod
          (offsetGraphSubmodule (FiniteField.frobeniusPowComb F K s ![0, 1]) ξ))
        (ptSlash α) = 1) := by
  have hfinK : Finite K := Finite.of_injective _ (algebraMap K E).injective
  have hfdFK : FiniteDimensional F K := Module.Finite.of_finite
  have hα0 : α ≠ 0 := fun h ↦ hα_notMem ⟨0, by rw [h, map_zero]⟩
  let frobS := FiniteField.frobeniusPowComb F K s ![0, 1]
  let U := (offsetGraphSubmodule frobS ξ).prod (offsetGraphSubmodule frobS ξ)
  have hU_fin : Module.Finite F U := Module.Finite.of_finite
  have hle1 : linearSetWeight E U (ptSlash α) ≤ 1 := by
    by_cases ht1 : Module.finrank F K ≤ 1
    · obtain ⟨α₀, α₁, hα_inv⟩ := exists_inv_repr hKE hξ α
      rw [linearSetWeight_offsetGraphSubmodule_self_prod_ptSlash hξ hα0 frobS frobS hξ_sq hα_inv]
      exact (Submodule.finrank_le _).trans ht1
    · have hle2 := (linearSetWeight_frobeniusPow_self_prod hKE hξ hs hα0).1 hα_notMem
      change linearSetWeight E U (ptSlash α) ≤ 2 at hle2
      by_contra! hgt1
      have hwt2 : linearSetWeight E U (ptSlash α) = 2 := by omega
      obtain ⟨α₀, α₁, hα_inv⟩ := exists_inv_repr hKE hξ α
      have hα₁0 : α₁ ≠ 0 := coeff_one_ne_zero_of_inv_eq hα_notMem hα_inv
      have hB0 : B ≠ 0 := quadratic_const_ne_zero hξ hξ_sq
      rw [linearSetWeight_offsetGraphSubmodule_self_prod_ptSlash hξ hα0 frobS frobS hξ_sq hα_inv,
        frobeniusPow_offsetWeight_eq] at hwt2
      let coeffs : Fin 3 → K :=
        ![-α₁, α₀ ^ (Nat.card F ^ s) - (α₀ + α₁ * A),
          α₁ ^ (Nat.card F ^ s) * B ^ (Nat.card F ^ s)]
      have hlead : coeffs (Fin.last 2) ≠ 0 := by
        simp [coeffs, mul_ne_zero (pow_ne_zero _ hα₁0) (pow_ne_zero _ hB0)]
      have hnorm := FiniteField.norm_eq_of_finrank_ker_frobeniusPowComb_eq hs hlead hwt2
      have hLHS : Algebra.norm F (coeffs 0) =
          (-1 : F) ^ Module.finrank F K * Algebra.norm F α₁ := by
        simp only [coeffs, Matrix.cons_val_zero]
        rw [show -α₁ = (-1 : K) * α₁ by ring, map_mul, norm_neg_one_pow]
      have hRHS : (-1 : F) ^ (Module.finrank F K * 2) * Algebra.norm F (coeffs (Fin.last 2)) =
          Algebra.norm F α₁ * Algebra.norm F B := by
        simp only [coeffs, Fin.last]
        change (-1 : F) ^ (Module.finrank F K * 2) *
            Algebra.norm F (α₁ ^ Nat.card F ^ s * B ^ Nat.card F ^ s) =
          Algebra.norm F α₁ * Algebra.norm F B
        rw [mul_comm (Module.finrank F K) 2, pow_mul, neg_one_sq, one_pow, one_mul, map_mul,
          norm_pow_natCard_pow, norm_pow_natCard_pow]
      rw [hLHS, hRHS, mul_comm (Algebra.norm F α₁) (Algebra.norm F B)] at hnorm
      exact hB (mul_right_cancel₀ (Algebra.norm_ne_zero_iff.mpr hα₁0) hnorm.symm)
  refine ⟨hle1, fun hmem ↦ ?_⟩
  have hpos : 0 < linearSetWeight E U (ptSlash α) :=
    (linearSetWeight_pos_iff_mem_linearSet U (ptSlash α)).mpr hmem
  change linearSetWeight E U (ptSlash α) = 1
  omega

end FrobeniusAndLPSelfProd

section LPMap

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]

/-- The Lunardon--Polverino binomial $F$-linear endomorphism of $K$ sending
$x \mapsto x^{q^s} + \delta x^{q^{s(t-1)}}$, where $q = |F|$ and $t = [K : F]$. -/
noncomputable def lpMap (s : ℕ) (δ : K) : K →ₗ[F] K where
  toFun x := x ^ (Nat.card F ^ s) + δ * x ^ (Nat.card F ^ (s * (Module.finrank F K - 1)))
  map_add' x y := by rw [pow_natCard_pow_add, pow_natCard_pow_add, mul_add]; ring
  map_smul' c x := by
    rw [RingHom.id_apply, pow_natCard_pow_smul, pow_natCard_pow_smul, smul_add,
      Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]; ring

/-- Definitional unfolding of `Papers.arxiv_2511_20057.lpMap`. -/
theorem lpMap_def (s : ℕ) (δ x : K) :
    lpMap F K s δ x =
      x ^ (Nat.card F ^ s) + δ * x ^ (Nat.card F ^ (s * (Module.finrank F K - 1))) := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2511_20057.lpMap`. -/
@[simp, grind =]
theorem lpMap_apply (s : ℕ) (δ x : K) :
    lpMap F K s δ x =
      x ^ (Nat.card F ^ s) + δ * x ^ (Nat.card F ^ (s * (Module.finrank F K - 1))) := by
  rfl

end LPMap

section LPSelfProd

variable {F K E : Type*} [Field F] [Field K] [Field E]
  [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]

/-- Weight bounds and maximum-weight characterization for the Lunardon--Polverino self-product
$L_{S_{g,\xi} \times S_{g,\xi}}$, where $g(x) = x^{q^s} + \delta x^{q^{s(t-1)}}$, $t \ge 5$,
$\mathrm{N}_{K/F}(\delta)^2 \ne 1$, and $\gcd(s, t) = 1$: for $\alpha \ne 0$, weight is at most
$3$ if $\alpha \notin K$, at most $2$ if $\alpha \in K \setminus F$, and equals $t$ if and only if
$\alpha \in F^*$. -/
theorem linearSetWeight_lpMap_self_prod [Finite F] [Finite E]
    (hKE : Module.finrank K E = 2) (ht : 5 ≤ Module.finrank F K)
    {ξ : E} (hξ : ξ ∉ Set.range (algebraMap K E))
    {s : ℕ} (hs : Nat.Coprime s (Module.finrank F K))
    {δ : K} (hδ : Algebra.norm F δ ^ 2 ≠ 1) {α : E} (hα : α ≠ 0) :
    (α ∉ Set.range (algebraMap K E) →
      linearSetWeight E
          ((offsetGraphSubmodule (lpMap F K s δ) ξ).prod
            (offsetGraphSubmodule (lpMap F K s δ) ξ))
          (ptSlash α) ≤ 3) ∧
    (α ∈ Set.range (algebraMap K E) → α ∉ Set.range (algebraMap F E) →
      linearSetWeight E
          ((offsetGraphSubmodule (lpMap F K s δ) ξ).prod
            (offsetGraphSubmodule (lpMap F K s δ) ξ))
          (ptSlash α) ≤ 2) ∧
    (linearSetWeight E
        ((offsetGraphSubmodule (lpMap F K s δ) ξ).prod
          (offsetGraphSubmodule (lpMap F K s δ) ξ))
        (ptSlash α) = Module.finrank F K ↔
      α ∈ Set.range (algebraMap F E)) := by
  let _ := Fintype.ofFinite F
  have hfinK : Finite K := Finite.of_injective _ (algebraMap K E).injective
  have hfdFK : FiniteDimensional F K := Module.Finite.of_finite
  let σ : K ≃ₐ[F] K := FiniteField.frobeniusAlgEquivOfAlgebraic F K ^ s
  have hσ_ord : orderOf σ = Module.finrank F K := by
    dsimp only [σ]
    rw [orderOf_pow, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hs.symm.gcd_eq_one,
      Nat.div_one]
  have hσ_pow_apply : ∀ (m : ℕ) (x : K), (σ ^ m) x = x ^ (Nat.card F ^ (s * m)) := fun m x ↦ by
    dsimp only [σ]
    rw [← pow_mul, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      Nat.card_eq_fintype_card]
  have hσ_apply : ∀ x : K, σ x = x ^ (Nat.card F ^ s) := fun x ↦ by
    simpa only [pow_one, mul_one] using hσ_pow_apply 1 x
  have hσ_inv_eq : σ ^ (Module.finrank F K - 1) = σ⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ Module.finrank F K), ← hσ_ord,
      pow_orderOf_eq_one]
  have hlp_eq : ∀ x : K, lpMap F K s δ x = σ x + δ * σ⁻¹ x := fun x ↦ by
    rw [lpMap_apply, hσ_apply, ← hσ_inv_eq, hσ_pow_apply]
  have hσ_inv_cancel : ∀ x : K, σ (σ⁻¹ x) = x := fun x ↦ σ.apply_symm_apply x
  have hσ2_inv_cancel : ∀ x : K, (σ ^ 2) (σ⁻¹ x) = σ x := fun x ↦ by
    rw [pow_two, AlgEquiv.mul_apply, hσ_inv_cancel]
  have hσ_one : ∀ x : K, (1 : K ≃ₐ[F] K) x = x := fun _ ↦ rfl
  have hσ_sq : ∀ x : K, σ (σ x) = (σ ^ 2) x := fun x ↦ by rw [pow_two, AlgEquiv.mul_apply]
  have hσ_rstep : ∀ (m : ℕ) (x : K), (σ ^ m) (σ x) = (σ ^ (m + 1)) x := fun m x ↦ by
    rw [← AlgEquiv.mul_apply, ← pow_succ]
  have hσ2_1 : ∀ x : K, (σ ^ 2) (σ x) = (σ ^ 3) x := hσ_rstep 2
  have hnorm_σ : ∀ x : K, Algebra.norm F (σ x) = Algebra.norm F x := fun x ↦ by
    rw [hσ_apply, norm_pow_natCard_pow]
  have hnorm_σ_pow : ∀ (m : ℕ) (x : K), Algebra.norm F ((σ ^ m) x) = Algebra.norm F x := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, hnorm_σ, ih]
  obtain ⟨A, B, hξ_sq⟩ := exists_quadratic_rel hKE hξ
  have hB0 : B ≠ 0 := quadratic_const_ne_zero hξ hξ_sq
  have hpart1 : α ∉ Set.range (algebraMap K E) →
      linearSetWeight E
          ((offsetGraphSubmodule (lpMap F K s δ) ξ).prod
            (offsetGraphSubmodule (lpMap F K s δ) ξ))
          (ptSlash α) ≤ 3 := by
    intro hα_notMem
    obtain ⟨α₀, α₁, hα_inv⟩ := exists_inv_repr hKE hξ α
    have hα₁0 : α₁ ≠ 0 := coeff_one_ne_zero_of_inv_eq hα_notMem hα_inv
    rw [linearSetWeight_offsetGraphSubmodule_self_prod_ptSlash hξ hα (lpMap F K s δ)
      (lpMap F K s δ) hξ_sq hα_inv]
    let G := offsetWeightMap (lpMap F K s δ) (lpMap F K s δ) A B 1 0 α₀ α₁
    let c₀ : K := (σ ^ 2) δ * σ α₁ * σ B * σ δ
    let c₁ : K := (σ ^ 2) δ * σ α₀ - (σ ^ 2) (α₀ + α₁ * A) * (σ ^ 2) δ
    let c₂ : K := (σ ^ 3) α₁ * (σ ^ 3) B * (σ ^ 3) δ + (σ ^ 2) δ * σ α₁ * σ B - (σ ^ 2) α₁
    let c₃ : K := (σ ^ 3) α₀ - (σ ^ 2) (α₀ + α₁ * A)
    let c₄ : K := (σ ^ 3) α₁ * (σ ^ 3) B
    let coeffs : Fin 5 → K := ![c₀, c₁, c₂, c₃, c₄]
    have hcomp : (σ ^ 2).toLinearMap.comp G = AlgEquiv.sigmaCombLinearMap σ coeffs := by
      ext x
      change (σ ^ 2) (G x) = _
      rw [offsetWeightMap_same, hlp_eq, hlp_eq]
      have hL1 : (σ ^ 2) (σ (α₀ * x + α₁ * B * (σ x + δ * σ⁻¹ x))) =
          (σ ^ 3) α₀ * (σ ^ 3) x + (σ ^ 3) α₁ * (σ ^ 3) B *
            ((σ ^ 4) x + (σ ^ 3) δ * (σ ^ 2) x) := by
        simp only [map_add, map_mul, hσ_inv_cancel, hσ2_1, hσ_rstep 3]
      have hL2 : (σ ^ 2) (δ * σ⁻¹ (α₀ * x + α₁ * B * (σ x + δ * σ⁻¹ x))) =
          (σ ^ 2) δ * (σ α₀ * σ x + σ α₁ * σ B * ((σ ^ 2) x + σ δ * x)) := by
        simp only [map_add, map_mul, hσ2_inv_cancel, hσ_inv_cancel, hσ_sq]
      have hL3 : (σ ^ 2) ((α₀ + α₁ * A) * (σ x + δ * σ⁻¹ x)) =
          (σ ^ 2) (α₀ + α₁ * A) * ((σ ^ 3) x + (σ ^ 2) δ * σ x) := by
        simp only [map_add, map_mul, hσ2_inv_cancel, hσ2_1]
      rw [map_sub, map_sub, map_add, hL1, hL2, hL3, map_mul,
        AlgEquiv.sigmaCombLinearMap_apply, Fin.sum_univ_five]
      simp only [Fin.val_zero, pow_zero, hσ_one, Fin.val_one, pow_one,
        Fin.val_two, coeffs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      change _ = c₀ * x + c₁ * σ x + c₂ * (σ ^ 2) x + c₃ * (σ ^ 3) x + c₄ * (σ ^ 4) x
      dsimp only [c₀, c₁, c₂, c₃, c₄]; ring
    have hker_eq : LinearMap.ker G = LinearMap.ker (AlgEquiv.sigmaCombLinearMap σ coeffs) := by
      rw [← hcomp]; ext x
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        EmbeddingLike.map_eq_zero_iff]
    change Module.finrank F (LinearMap.ker G) ≤ 3
    rw [hker_eq]
    have hlead : coeffs (Fin.last 4) ≠ 0 := by
      change c₄ ≠ 0
      exact mul_ne_zero ((map_ne_zero _).mpr hα₁0) ((map_ne_zero _).mpr hB0)
    have hle4 := AlgEquiv.finrank_ker_sigmaCombLinearMap_le hσ_ord hlead
    by_contra! hgt3
    have hwt4 : Module.finrank F (LinearMap.ker (AlgEquiv.sigmaCombLinearMap σ coeffs)) = 4 := by
      omega
    have hnorm := AlgEquiv.norm_eq_of_finrank_ker_sigmaCombLinearMap_eq hσ_ord hlead hwt4
    have hLHS : Algebra.norm F (coeffs 0) =
        Algebra.norm F δ ^ 2 * (Algebra.norm F α₁ * Algebra.norm F B) := by
      change Algebra.norm F c₀ = _
      dsimp only [c₀]
      rw [map_mul, map_mul, map_mul, hnorm_σ_pow 2, hnorm_σ, hnorm_σ, hnorm_σ]; ring
    have hRHS : (-1 : F) ^ (Module.finrank F K * 4) * Algebra.norm F (coeffs (Fin.last 4)) =
        Algebra.norm F α₁ * Algebra.norm F B := by
      change (-1 : F) ^ (Module.finrank F K * 4) * Algebra.norm F c₄ = _
      dsimp only [c₄]
      rw [show Module.finrank F K * 4 = 2 * (2 * Module.finrank F K) by ring, pow_mul, neg_one_sq,
        one_pow, one_mul, map_mul, hnorm_σ_pow 3, hnorm_σ_pow 3]
    rw [hLHS, hRHS] at hnorm
    have hn_ne : Algebra.norm F α₁ * Algebra.norm F B ≠ 0 :=
      mul_ne_zero (Algebra.norm_ne_zero_iff.mpr hα₁0) (Algebra.norm_ne_zero_iff.mpr hB0)
    exact hδ (mul_right_cancel₀ hn_ne (by rw [one_mul, hnorm]))
  have hpart2 : α ∈ Set.range (algebraMap K E) → α ∉ Set.range (algebraMap F E) →
      linearSetWeight E
          ((offsetGraphSubmodule (lpMap F K s δ) ξ).prod
            (offsetGraphSubmodule (lpMap F K s δ) ξ))
          (ptSlash α) ≤ 2 := by
    rintro ⟨a, rfl⟩ hα_notF
    have hainv_notF : a⁻¹ ∉ Set.range (algebraMap F K) :=
      notMem_range_inv ((algebraMap_mem_range_iff a).not.mp hα_notF)
    have hα_inv : (algebraMap K E a)⁻¹ = algebraMap K E a⁻¹ + algebraMap K E 0 * ξ := by
      simp [map_inv₀]
    rw [linearSetWeight_offsetGraphSubmodule_self_prod_ptSlash hξ hα (lpMap F K s δ)
      (lpMap F K s δ) hξ_sq hα_inv]
    let G := offsetWeightMap (lpMap F K s δ) (lpMap F K s δ) A B 1 0 a⁻¹ 0
    let coeffs : Fin 3 → K := ![σ δ * (a⁻¹ - σ a⁻¹), 0, (σ ^ 2) a⁻¹ - σ a⁻¹]
    have hcomp : σ.toLinearMap.comp G = AlgEquiv.sigmaCombLinearMap σ coeffs := by
      ext x
      change σ (G x) = _
      rw [offsetWeightMap_same]
      simp only [zero_mul, add_zero, sub_zero]
      rw [hlp_eq, hlp_eq, AlgEquiv.sigmaCombLinearMap_apply, Fin.sum_univ_three]
      simp only [map_sub, map_add, map_mul, hσ_inv_cancel, hσ_sq, Fin.val_zero, pow_zero,
        hσ_one, Fin.val_one, pow_one, Fin.val_two, coeffs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, zero_mul, add_zero]
      ring
    have hker_eq : LinearMap.ker G = LinearMap.ker (AlgEquiv.sigmaCombLinearMap σ coeffs) := by
      rw [← hcomp]; ext x
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        EmbeddingLike.map_eq_zero_iff]
    change Module.finrank F (LinearMap.ker G) ≤ 2
    rw [hker_eq]
    have hσa_ne : σ a⁻¹ ≠ a⁻¹ := by
      rw [hσ_apply]; exact (frobeniusPow_eq_self_iff_mem_range hs a⁻¹).not.mpr hainv_notF
    have hlead : coeffs (Fin.last 2) ≠ 0 := by
      change (σ ^ 2) a⁻¹ - σ a⁻¹ ≠ 0
      rw [pow_two, AlgEquiv.mul_apply, ← map_sub]
      exact (map_ne_zero σ).mpr (sub_ne_zero.mpr hσa_ne)
    exact AlgEquiv.finrank_ker_sigmaCombLinearMap_le hσ_ord hlead
  have hpart3_rev : α ∈ Set.range (algebraMap F E) →
      linearSetWeight E
          ((offsetGraphSubmodule (lpMap F K s δ) ξ).prod
            (offsetGraphSubmodule (lpMap F K s δ) ξ))
          (ptSlash α) = Module.finrank F K := by
    rintro ⟨c, rfl⟩
    exact linearSetWeight_offsetGraphSubmodule_self_prod_base hKE hξ (lpMap F K s δ)
      (fun h ↦ hα (by rw [h, map_zero]))
  refine ⟨hpart1, hpart2, ⟨fun hwt ↦ ?_, hpart3_rev⟩⟩
  by_contra hnotF
  by_cases hnotK : α ∈ Set.range (algebraMap K E)
  · have hle := hpart2 hnotK hnotF; omega
  · have hle := hpart1 hnotK; omega

end LPSelfProd

/-! ### 3. General Self-Product Weight Bounds ($S_f \times S_f$) -/

section SelfProd

variable {F K E : Type*} [Field F] [Field K] [Field E]
  [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]

/-- Weight bounds and formulas for a general self-product $L_{S_{f,\xi} \times S_{f,\xi}}$: for
$\alpha \ne 0$, $w(\langle(1,\alpha)\rangle) \le 3 \dim_F(\mathrm{Im}(f))$ when
$\alpha \notin K$, equals $\dim_F(\ker(x \mapsto f(\alpha^{-1} x) - \alpha^{-1} f(x)))$ when
$\alpha \in K \setminus F$, and equals $t$ when $\alpha \in F^*$. -/
theorem linearSetWeight_offsetGraphSubmodule_self_prod_bounds [Finite E]
    (hKE : Module.finrank K E = 2) {ξ : E} (hξ : ξ ∉ Set.range (algebraMap K E))
    (f : K →ₗ[F] K) {α : E} (hα : α ≠ 0) :
    (α ∉ Set.range (algebraMap K E) →
      linearSetWeight E
          ((offsetGraphSubmodule f ξ).prod (offsetGraphSubmodule f ξ)) (ptSlash α) ≤
        3 * Module.finrank F (LinearMap.range f)) ∧
    (∀ a : K, a ∉ Set.range (algebraMap F K) → α = algebraMap K E a →
      linearSetWeight E
          ((offsetGraphSubmodule f ξ).prod (offsetGraphSubmodule f ξ)) (ptSlash α) =
        Module.finrank F
          (LinearMap.ker (f.comp (LinearMap.mulLeft F a⁻¹) -
            (LinearMap.mulLeft F a⁻¹).comp f))) ∧
    (α ∈ Set.range (algebraMap F E) →
      linearSetWeight E
          ((offsetGraphSubmodule f ξ).prod (offsetGraphSubmodule f ξ)) (ptSlash α) =
        Module.finrank F K) := by
  have hfinK : Finite K := Finite.of_injective _ (algebraMap K E).injective
  have hfdFK : FiniteDimensional F K := Module.Finite.of_finite
  obtain ⟨A, B, hξ_sq⟩ := exists_quadratic_rel hKE hξ
  refine ⟨?_, ?_, ?_⟩
  · intro hα_notMem
    obtain ⟨α₀, α₁, hα_inv⟩ := exists_inv_repr hKE hξ α
    have hα₁0 : α₁ ≠ 0 := coeff_one_ne_zero_of_inv_eq hα_notMem hα_inv
    rw [linearSetWeight_offsetGraphSubmodule_self_prod_ptSlash hξ hα f f hξ_sq hα_inv]
    let G := offsetWeightMap f f A B 1 0 α₀ α₁
    let R₁ : Submodule F K := LinearMap.range f
    let R₂ : Submodule F K := R₁.map (LinearMap.mulLeft F (α₀ + α₁ * A))
    have hU_fin : Module.Finite F ↥(R₁ ⊔ R₂) := Module.Finite.of_finite
    have hmap_le : (LinearMap.ker G).map (LinearMap.mulLeft F α₁) ≤ R₁ ⊔ R₂ := by
      rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, offsetWeightMap_same] at hx
      change α₁ * x ∈ R₁ ⊔ R₂
      have hEq : α₁ * x = f (α₀ * x + α₁ * B * f x) - (α₀ + α₁ * A) * f x := by
        linear_combination -hx
      rw [hEq]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨α₀ * x + α₁ * B * f x, rfl⟩)
        (Submodule.mem_sup_right ⟨f x, ⟨x, rfl⟩, rfl⟩)
    have hker_eq : Module.finrank F (LinearMap.ker G) =
        Module.finrank F ((LinearMap.ker G).map (LinearMap.mulLeft F α₁)) :=
      (Submodule.equivMapOfInjective (LinearMap.mulLeft F α₁)
        (fun x y h ↦ mul_left_cancel₀ hα₁0 h) _).finrank_eq
    have hle_U : Module.finrank F (LinearMap.ker G) ≤ Module.finrank F ↥(R₁ ⊔ R₂) :=
      hker_eq ▸ Submodule.finrank_mono hmap_le
    have hR₂_le : Module.finrank F R₂ ≤ Module.finrank F R₁ := Submodule.finrank_map_le _ _
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq R₁ R₂
    change Module.finrank F (LinearMap.ker G) ≤ 3 * Module.finrank F R₁
    omega
  · intro a ha_notF hα_eq
    subst hα_eq
    exact linearSetWeight_offsetGraphSubmodule_prod_algebraMap hKE hξ f f
      (fun h ↦ ha_notF ⟨0, by rw [h, map_zero]⟩)
  · rintro ⟨c, rfl⟩
    exact linearSetWeight_offsetGraphSubmodule_self_prod_base hKE hξ f
      (fun h ↦ hα (by rw [h, map_zero]))

end SelfProd

/-! ### 4. Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- Joint non-vacuity witness for $L_{S_{\mathrm{Tr},\xi} \times S_{\mathrm{Tr},\xi}}$ using
$F = \mathbb{F}_3$, $K = \mathbb{F}_{27}$, and $E = \mathbb{F}_{3^6}$. -/
theorem tracextrace_nonvacuity :
    ∃ (F K E : Type) (_ : Field F) (_ : Field K) (_ : Field E)
      (_ : Algebra F K) (_ : Algebra K E) (_ : Algebra F E) (_ : IsScalarTower F K E)
      (_ : Finite F) (_ : Finite E)
      (ξ α : E) (A B : K),
      Module.finrank K E = 2 ∧
      ξ ∉ Set.range (algebraMap K E) ∧
      Odd (Nat.card F) ∧
      ξ ^ 2 = algebraMap K E A * ξ + algebraMap K E B ∧
      Algebra.trace F K A ≠ -2 ∧
      α ≠ 0 ∧
      α ∉ Set.range (algebraMap K E) ∧
      ptSlash α ∈
        linearSet E
          ((offsetGraphSubmodule (traceEndo F K) ξ).prod
            (offsetGraphSubmodule (traceEndo F K) ξ)) := by
  let F := ZMod 3
  let E := GaloisField 3 6
  let K : IntermediateField F E := IntermediateField.frobeniusPow F E 3
  have hFE : Module.finrank F E = 6 := GaloisField.finrank (p := 3) (n := 6) (by decide)
  have hFK : Module.finrank F K = 3 :=
    IntermediateField.finrank_frobeniusPow_of_dvd (by rw [hFE]; decide)
  have hKE : Module.finrank K E = 2 := by
    have hmul := Module.finrank_mul_finrank F K E; rw [hFK, hFE] at hmul; omega
  have hq_odd : Odd (Nat.card F) := by rw [Nat.card_zmod]; decide
  have hquad : Algebra.IsQuadraticExtension K E := ⟨hKE⟩
  obtain ⟨ξ₀, hξ₀⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap K E
  obtain ⟨A₀, B₀, hξ₀_sq⟩ := exists_quadratic_rel hKE hξ₀
  have hfinK : Finite K := Subtype.finite
  obtain ⟨c, hc⟩ := FiniteField.trace_surjective (K := F) (L := K) 1
  obtain ⟨ξ, A, B, hξ, hξ_sq, hTrA⟩ :
      ∃ (ξ : E) (A B : K),
        ξ ∉ Set.range (algebraMap K E) ∧
        ξ ^ 2 = algebraMap K E A * ξ + algebraMap K E B ∧
        Algebra.trace F K A ≠ -2 := by
    by_cases hA₀ : Algebra.trace F K A₀ ≠ -2
    · exact ⟨ξ₀, A₀, B₀, hξ₀, hξ₀_sq, hA₀⟩
    · have hA₀_eq : Algebra.trace F K A₀ = -2 := not_not.mp hA₀
      let ξ := ξ₀ + algebraMap K E c
      have hξ : ξ ∉ Set.range (algebraMap K E) := fun ⟨d, hd⟩ ↦
        hξ₀ ⟨d - c, by rw [map_sub]; linear_combination hd⟩
      refine ⟨ξ, A₀ + 2 * c, B₀ - c ^ 2 - A₀ * c, hξ, ?_, ?_⟩
      · have h2 : algebraMap K E (2 : K) = 2 := map_ofNat (algebraMap K E) 2
        simp only [ξ, map_add, map_sub, map_mul, map_pow, h2]
        linear_combination hξ₀_sq
      · have htr2 : Algebra.trace F K (2 * c) = 2 * Algebra.trace F K c := by
          rw [show (2 : K) * c = (2 : F) • c by rw [Algebra.smul_def, map_ofNat], map_smul,
            smul_eq_mul]
        rw [map_add, hA₀_eq, htr2, hc]; decide
  let α : E := algebraMap K E c + ξ
  have hα_notMem : α ∉ Set.range (algebraMap K E) := fun ⟨d, hd⟩ ↦
    hξ ⟨d - c, by rw [map_sub]; linear_combination hd⟩
  have hα0 : α ≠ 0 := fun h ↦ hα_notMem ⟨0, by rw [h, map_zero]⟩
  have htr1 : Algebra.trace F K (1 : K) = 0 := by
    rw [show (1 : K) = algebraMap F K 1 from (map_one _).symm, Algebra.trace_algebraMap, hFK,
      nsmul_one]; decide
  have h1_mem : (1 : E) ∈ offsetGraphSubmodule (traceEndo F K) ξ :=
    mem_offsetGraphSubmodule_iff.mpr ⟨1, by simp [traceEndo_apply, htr1]⟩
  have hα_mem_S : α ∈ offsetGraphSubmodule (traceEndo F K) ξ :=
    mem_offsetGraphSubmodule_iff.mpr ⟨c, by simp [traceEndo_apply, hc, α]⟩
  have hα_mem : ptSlash α ∈
      linearSet E
        ((offsetGraphSubmodule (traceEndo F K) ξ).prod
          (offsetGraphSubmodule (traceEndo F K) ξ)) := by
    rw [ptSlash_def, mk_mem_linearSet_iff]
    exact ⟨1, one_ne_zero, Submodule.mem_prod.mpr ⟨by simpa using h1_mem, by simpa using hα_mem_S⟩⟩
  exact ⟨F, K, E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ξ, α, A, B, hKE, hξ, hq_odd,
    hξ_sq, hTrA, hα0, hα_notMem, hα_mem⟩

/-- Joint non-vacuity witness for $L_{S_{x^{q^s},\xi} \times S_{x^{q^s},\xi}}$ with
$\mathrm{N}_{K/F}(B) \ne (-1)^t$, using $F = \mathbb{F}_3$, $K = \mathbb{F}_9$,
$E = \mathbb{F}_{81}$, and a primitive generator of $E^\times$. -/
theorem powerqxpowerq_norm_ne_nonvacuity :
    ∃ (F K E : Type) (_ : Field F) (_ : Field K) (_ : Field E)
      (_ : Algebra F K) (_ : Algebra K E) (_ : Algebra F E) (_ : IsScalarTower F K E)
      (_ : Finite F) (_ : Finite E)
      (ξ α : E) (s : ℕ) (A B : K),
      Module.finrank K E = 2 ∧
      ξ ∉ Set.range (algebraMap K E) ∧
      Nat.Coprime s (Module.finrank F K) ∧
      ξ ^ 2 = algebraMap K E A * ξ + algebraMap K E B ∧
      Algebra.norm F B ≠ (-1 : F) ^ Module.finrank F K ∧
      α ∉ Set.range (algebraMap K E) ∧
      ptSlash α ∈
        linearSet E
          ((offsetGraphSubmodule (FiniteField.frobeniusPowComb F K s ![0, 1]) ξ).prod
            (offsetGraphSubmodule (FiniteField.frobeniusPowComb F K s ![0, 1]) ξ)) := by
  let F := ZMod 3
  let E := GaloisField 3 4
  let K : IntermediateField F E := IntermediateField.frobeniusPow F E 2
  have hFE : Module.finrank F E = 4 := GaloisField.finrank (p := 3) (n := 4) (by decide)
  have hFK : Module.finrank F K = 2 :=
    IntermediateField.finrank_frobeniusPow_of_dvd (by rw [hFE]; decide)
  have hKE : Module.finrank K E = 2 := by
    have hmul := Module.finrank_mul_finrank F K E; rw [hFK, hFE] at hmul; omega
  have hcardE : Nat.card E = 81 := (GaloisField.card 3 4 (by decide)).trans (by norm_num)
  have hcardF : Nat.card F = 3 := Nat.card_zmod 3
  have hfinK : Finite K := Subtype.finite
  have hcardK : Nat.card K = 9 := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := K), hcardF, hFK]; norm_num
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf ζ = 80 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_units, hcardE]
  let ξ : E := (ζ : E)
  have hξ : ξ ∉ Set.range (algebraMap K E) := by
    rintro ⟨k, hk⟩
    have hk0 : k ≠ 0 := fun h ↦ ζ.ne_zero (by change ξ = 0; rw [← hk, h, map_zero])
    let _ := Fintype.ofFinite K
    have hkp : k ^ Nat.card K = k := by rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card k
    have hk8 : k ^ 8 = 1 := by
      apply mul_left_cancel₀ hk0; rw [mul_one, ← pow_succ', hcardK] at *; exact hkp
    have hζ8 : ζ ^ 8 = 1 := Units.ext (by push_cast; change ξ ^ 8 = 1; rw [← hk, ← map_pow, hk8,
      map_one])
    have hdvd := orderOf_dvd_of_pow_eq_one hζ8; rw [hord] at hdvd; omega
  let A : K := Algebra.trace K E ξ
  let B : K := -Algebra.norm K ξ
  have hξ_sq : ξ ^ 2 = algebraMap K E A * ξ + algebraMap K E B := by
    have htr : algebraMap K E A = ξ + ξ ^ Nat.card K := by
      dsimp only [A]
      rw [FiniteField.algebraMap_trace_eq_sum_pow, hKE, Finset.sum_range_succ,
        Finset.sum_range_one, pow_zero, pow_one, pow_one]
    have hnm : algebraMap K E (Algebra.norm K ξ) = ξ * ξ ^ Nat.card K := by
      rw [FiniteField.algebraMap_norm_eq_pow_sum, hKE, Finset.sum_range_succ,
        Finset.sum_range_one, pow_zero, pow_one, pow_add, pow_one]
    dsimp only [B]; rw [map_neg, htr, hnm]; ring
  have hB : Algebra.norm F B ≠ (-1 : F) ^ Module.finrank F K := by
    have hB_norm : Algebra.norm F B = Algebra.norm F ξ := by
      dsimp only [B]
      rw [show -Algebra.norm K ξ = (-1 : K) * Algebra.norm K ξ by ring, map_mul,
        norm_neg_one_pow, hFK, neg_one_sq, one_mul, Algebra.norm_norm]
    rw [hB_norm, hFK, neg_one_sq]
    intro heq1
    have heqE := congrArg (algebraMap F E) heq1
    rw [FiniteField.algebraMap_norm_eq_pow, hcardE, hcardF, map_one] at heqE
    have hζ40 : ζ ^ 40 = 1 := Units.ext (by push_cast; simpa using heqE)
    have hdvd := orderOf_dvd_of_pow_eq_one hζ40; rw [hord] at hdvd; omega
  have hquadFK : Algebra.IsQuadraticExtension F K := ⟨hFK⟩
  obtain ⟨v, hv⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F K
  let frob := FiniteField.frobeniusPowComb F K 1 ![0, 1]
  let u₁ : E := offsetGraphMap frob ξ 1
  let u₂ : E := offsetGraphMap frob ξ v
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦
    one_ne_zero (offsetGraphMap_injective (f := frob) hξ (h0.trans (map_zero _).symm))
  let α : E := u₂ / u₁
  have hα_notMem : α ∉ Set.range (algebraMap K E) := by
    rintro ⟨c, hc⟩
    have heq : u₂ = algebraMap K E c * u₁ := by
      have hmul := congrArg (· * u₁) hc.symm; rwa [div_mul_cancel₀ _ hu₁_ne] at hmul
    have hu₁_eq : u₁ = 1 + ξ := by
      simp only [u₁, offsetGraphMap_apply, map_one, frob, frobeniusPowComb_one_apply, one_pow,
        mul_one]
    have hu₂_eq : u₂ = algebraMap K E v + ξ * algebraMap K E (v ^ 3) := by
      simp only [u₂, offsetGraphMap_apply, frob, frobeniusPowComb_one_apply, hcardF, pow_one]
    rw [hu₁_eq, hu₂_eq, mul_add, mul_one] at heq
    have hli : LinearIndependent K ![(1 : E), ξ] :=
      (TauCeti.linearIndependent_one_iff_notMem_range_algebraMap K E).mpr hξ
    have hdiff : (v - c) • (1 : E) + (v ^ 3 - c) • ξ = 0 := by
      simp only [Algebra.smul_def, map_sub, mul_one, sub_mul]; linear_combination heq
    have hcoeff := Fintype.linearIndependent_iff.mp hli ![v - c, v ^ 3 - c]
      (by simpa [Fin.sum_univ_two] using hdiff)
    have hv3 : v ^ (Nat.card F ^ 1) = v := by
      rw [hcardF, pow_one, sub_eq_zero.mp (hcoeff 1), sub_eq_zero.mp (hcoeff 0)]
    exact hv ((frobeniusPow_eq_self_iff_mem_range (Nat.coprime_one_left _) v).mp hv3)
  have hα_mem : ptSlash α ∈
      linearSet E ((offsetGraphSubmodule frob ξ).prod (offsetGraphSubmodule frob ξ)) := by
    rw [ptSlash_def, mk_mem_linearSet_iff]
    refine ⟨u₁, hu₁_ne, Submodule.mem_prod.mpr ⟨?_, ?_⟩⟩
    · rw [Prod.smul_mk, smul_eq_mul, mul_one]
      exact mem_offsetGraphSubmodule_iff.mpr ⟨1, by simp [u₁, offsetGraphMap_apply]⟩
    · simp only [Prod.smul_mk, smul_eq_mul, α, mul_div_cancel₀ _ hu₁_ne]
      exact mem_offsetGraphSubmodule_iff.mpr ⟨v, by simp [u₂, offsetGraphMap_apply]⟩
  exact ⟨F, K, E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ξ, α, 1, A, B, hKE, hξ,
    Nat.coprime_one_left _, hξ_sq, hB, hα_notMem, hα_mem⟩

/-- Joint non-vacuity witness for the Lunardon--Polverino family
$L_{S_{g,\xi} \times S_{g,\xi}}$ using $F = \mathbb{F}_5$, $K = \mathbb{F}_{5^5}$, and
$E = \mathbb{F}_{5^{10}}$. -/
theorem lpMap_self_prod_nonvacuity :
    ∃ (F K E : Type) (_ : Field F) (_ : Field K) (_ : Field E)
      (_ : Algebra F K) (_ : Algebra K E) (_ : Algebra F E) (_ : IsScalarTower F K E)
      (_ : Finite F) (_ : Finite E)
      (ξ α : E) (s : ℕ) (δ : K),
      Module.finrank K E = 2 ∧
      5 ≤ Module.finrank F K ∧
      ξ ∉ Set.range (algebraMap K E) ∧
      Nat.Coprime s (Module.finrank F K) ∧
      Algebra.norm F δ ^ 2 ≠ 1 ∧
      α ≠ 0 ∧
      α ∉ Set.range (algebraMap K E) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let F := ZMod 5
  let E := GaloisField 5 10
  let K : IntermediateField F E := IntermediateField.frobeniusPow F E 5
  have hFE : Module.finrank F E = 10 := GaloisField.finrank (p := 5) (n := 10) (by decide)
  have hFK : Module.finrank F K = 5 :=
    IntermediateField.finrank_frobeniusPow_of_dvd (by rw [hFE]; decide)
  have hKE : Module.finrank K E = 2 := by
    have hmul := Module.finrank_mul_finrank F K E; rw [hFK, hFE] at hmul; omega
  have hquad : Algebra.IsQuadraticExtension K E := ⟨hKE⟩
  obtain ⟨ξ, hξ⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap K E
  have hfinK : Finite K := Subtype.finite
  have hcardK : Nat.card K = 5 ^ 5 := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := K), Nat.card_zmod, hFK]
  have hfiber : Nat.card {x : K // Algebra.norm F x = 2} = (5 ^ 5 - 1) / (5 - 1) := by
    rw [FiniteField.natCard_norm_fiber_of_ne_zero (K := F) (L := K) (c := (2 : F)) (by decide),
      hcardK, Nat.card_zmod]
  have hne_empty : Nonempty {x : K // Algebra.norm F x = 2} :=
    (Nat.card_pos_iff.mp (by rw [hfiber]; decide)).1
  obtain ⟨δ, hδ_eq⟩ := hne_empty
  have hδ : Algebra.norm F δ ^ 2 ≠ 1 := by rw [hδ_eq]; decide
  have hξ0 : ξ ≠ 0 := fun h ↦ hξ ⟨0, by rw [h, map_zero]⟩
  exact ⟨F, K, E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ξ, ξ, 1, δ, hKE,
    by omega, hξ, Nat.coprime_one_left _, hδ, hξ0, hξ⟩

end NonVacuity

end Papers.arxiv_2511_20057
