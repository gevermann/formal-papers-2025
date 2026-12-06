module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumitra Daptari, Koki Igarashi, Jumpei
   Nakamura, Ryotaro Tanaka, "On relationship among three types of Birkhoff-James
   orthogonality", arXiv:2511.15086, https://arxiv.org/abs/2511.15086. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.PureState
public import TauCeti.Analysis.CStarAlgebra.Module.Self

import PaperLib.Analysis.CStarAlgebra.Excision
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart

/-!
# Three Types of Birkhoff–James Orthogonality in Hilbert $C^*$-Modules

Foundational definitions and basic structural properties for Daptari, Igarashi, Nakamura, and
Tanaka (`arXiv:2511.15086`):

1. **Birkhoff–James orthogonality** (`BirkhoffJamesOrthogonal`): for vectors `x, y` in a normed
   space `X` over `𝕜`, `x ⊥_BJ y` means `‖x‖ ≤ ‖x + c • y‖` for every `c : 𝕜`.
2. **Strong Birkhoff–James orthogonality** (`StrongBirkhoffJamesOrthogonal`): for elements `x, y`
   in a right Hilbert `A`-module `M` (`CStarModule Aᵐᵒᵖ M`), `x ⊥_s y` means
   `x ⊥_BJ (MulOpposite.op a • y)` for every `a : A`.
3. **Quasi-strong Birkhoff–James orthogonality** (`QuasiStrongBirkhoffJamesOrthogonal`): `x ⊥_q y`
   means there exists a pure state `ρ ∈ extremePoints ℝ (TauCeti.stateSpace A)` such that
   `ρ ⟨x, x⟩_A = ‖x‖ ^ 2` and `ρ ⟨x, y⟩_A = 0`.
4. **Fullness** (`IsFullCStarModule`): the complex linear span of `{⟨x, y⟩_A : x, y ∈ M}` is
   norm-dense in `A`.
5. **Hierarchy and inner-product reductions**: `x ⊥_s y → x ⊥_q y → x ⊥_BJ y`, together with the
   equivalences `x ⊥_BJ y ↔ ⟨x, x⟩_A ⊥_BJ ⟨x, y⟩_A` and `x ⊥_q y ↔ ⟨x, x⟩_A ⊥_q ⟨x, y⟩_A`.

## Main declarations

- `Papers.«arxiv-2511.15086».BirkhoffJamesOrthogonal`,
  `Papers.«arxiv-2511.15086».cstarInner`,
  `Papers.«arxiv-2511.15086».StrongBirkhoffJamesOrthogonal`,
  `Papers.«arxiv-2511.15086».QuasiStrongBirkhoffJamesOrthogonal`,
  `Papers.«arxiv-2511.15086».IsFullCStarModule`,
  `Papers.«arxiv-2511.15086».BJEquivStrongQuasiStrong`,
  `Papers.«arxiv-2511.15086».BJEquivQuasiStrong`,
  `Papers.«arxiv-2511.15086».BJEquivStrong`.
- `Papers.«arxiv-2511.15086».strongBirkhoffJamesOrthogonal_imp_quasiStrong`,
  `Papers.«arxiv-2511.15086».quasiStrongBirkhoffJamesOrthogonal_imp_birkhoffJames`,
  `Papers.«arxiv-2511.15086».strongBirkhoffJamesOrthogonal_imp_birkhoffJames`.
- `Papers.«arxiv-2511.15086».birkhoffJamesOrthogonal_iff_cstarInner`,
  `Papers.«arxiv-2511.15086».quasiStrongBirkhoffJamesOrthogonal_iff_cstarInner`.

## Source correspondence

- `main.tex` (`arXiv:2511.15086`):
  - Section 1 (Definitions 1.1–1.3): `BirkhoffJamesOrthogonal`,
    `StrongBirkhoffJamesOrthogonal`, `QuasiStrongBirkhoffJamesOrthogonal`,
    `strongBirkhoffJamesOrthogonal_imp_quasiStrong`,
    `quasiStrongBirkhoffJamesOrthogonal_imp_birkhoffJames`,
    `strongBirkhoffJamesOrthogonal_imp_birkhoffJames`.
  - Section 2: `cstarInner`, `IsFullCStarModule`,
    `isFullCStarModule_self`.
  - Section 3 (helper equivalences for Proposition 3.2):
    `birkhoffJamesOrthogonal_iff_cstarInner`,
    `quasiStrongBirkhoffJamesOrthogonal_iff_cstarInner`.
-/

public section

open Filter MulOpposite Set Topology Unitization
open scoped ComplexOrder CStarAlgebra InnerProductSpace

namespace Papers.arxiv_2511_15086

/-! ### Section 1: Three Types of Birkhoff–James Orthogonality -/

section BirkhoffJamesDef

variable (𝕜 : Type*) {X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Birkhoff–James orthogonality**: in a normed space `X` over `𝕜`, `x` is Birkhoff–James
orthogonal to `y` if `‖x‖ ≤ ‖x + c • y‖` for every `c : 𝕜`. -/
@[expose, nolint defsWithUnderscore] def BirkhoffJamesOrthogonal (x y : X) : Prop :=
  ∀ c : 𝕜, ‖x‖ ≤ ‖x + c • y‖

/-- Definitional unfolding of `BirkhoffJamesOrthogonal`. -/
theorem birkhoffJamesOrthogonal_def (x y : X) :
    BirkhoffJamesOrthogonal 𝕜 x y = ∀ c : 𝕜, ‖x‖ ≤ ‖x + c • y‖ := rfl

/-- Characterization of `BirkhoffJamesOrthogonal`. -/
@[simp, grind =]
theorem birkhoffJamesOrthogonal_iff {x y : X} :
    BirkhoffJamesOrthogonal 𝕜 x y ↔ ∀ c : 𝕜, ‖x‖ ≤ ‖x + c • y‖ := Iff.rfl

/-- The zero vector is Birkhoff–James orthogonal on the left to every vector. -/
theorem birkhoffJamesOrthogonal_zero_left (y : X) :
    BirkhoffJamesOrthogonal 𝕜 0 y := fun c ↦ by simp

/-- Every vector is Birkhoff–James orthogonal on the right to the zero vector. -/
theorem birkhoffJamesOrthogonal_zero_right (x : X) :
    BirkhoffJamesOrthogonal 𝕜 x 0 := fun c ↦ by simp

theorem BirkhoffJamesOrthogonal.smul_left {x y : X} (h : BirkhoffJamesOrthogonal 𝕜 x y) (a : 𝕜) :
    BirkhoffJamesOrthogonal 𝕜 (a • x) y := by
  by_cases ha : a = 0
  · simp [ha]
  · intro c
    have h1 : ‖x‖ ≤ ‖x + (a⁻¹ * c) • y‖ := h (a⁻¹ * c)
    calc ‖a • x‖ = ‖a‖ * ‖x‖ := norm_smul a x
      _ ≤ ‖a‖ * ‖x + (a⁻¹ * c) • y‖ := mul_le_mul_of_nonneg_left h1 (norm_nonneg a)
      _ = ‖a • (x + (a⁻¹ * c) • y)‖ := (norm_smul a _).symm
      _ = ‖a • x + c • y‖ := by
        rw [smul_add, smul_smul, mul_inv_cancel_left₀ ha]

theorem BirkhoffJamesOrthogonal.smul_right {x y : X} (h : BirkhoffJamesOrthogonal 𝕜 x y) (b : 𝕜) :
    BirkhoffJamesOrthogonal 𝕜 x (b • y) := by
  intro c
  rw [smul_smul]
  exact h (c * b)

end BirkhoffJamesDef

/-! ### Section 2: Right Hilbert $C^*$-Modules, Strong & Quasi-Strong Orthogonality, and Fullness -/

section CStarModuleDefs

section InnerProps
variable (A : Type*) {M : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M]

/-- The `A`-valued inner product `⟨x, y⟩_A` of a right Hilbert `A`-module `M` represented via
`CStarModule Aᵐᵒᵖ M`. -/
@[expose, nolint defsWithUnderscore] def cstarInner (x y : M) : A :=
  unop (inner Aᵐᵒᵖ x y)

/-- Definitional unfolding of `cstarInner`. -/
theorem cstarInner_def (x y : M) : cstarInner A x y = unop (inner Aᵐᵒᵖ x y) := rfl

@[simp]
theorem cstarInner_add_right (x y z : M) :
    cstarInner A x (y + z) = cstarInner A x y + cstarInner A x z := by
  simp [cstarInner_def]

@[simp]
theorem cstarInner_add_left (x y z : M) :
    cstarInner A (x + y) z = cstarInner A x z + cstarInner A y z := by
  simp [cstarInner_def]

@[simp]
theorem cstarInner_op_smul_right (a : A) (x y : M) :
    cstarInner A x (op a • y) = cstarInner A x y * a := by
  simp [cstarInner_def]

@[simp]
theorem cstarInner_op_smul_left (a : A) (x y : M) :
    cstarInner A (op a • x) y = star a * cstarInner A x y := by
  simp [cstarInner_def]

@[simp]
theorem cstarInner_smul_right (z : ℂ) (x y : M) :
    cstarInner A x (z • y) = z • cstarInner A x y := by
  simp [cstarInner_def]

@[simp]
theorem cstarInner_smul_left (z : ℂ) (x y : M) :
    cstarInner A (z • x) y = star z • cstarInner A x y := by
  simp [cstarInner_def]

@[simp]
theorem star_cstarInner (x y : M) :
    star (cstarInner A x y) = cstarInner A y x := by
  rw [cstarInner_def, cstarInner_def, ← unop_star, CStarModule.star_inner]

@[simp]
theorem cstarInner_zero_right (x : M) : cstarInner A x 0 = 0 := by
  simp [cstarInner_def]

@[simp]
theorem cstarInner_zero_left (y : M) : cstarInner A 0 y = 0 := by
  simp [cstarInner_def]

@[simp]
theorem cstarInner_sub_right (x y z : M) :
    cstarInner A x (y - z) = cstarInner A x y - cstarInner A x z := by
  simp [cstarInner_def]

@[simp]
theorem cstarInner_sub_left (x y z : M) :
    cstarInner A (x - y) z = cstarInner A x z - cstarInner A y z := by
  simp [cstarInner_def]

theorem cstarInner_self_nonneg (x : M) : 0 ≤ cstarInner A x x :=
  op_nonneg.mp CStarModule.inner_self_nonneg

theorem norm_cstarInner_self (x : M) : ‖cstarInner A x x‖ = ‖x‖ ^ 2 := by
  rw [cstarInner_def, MulOpposite.norm_unop, CStarModule.norm_sq_eq Aᵐᵒᵖ]

theorem norm_cstarInner_le [StarOrderedRing Aᵐᵒᵖ] (x y : M) :
    ‖cstarInner A x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [cstarInner_def, MulOpposite.norm_unop]
  exact CStarModule.norm_inner_le M

section
open scoped CStarModule
theorem cstarInner_self_apply [StarOrderedRing A] (a b : A) :
    cstarInner A a b = star a * b := rfl
end

end InnerProps

section StrongDef
variable (A : Type*) {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M]

/-- **Strong Birkhoff–James orthogonality**: in a right Hilbert `A`-module `M`, `x` is strongly
Birkhoff–James orthogonal to `y` if `x ⊥_BJ (y · a)` for every `a : A`. -/
@[expose, nolint defsWithUnderscore]
def StrongBirkhoffJamesOrthogonal (x y : M) : Prop :=
  ∀ a : A, BirkhoffJamesOrthogonal ℂ x (op a • y)

/-- Definitional unfolding of `StrongBirkhoffJamesOrthogonal`. -/
theorem strongBirkhoffJamesOrthogonal_def (x y : M) :
    StrongBirkhoffJamesOrthogonal A x y =
      ∀ a : A, BirkhoffJamesOrthogonal ℂ x (op a • y) := rfl

/-- Characterization of `StrongBirkhoffJamesOrthogonal`. -/
@[simp, grind =]
theorem strongBirkhoffJamesOrthogonal_iff {x y : M} :
    StrongBirkhoffJamesOrthogonal A x y ↔
      ∀ a : A, BirkhoffJamesOrthogonal ℂ x (op a • y) := Iff.rfl

end StrongDef

section QuasiAndFullDef
variable (A : Type*) {M : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M]

/-- **Quasi-strong Birkhoff–James orthogonality**: in a right Hilbert `A`-module `M`, `x` is
quasi-strongly Birkhoff–James orthogonal to `y` if there exists a pure state
`ρ ∈ extremePoints ℝ (TauCeti.stateSpace A)` such that `ρ ⟨x, x⟩_A = ‖x‖ ^ 2` and
`ρ ⟨x, y⟩_A = 0`. -/
@[expose, nolint defsWithUnderscore]
def QuasiStrongBirkhoffJamesOrthogonal (x y : M) : Prop :=
  ∃ ρ ∈ extremePoints ℝ (TauCeti.stateSpace A),
    ρ (cstarInner A x x) = ((‖x‖ ^ 2 : ℝ) : ℂ) ∧ ρ (cstarInner A x y) = 0

/-- Definitional unfolding of `QuasiStrongBirkhoffJamesOrthogonal`. -/
theorem quasiStrongBirkhoffJamesOrthogonal_def (x y : M) :
    QuasiStrongBirkhoffJamesOrthogonal A x y =
      ∃ ρ ∈ extremePoints ℝ (TauCeti.stateSpace A),
        ρ (cstarInner A x x) = ((‖x‖ ^ 2 : ℝ) : ℂ) ∧ ρ (cstarInner A x y) = 0 := rfl

/-- Characterization of `QuasiStrongBirkhoffJamesOrthogonal`. -/
@[simp, grind =]
theorem quasiStrongBirkhoffJamesOrthogonal_iff {x y : M} :
    QuasiStrongBirkhoffJamesOrthogonal A x y ↔
      ∃ ρ ∈ extremePoints ℝ (TauCeti.stateSpace A),
        ρ (cstarInner A x x) = ((‖x‖ ^ 2 : ℝ) : ℂ) ∧ ρ (cstarInner A x y) = 0 := Iff.rfl

variable (M) in
/-- A right Hilbert `A`-module `M` is **full** if the complex linear span of all inner products
`⟨x, y⟩_A` (`x, y ∈ M`) is norm-dense in `A`. -/
@[expose, nolint defsWithUnderscore] def IsFullCStarModule : Prop :=
  (Submodule.span ℂ (Set.range fun p : M × M ↦ cstarInner A p.1 p.2)).topologicalClosure = ⊤

/-- Definitional unfolding of `IsFullCStarModule`. -/
theorem isFullCStarModule_def :
    IsFullCStarModule A M =
      ((Submodule.span ℂ (Set.range fun p : M × M ↦ cstarInner A p.1 p.2)).topologicalClosure =
        ⊤) := rfl

/-- Any complex $C^*$-algebra `A` is full as a right Hilbert module over itself. -/
theorem isFullCStarModule_self [StarOrderedRing A] : IsFullCStarModule A A :=
  CStarModule.topologicalClosure_span_range_unop_inner_mulOpposite

variable (M) in
/-- Equivalence of strong and quasi-strong Birkhoff–James orthogonality on `M`. -/
@[expose, nolint defsWithUnderscore] def BJEquivStrongQuasiStrong : Prop :=
  ∀ x y : M, StrongBirkhoffJamesOrthogonal A x y ↔ QuasiStrongBirkhoffJamesOrthogonal A x y

variable (M) in
/-- Equivalence of quasi-strong and ordinary Birkhoff–James orthogonality on `M`. -/
@[expose, nolint defsWithUnderscore] def BJEquivQuasiStrong : Prop :=
  ∀ x y : M, QuasiStrongBirkhoffJamesOrthogonal A x y ↔ BirkhoffJamesOrthogonal ℂ x y

variable (M) in
/-- Equivalence of strong and ordinary Birkhoff–James orthogonality on `M`. -/
@[expose, nolint defsWithUnderscore] def BJEquivStrong : Prop :=
  ∀ x y : M, StrongBirkhoffJamesOrthogonal A x y ↔ BirkhoffJamesOrthogonal ℂ x y

end QuasiAndFullDef

end CStarModuleDefs

/-! ### Hierarchy of the Three Birkhoff–James Orthogonalities -/

section Hierarchy

private lemma conjugate_le_conjugate_unitization {A : Type*} [NonUnitalCStarAlgebra A]
    {a b : A⁺¹} (hab : a ≤ b) (x : A⁺¹) :
    x * a * star x ≤ x * b * star x := by
  obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hab)
  rw [← sub_nonneg]
  have hrew : x * b * star x - x * a * star x = star (s * star x) * (s * star x) := by
    have hba : b - a = star s * s := hs
    calc x * b * star x - x * a * star x
      _ = x * (b - a) * star x := by noncomm_ring
      _ = x * (star s * s) * star x := by rw [hba]
      _ = star (s * star x) * (s * star x) := by rw [star_mul, star_star]; noncomm_ring
  rw [hrew]
  exact star_mul_self_nonneg _

variable {A M : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M]

private lemma pullback_unitization_pure {φ₁ : WeakDual ℂ A⁺¹}
    (hφ₁ : φ₁ ∈ extremePoints ℝ (TauCeti.stateSpace A⁺¹))
    {u : A} (hu_norm : ‖u‖ = 1) (hu_val : φ₁ (u : A⁺¹) = 1) :
    TauCeti.pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁ ∈
      extremePoints ℝ (TauCeti.stateSpace A) := by
  let inrH := Unitization.inrNonUnitalStarAlgHom ℂ A
  let ρ : WeakDual ℂ A := TauCeti.pullbackFunctional A inrH φ₁
  have hρ_pos : ∀ a : A, 0 ≤ a → 0 ≤ ρ a := fun a ha ↦ by
    rw [TauCeti.pullbackFunctional_apply]
    exact TauCeti.map_nonneg_of_mem_stateSpace hφ₁.1 (Unitization.inr_nonneg_iff.mpr ha)
  have hρ_norm_le : ‖WeakDual.toStrongDual ρ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
      rw [one_mul, WeakDual.toStrongDual_apply, TauCeti.pullbackFunctional_apply]
      simpa [inrH, Unitization.norm_inr] using
        TauCeti.norm_apply_le_of_mem_stateSpace hφ₁.1 (a : A⁺¹)
  have hρ_u : ρ u = 1 := by
    rw [TauCeti.pullbackFunctional_apply]
    exact hu_val
  have hρ_mem : ρ ∈ TauCeti.stateSpace A :=
    TauCeti.mem_stateSpace_iff.mpr ⟨hρ_pos, le_antisymm hρ_norm_le
      (by simpa [hρ_u, hu_norm] using (WeakDual.toStrongDual ρ).le_opNorm u)⟩
  refine ⟨hρ_mem, fun ψ₁ hψ₁ ψ₂ hψ₂ ⟨s, t, hs, ht, hst, hcomb⟩ ↦ ?_⟩
  have hcomb_ext : s • CStarAlgebra.unitizationExtend ψ₁ +
      t • CStarAlgebra.unitizationExtend ψ₂ = CStarAlgebra.unitizationExtend ρ := by
    refine DFunLike.ext _ _ fun w ↦ ?_
    have hwA : (s : ℂ) * ψ₁ w.snd + (t : ℂ) * ψ₂ w.snd = ρ w.snd := by
      have h0 := DFunLike.congr_fun hcomb w.snd
      change (s • WeakDual.toStrongDual ψ₁ + t • WeakDual.toStrongDual ψ₂) w.snd = ρ w.snd at h0
      rw [add_apply, smul_apply, smul_apply, WeakDual.toStrongDual_apply,
        WeakDual.toStrongDual_apply, Complex.real_smul, Complex.real_smul] at h0
      exact h0
    have hst_c : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
    change (s • WeakDual.toStrongDual (CStarAlgebra.unitizationExtend ψ₁) +
      t • WeakDual.toStrongDual (CStarAlgebra.unitizationExtend ψ₂)) w =
      (WeakDual.toStrongDual (CStarAlgebra.unitizationExtend ρ)) w
    rw [add_apply, smul_apply, smul_apply, WeakDual.toStrongDual_apply,
      WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
      CStarAlgebra.unitizationExtend_apply, CStarAlgebra.unitizationExtend_apply,
      CStarAlgebra.unitizationExtend_apply, Complex.real_smul, Complex.real_smul]
    linear_combination hwA + w.fst * hst_c
  have h_ext_eq : CStarAlgebra.unitizationExtend ρ = φ₁ := by
    refine DFunLike.ext _ _ fun w ↦ ?_
    have hw : w = w.fst • (1 : A⁺¹) + (w.snd : A⁺¹) := Unitization.ext (by simp) (by simp)
    rw [CStarAlgebra.unitizationExtend_apply]
    dsimp [ρ]
    rw [TauCeti.pullbackFunctional_apply]
    conv_rhs => rw [hw]
    change w.fst + (WeakDual.toStrongDual φ₁) (w.snd : A⁺¹) =
      (WeakDual.toStrongDual φ₁) (w.fst • (1 : A⁺¹) + (w.snd : A⁺¹))
    rw [map_add, map_smul, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
      TauCeti.map_one_of_mem_stateSpace hφ₁.1, smul_eq_mul, mul_one]
  have h1 := hφ₁.2 (CStarAlgebra.unitizationExtend_mem_stateSpace hψ₁)
    (CStarAlgebra.unitizationExtend_mem_stateSpace hψ₂)
    ⟨s, t, hs, ht, hst, h_ext_eq ▸ hcomb_ext⟩
  refine DFunLike.ext _ _ fun a ↦ ?_
  have ha := DFunLike.congr_fun h1 (a : A⁺¹)
  simpa [CStarAlgebra.unitizationExtend_inr] using ha

omit [PartialOrder A] [StarOrderedRing A] in
private lemma state_unitization_mul_eq_zero_of_star_mul_self_eq_zero {φ : WeakDual ℂ A⁺¹}
    (hφ : φ ∈ TauCeti.stateSpace A⁺¹) {x : A⁺¹} (hx : φ (star x * x) = 0) (y : A⁺¹) :
    φ (star x * y) = 0 := by
  by_cases hxy : φ (star x * y) = 0
  · exact hxy
  · exfalso
    have hst : φ (star y * x) = star (φ (star x * y)) := by
      obtain ⟨ω, -, rfl⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hφ
      have hs := map_star ω (star x * y)
      rw [star_mul, star_star] at hs
      exact hs
    let c : ℂ := φ (star x * y)
    have hc_pos : 0 < ‖φ (star x * y)‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hxy)
    have hcy : star c * φ (star x * y) = ((‖φ (star x * y)‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [c]
      rw [mul_comm, RCLike.mul_conj]
      push_cast
      rfl
    have hcs_y : c * φ (star y * x) = ((‖φ (star x * y)‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [c]
      rw [hst, Complex.star_def, RCLike.mul_conj]
      push_cast
      rfl
    let M : ℝ := ‖φ (star y * y)‖ + 1
    have hM_pos : 0 < M := by positivity
    let t : ℝ := M / (2 * ‖φ (star x * y)‖ ^ 2)
    let w : A⁺¹ := ((t : ℂ) * c) • x - y
    have hw_nn : 0 ≤ (φ (star w * w)).re :=
      (Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace hφ (star_mul_self_nonneg w))).1
    have hst_t : star (t : ℂ) = (t : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hexp : star w * w =
        (((t : ℂ) * star c) * ((t : ℂ) * c)) • (star x * x) -
          ((t : ℂ) * star c) • (star x * y) -
          ((t : ℂ) * c) • (star y * x) + star y * y := by
      dsimp [w]
      rw [star_sub, star_smul, star_mul, hst_t, mul_comm (star c) (t : ℂ),
        sub_mul, mul_sub, mul_sub,
        smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [Complex.star_def]
      abel_nf
    have hφ_w : φ (star w * w) =
        -((2 * t * ‖φ (star x * y)‖ ^ 2 : ℝ) : ℂ) + φ (star y * y) := by
      rw [hexp]
      change (WeakDual.toStrongDual φ) _ = _
      rw [map_add, map_sub, map_sub, map_smul, map_smul, map_smul,
        WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
        WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
        hx, smul_zero, zero_sub, smul_eq_mul, smul_eq_mul,
        mul_assoc (t : ℂ) (star c), hcy, mul_assoc (t : ℂ) c, hcs_y]
      push_cast
      ring
    have hre_w : (φ (star w * w)).re = -(2 * t * ‖φ (star x * y)‖ ^ 2) + (φ (star y * y)).re := by
      rw [hφ_w, Complex.add_re, Complex.neg_re, Complex.ofReal_re]
    have ht_eq : 2 * t * ‖φ (star x * y)‖ ^ 2 = M := by
      dsimp [t]; field_simp [hc_pos.ne']
    have hy_le : (φ (star y * y)).re ≤ ‖φ (star y * y)‖ := Complex.re_le_norm _
    dsimp [M] at ht_eq
    linarith

/-- Every nontrivial complex $C^*$-algebra has at least one pure state (obtained by restricting a
pure state of its minimal unitization `Unitization ℂ A`). -/
theorem extremePoints_stateSpace_nonempty [Nontrivial A] :
    (extremePoints ℝ (TauCeti.stateSpace A)).Nonempty := by
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  have : Nontrivial A⁺¹ := ⟨(x : A⁺¹), 0, fun h ↦ hx (Unitization.inr_injective h)⟩
  obtain ⟨φ₁, hφ₁, hval⟩ := TauCeti.exists_mem_extremePoints_stateSpace_star_mul_self (x : A⁺¹)
  have hx_norm_pos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
  let u : A := (‖x‖ ^ 2)⁻¹ • (star x * x)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_norm_pos.le),
      CStarRing.norm_star_mul_self, ← sq, inv_mul_cancel₀ hx_norm_pos.ne']
  have hu_val : φ₁ (u : A⁺¹) = 1 := by
    dsimp [u]
    rw [Unitization.inr_smul, Unitization.inr_mul, Unitization.inr_star, ← Complex.coe_smul]
    change (WeakDual.toStrongDual φ₁) _ = 1
    rw [map_smul, WeakDual.toStrongDual_apply, hval, Unitization.norm_inr, smul_eq_mul,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, inv_mul_cancel₀ hx_norm_pos.ne',
      Complex.ofReal_one]
  exact ⟨_, pullback_unitization_pure hφ₁ hu_norm hu_val⟩

/-- Quasi-strong Birkhoff–James orthogonality implies ordinary Birkhoff–James orthogonality in
every right Hilbert `A`-module. -/
theorem quasiStrongBirkhoffJamesOrthogonal_imp_birkhoffJames {x y : M}
    (h : QuasiStrongBirkhoffJamesOrthogonal A x y) :
    BirkhoffJamesOrthogonal ℂ x y := by
  obtain ⟨ρ, hρ, hρxx, hρxy⟩ := h
  intro c
  refine (sq_le_sq₀ (norm_nonneg x) (norm_nonneg (x + c • y))).mp ?_
  have hinner_eq : cstarInner A (x + c • y) (x + c • y) =
      cstarInner A x x + c • cstarInner A x y + star c • cstarInner A y x +
        (star c * c) • cstarInner A y y := by
    simp only [cstarInner_add_left, cstarInner_add_right, cstarInner_smul_left,
      cstarInner_smul_right, smul_add, smul_smul]
    rw [mul_comm c (star c)]
    abel_nf
  have hρ_yx : ρ (cstarInner A y x) = 0 := by
    obtain ⟨ω, -, rfl⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hρ.1
    have hst : ω (star (cstarInner A x y)) = star (ω (cstarInner A x y)) :=
      map_star ω (cstarInner A x y)
    rw [star_cstarInner] at hst
    change ω (cstarInner A y x) = 0
    change ω (cstarInner A x y) = 0 at hρxy
    rw [hst, hρxy, star_zero]
  have hρ_yy_nn : 0 ≤ ρ (cstarInner A y y) :=
    TauCeti.map_nonneg_of_mem_stateSpace hρ.1 (cstarInner_self_nonneg A y)
  have hsc_nn : (0 : ℂ) ≤ (star c * c : ℂ) := by
    rw [mul_comm]
    exact mul_star_self_nonneg c
  have hρ_val : ρ (cstarInner A (x + c • y) (x + c • y)) =
      ((‖x‖ ^ 2 : ℝ) : ℂ) + (star c * c) * ρ (cstarInner A y y) := by
    have hlin : ρ (cstarInner A (x + c • y) (x + c • y)) =
        ρ (cstarInner A x x) + c * ρ (cstarInner A x y) + star c * ρ (cstarInner A y x) +
          (star c * c) * ρ (cstarInner A y y) := by
      rw [hinner_eq]
      change (WeakDual.toStrongDual ρ) _ = _
      simp only [map_add, map_smul, smul_eq_mul, WeakDual.toStrongDual_apply]
    rw [hlin, hρxx, hρxy, hρ_yx, mul_zero, mul_zero, add_zero, add_zero]
  have hle_c : ((‖x‖ ^ 2 : ℝ) : ℂ) ≤ ρ (cstarInner A (x + c • y) (x + c • y)) := by
    rw [hρ_val]
    exact le_add_of_nonneg_right (mul_nonneg hsc_nn hρ_yy_nn)
  have hle_r : ‖x‖ ^ 2 ≤ ‖ρ (cstarInner A (x + c • y) (x + c • y))‖ := by
    have hre := (Complex.nonneg_iff.mp (sub_nonneg.mpr hle_c)).1
    rw [Complex.sub_re, Complex.ofReal_re, sub_nonneg] at hre
    exact hre.trans (Complex.re_le_norm _)
  exact hle_r.trans ((TauCeti.norm_apply_le_of_mem_stateSpace hρ.1 _).trans_eq
    (norm_cstarInner_self A (x + c • y)))

/-- Strong Birkhoff–James orthogonality implies quasi-strong Birkhoff–James orthogonality in
every right Hilbert `A`-module over a nontrivial $C^*$-algebra `A`. -/
theorem strongBirkhoffJamesOrthogonal_imp_quasiStrong [Nontrivial A] {x y : M}
    (h : StrongBirkhoffJamesOrthogonal A x y) :
    QuasiStrongBirkhoffJamesOrthogonal A x y := by
  by_cases hx : x = 0
  · obtain ⟨ρ, hρ⟩ := extremePoints_stateSpace_nonempty (A := A)
    exact ⟨ρ, hρ, by simp [hx], by simp [hx]⟩
  · let p : A := cstarInner A x y * cstarInner A y x
    have hp_eq : p = cstarInner A x y * star (cstarInner A x y) := by simp [p]
    have hp_nn : 0 ≤ p := hp_eq ▸ mul_star_self_nonneg (cstarInner A x y)
    let t : ℝ := (‖y‖ ^ 2 + 1)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr (by positivity)
    have ht_y : t * ‖y‖ ^ 2 ≤ 1 := by
      dsimp [t]; rw [inv_mul_le_iff₀ (by positivity)]; linarith
    let c : ℝ := t * (2 - t * ‖y‖ ^ 2)
    have hc_pos : 0 < c := mul_pos ht_pos (by linarith)
    let z : M := x + ((-t : ℂ) • (op (cstarInner A y x) • y))
    have hz_norm : ‖x‖ ^ 2 ≤ ‖z‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg x) (norm_nonneg z)).mpr (h (cstarInner A y x) (-t : ℂ))
    have hquad : cstarInner A z z ≤ cstarInner A x x - c • p := by
      have hinner_z : cstarInner A z z =
          cstarInner A x x - (2 * t) • p +
            (t ^ 2) • (cstarInner A x y * cstarInner A y y * cstarInner A y x) := by
        have hst_t : star (-t : ℂ) = (-t : ℂ) := by
          rw [star_neg, Complex.star_def, Complex.conj_ofReal]
        simp only [z, cstarInner_add_left, cstarInner_add_right, cstarInner_smul_left,
          cstarInner_smul_right, cstarInner_op_smul_left, cstarInner_op_smul_right,
          star_cstarInner, hst_t, p]
        rw [add_mul, smul_add, smul_mul_assoc, smul_smul, neg_mul_neg, ← sq,
          ← Complex.ofReal_pow, ← Complex.coe_smul, ← Complex.coe_smul]
        module
      have hmid : cstarInner A x y * cstarInner A y y * cstarInner A y x ≤ ‖y‖ ^ 2 • p := by
        have hle1 : (cstarInner A y y : A⁺¹) ≤ ‖y‖ ^ 2 • (1 : A⁺¹) := by
          have hy_nn : (0 : A⁺¹) ≤ (cstarInner A y y : A⁺¹) :=
            Unitization.inr_nonneg_iff.mpr (cstarInner_self_nonneg A y)
          have hnorm_y : ‖(cstarInner A y y : A⁺¹)‖ = ‖y‖ ^ 2 := by
            rw [Unitization.norm_inr, norm_cstarInner_self A y]
          simpa [Algebra.algebraMap_eq_smul_one, hnorm_y] using
            hy_nn.isSelfAdjoint.le_algebraMap_norm_self
        have hconj := conjugate_le_conjugate_unitization hle1 (cstarInner A x y : A⁺¹)
        rw [← sub_nonneg, ← Unitization.inr_nonneg_iff]
        have hrew : ((‖y‖ ^ 2 • p - cstarInner A x y * cstarInner A y y * cstarInner A y x : A) :
            A⁺¹) =
            (cstarInner A x y : A⁺¹) * (‖y‖ ^ 2 • (1 : A⁺¹)) * star (cstarInner A x y : A⁺¹) -
              (cstarInner A x y : A⁺¹) * (cstarInner A y y : A⁺¹) *
                star (cstarInner A x y : A⁺¹) := by
          simp only [p, Unitization.inr_sub, Unitization.inr_smul, Unitization.inr_mul,
            Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, mul_assoc]
          rw [← Unitization.inr_star, star_cstarInner]
        rw [hrew]
        exact sub_nonneg.mpr hconj
      rw [hinner_z, le_sub_iff_add_le]
      have hmono : cstarInner A x x - (2 * t) • p +
          (t ^ 2) • (cstarInner A x y * cstarInner A y y * cstarInner A y x) + c • p ≤
          cstarInner A x x - (2 * t) • p + (t ^ 2) • (‖y‖ ^ 2 • p) + c • p := by
        gcongr
      refine hmono.trans_eq ?_
      rw [sub_eq_add_neg, ← neg_smul, smul_smul, add_assoc (cstarInner A x x),
        add_assoc (cstarInner A x x), ← add_smul, ← add_smul]
      have hzero : -(2 * t) + t ^ 2 * ‖y‖ ^ 2 + c = 0 := by dsimp [c]; ring
      rw [hzero, zero_smul, add_zero]
    have hdiff_nn : 0 ≤ cstarInner A x x - c • p := (cstarInner_self_nonneg A z).trans hquad
    have hdiff_le : cstarInner A x x - c • p ≤ cstarInner A x x :=
      sub_le_self _ (smul_nonneg hc_pos.le hp_nn)
    have hdiff_norm : ‖cstarInner A x x - c • p‖ = ‖x‖ ^ 2 := by
      refine le_antisymm ?_ ?_
      · exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hdiff_le hdiff_nn).trans_eq
          (norm_cstarInner_self A x)
      · exact hz_norm.trans ((norm_cstarInner_self A z).symm.trans_le
          (CStarAlgebra.norm_le_norm_of_le_of_nonneg hquad (cstarInner_self_nonneg A z)))
    have : Nontrivial A⁺¹ := ⟨(1 : A⁺¹), 0, one_ne_zero⟩
    obtain ⟨φ₁, hφ₁, hφ₁_val⟩ := TauCeti.exists_mem_extremePoints_stateSpace_apply_eq_norm
      (Unitization.inr_nonneg_iff.mpr hdiff_nn)
    rw [Unitization.norm_inr, hdiff_norm] at hφ₁_val
    have hφ₁_xx_le : (φ₁ (cstarInner A x x : A⁺¹)).re ≤ ‖x‖ ^ 2 := by
      have hle := TauCeti.norm_apply_le_of_mem_stateSpace hφ₁.1 (cstarInner A x x : A⁺¹)
      rw [Unitization.norm_inr, norm_cstarInner_self A x] at hle
      exact (Complex.re_le_norm _).trans hle
    have hφ₁_p_nn : 0 ≤ (φ₁ (p : A⁺¹)).re :=
      (Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace hφ₁.1
        (Unitization.inr_nonneg_iff.mpr hp_nn))).1
    have hφ₁_split : (φ₁ (cstarInner A x x : A⁺¹)).re - c * (φ₁ (p : A⁺¹)).re = ‖x‖ ^ 2 := by
      have hlin : φ₁ ((cstarInner A x x - c • p : A) : A⁺¹) =
          φ₁ (cstarInner A x x : A⁺¹) - (c : ℂ) * φ₁ (p : A⁺¹) := by
        rw [Unitization.inr_sub, Unitization.inr_smul, ← Complex.coe_smul]
        change (WeakDual.toStrongDual φ₁) _ = _
        rw [map_sub, map_smul, smul_eq_mul, WeakDual.toStrongDual_apply,
          WeakDual.toStrongDual_apply]
      have hre := congrArg Complex.re (hlin.symm.trans hφ₁_val)
      rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.ofReal_re] at hre
      exact hre
    have hφ₁_p_zero : (φ₁ (p : A⁺¹)).re = 0 := by nlinarith
    have hφ₁_p_c : φ₁ (p : A⁺¹) = 0 := by
      have him := (Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace hφ₁.1
        (Unitization.inr_nonneg_iff.mpr hp_nn))).2
      exact Complex.ext hφ₁_p_zero him.symm
    have hφ₁_xx_re : (φ₁ (cstarInner A x x : A⁺¹)).re = ‖x‖ ^ 2 := by
      rw [hφ₁_p_zero, mul_zero, sub_zero] at hφ₁_split
      exact hφ₁_split
    have hφ₁_xx_im : (φ₁ (cstarInner A x x : A⁺¹)).im = 0 :=
      (Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace hφ₁.1
        (Unitization.inr_nonneg_iff.mpr (cstarInner_self_nonneg A x)))).2.symm
    have hφ₁_xx : φ₁ (cstarInner A x x : A⁺¹) = ((‖x‖ ^ 2 : ℝ) : ℂ) :=
      Complex.ext hφ₁_xx_re hφ₁_xx_im
    have hφ₁_xy : φ₁ (cstarInner A x y : A⁺¹) = 0 := by
      have hp0 : φ₁ (star (star (cstarInner A x y : A⁺¹)) *
          star (cstarInner A x y : A⁺¹)) = 0 := by
        rw [star_star, ← Unitization.inr_star, ← Unitization.inr_mul, star_cstarInner]
        exact hφ₁_p_c
      have h := state_unitization_mul_eq_zero_of_star_mul_self_eq_zero hφ₁.1 hp0 1
      rwa [star_star, mul_one] at h
    have hx_norm_pos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
    let u : A := (‖x‖ ^ 2)⁻¹ • cstarInner A x x
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_norm_pos.le),
        norm_cstarInner_self A x, inv_mul_cancel₀ hx_norm_pos.ne']
    have hu_val : φ₁ (u : A⁺¹) = 1 := by
      dsimp [u]
      rw [Unitization.inr_smul, ← Complex.coe_smul]
      change (WeakDual.toStrongDual φ₁) _ = 1
      rw [map_smul, WeakDual.toStrongDual_apply, hφ₁_xx, smul_eq_mul,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hx_norm_pos.ne', Complex.ofReal_one]
    refine ⟨TauCeti.pullbackFunctional A (Unitization.inrNonUnitalStarAlgHom ℂ A) φ₁,
      pullback_unitization_pure hφ₁ hu_norm hu_val, ?_, ?_⟩
    · rw [TauCeti.pullbackFunctional_apply]; exact hφ₁_xx
    · rw [TauCeti.pullbackFunctional_apply]; exact hφ₁_xy

/-- Strong Birkhoff–James orthogonality implies ordinary Birkhoff–James orthogonality in every
right Hilbert `A`-module over a $C^*$-algebra `A`. -/
theorem strongBirkhoffJamesOrthogonal_imp_birkhoffJames {x y : M}
    (h : StrongBirkhoffJamesOrthogonal A x y) :
    BirkhoffJamesOrthogonal ℂ x y := by
  rcases subsingleton_or_nontrivial A with hsub | _
  · have hx0 : x = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, ← norm_cstarInner_self A x,
        Subsingleton.elim (cstarInner A x x) 0, norm_zero]
    rw [hx0]
    exact birkhoffJamesOrthogonal_zero_left ℂ y
  · exact quasiStrongBirkhoffJamesOrthogonal_imp_birkhoffJames
      (strongBirkhoffJamesOrthogonal_imp_quasiStrong h)

end Hierarchy

/-! ### Inner-Product Reductions for Proposition 3.2 -/

section InnerProductReductions

variable {A M : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup M] [NormedSpace ℂ M] [SMul Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M]

/-- In any right Hilbert `A`-module `M`, `x ⊥_BJ y` in `M` holds if and only if
`⟨x, x⟩_A ⊥_BJ ⟨x, y⟩_A` in `A`. -/
theorem birkhoffJamesOrthogonal_iff_cstarInner (x y : M) :
    BirkhoffJamesOrthogonal ℂ x y ↔
      BirkhoffJamesOrthogonal ℂ (cstarInner A x x) (cstarInner A x y) := by
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · by_cases hx : x = 0
    · simp [hx]
    · rw [norm_cstarInner_self A x]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let K : ℝ := ‖c‖ ^ 2 * ‖y‖ ^ 2 + 1
      have hK_pos : 0 < K := by positivity
      let t : ℝ := min (2⁻¹ : ℝ) (ε / K)
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε hK_pos)
      have ht_half : 2 * t ≤ 1 := by
        have hle : t ≤ (2⁻¹ : ℝ) := min_le_left _ _
        linarith
      have ht_eps : t * (‖c‖ ^ 2 * ‖y‖ ^ 2) ≤ ε := by
        have hle : t ≤ ε / K := min_le_right _ _
        calc t * (‖c‖ ^ 2 * ‖y‖ ^ 2) ≤ t * K := by dsimp [K]; gcongr; linarith
          _ ≤ (ε / K) * K := mul_le_mul_of_nonneg_right hle hK_pos.le
          _ = ε := div_mul_cancel₀ ε hK_pos.ne'
      have hstep : ‖x‖ ^ 2 ≤ ‖x + ((t : ℂ) * c) • y‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg x) (norm_nonneg _)).mpr (h ((t : ℂ) * c))
      have hst_t : star (t : ℂ) = (t : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      have hsc : (t : ℂ) * c * (star c * (t : ℂ)) =
          (((t ^ 2 : ℝ) * ‖c‖ ^ 2 : ℝ) : ℂ) := by
        have hcc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, RCLike.mul_conj]
          push_cast
          rfl
        calc (t : ℂ) * c * (star c * (t : ℂ))
          _ = ((t : ℂ) * (t : ℂ)) * (c * star c) := by ring
          _ = ((t * t : ℝ) : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ) := by
              rw [hcc, ← Complex.ofReal_mul]
          _ = (((t ^ 2 : ℝ) * ‖c‖ ^ 2 : ℝ) : ℂ) := by rw [← sq, ← Complex.ofReal_mul]
      have hexp : cstarInner A (x + ((t : ℂ) * c) • y) (x + ((t : ℂ) * c) • y) =
          (cstarInner A x x + ((t : ℂ) * c) • cstarInner A x y +
            ((t : ℂ) * star c) • cstarInner A y x) +
            ((t ^ 2 : ℝ) * ‖c‖ ^ 2) • cstarInner A y y := by
        simp only [cstarInner_add_left, cstarInner_add_right, cstarInner_smul_left,
          cstarInner_smul_right, star_mul, hst_t, smul_add, smul_smul]
        rw [hsc, Complex.coe_smul, mul_comm (star c) (t : ℂ)]
        abel
      have hsplit : cstarInner A x x + ((t : ℂ) * c) • cstarInner A x y +
          ((t : ℂ) * star c) • cstarInner A y x =
          (1 - 2 * t) • cstarInner A x x +
            t • (cstarInner A x x + c • cstarInner A x y) +
            t • star (cstarInner A x x + c • cstarInner A x y) := by
        rw [star_add, star_smul, star_cstarInner, star_cstarInner,
          ← Complex.coe_smul, ← Complex.coe_smul]
        push_cast
        rw [sub_smul, one_smul, show (2 : ℂ) * (t : ℂ) = (t : ℂ) + (t : ℂ) by ring,
          add_smul, smul_add, smul_add, ← Complex.coe_smul, ← Complex.coe_smul,
          smul_smul, smul_smul]
        abel
      have hnorm_mid : ‖cstarInner A x x + ((t : ℂ) * c) • cstarInner A x y +
          ((t : ℂ) * star c) • cstarInner A y x‖ ≤
          (1 - 2 * t) * ‖x‖ ^ 2 + 2 * t * ‖cstarInner A x x + c • cstarInner A x y‖ := by
        rw [hsplit]
        calc ‖(1 - 2 * t) • cstarInner A x x +
              t • (cstarInner A x x + c • cstarInner A x y) +
              t • star (cstarInner A x x + c • cstarInner A x y)‖
          _ ≤ ‖(1 - 2 * t) • cstarInner A x x +
                t • (cstarInner A x x + c • cstarInner A x y)‖ +
              ‖t • star (cstarInner A x x + c • cstarInner A x y)‖ := norm_add_le _ _
          _ ≤ ‖(1 - 2 * t) • cstarInner A x x‖ +
                ‖t • (cstarInner A x x + c • cstarInner A x y)‖ +
              ‖t • star (cstarInner A x x + c • cstarInner A x y)‖ := by
              gcongr; exact norm_add_le _ _
          _ = |1 - 2 * t| * ‖cstarInner A x x‖ +
                |t| * ‖cstarInner A x x + c • cstarInner A x y‖ +
              |t| * ‖star (cstarInner A x x + c • cstarInner A x y)‖ := by
              simp only [norm_smul, Real.norm_eq_abs]
          _ = (1 - 2 * t) * ‖x‖ ^ 2 + 2 * t * ‖cstarInner A x x + c • cstarInner A x y‖ := by
              rw [abs_of_nonneg (by linarith), abs_of_pos ht_pos, norm_star,
                norm_cstarInner_self A x]
              ring
      have hnorm_quad : ‖((t ^ 2 : ℝ) * ‖c‖ ^ 2) • cstarInner A y y‖ ≤ t * ε := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_cstarInner_self A y]
        calc t ^ 2 * ‖c‖ ^ 2 * ‖y‖ ^ 2 = t * (t * (‖c‖ ^ 2 * ‖y‖ ^ 2)) := by ring
          _ ≤ t * ε := mul_le_mul_of_nonneg_left ht_eps ht_pos.le
      rw [← norm_cstarInner_self A (x + ((t : ℂ) * c) • y), hexp] at hstep
      have htotal : ‖x‖ ^ 2 ≤
          (1 - 2 * t) * ‖x‖ ^ 2 + 2 * t * ‖cstarInner A x x + c • cstarInner A x y‖ +
            t * ε :=
        hstep.trans ((norm_add_le _ _).trans (add_le_add hnorm_mid hnorm_quad))
      have h2t : 2 * t * ‖x‖ ^ 2 ≤ 2 * t * (‖cstarInner A x x + c • cstarInner A x y‖ + ε) := by
        have hstep1 : ‖x‖ ^ 2 ≤
            ‖x‖ ^ 2 - 2 * t * ‖x‖ ^ 2 +
              2 * t * (‖cstarInner A x x + c • cstarInner A x y‖ + ε) := by
          calc ‖x‖ ^ 2
            _ ≤ (1 - 2 * t) * ‖x‖ ^ 2 + 2 * t * ‖cstarInner A x x + c • cstarInner A x y‖ +
                  t * ε := htotal
            _ ≤ (1 - 2 * t) * ‖x‖ ^ 2 + 2 * t * ‖cstarInner A x x + c • cstarInner A x y‖ +
                  2 * t * ε := by nlinarith
            _ = ‖x‖ ^ 2 - 2 * t * ‖x‖ ^ 2 +
                  2 * t * (‖cstarInner A x x + c • cstarInner A x y‖ + ε) := by ring
        linarith
      exact le_of_mul_le_mul_left h2t (by positivity)
  · refine (sq_le_sq₀ (norm_nonneg x) (norm_nonneg (x + c • y))).mp ?_
    have h1 : ‖x‖ ^ 2 ≤ ‖cstarInner A x x + c • cstarInner A x y‖ := by
      simpa [norm_cstarInner_self A x] using h c
    have h2 : ‖cstarInner A x x + c • cstarInner A x y‖ ≤ ‖x‖ * ‖x + c • y‖ := by
      have heq : cstarInner A x x + c • cstarInner A x y = cstarInner A x (x + c • y) := by simp
      rw [heq]
      exact norm_cstarInner_le A x (x + c • y)
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have h3 : ‖x‖ * ‖x‖ ≤ ‖x‖ * ‖x + c • y‖ := (by linarith [sq ‖x‖] : ‖x‖ * ‖x‖ ≤ _).trans h2
      have h4 : ‖x‖ ≤ ‖x + c • y‖ := le_of_mul_le_mul_left h3 hx_pos
      exact (sq_le_sq₀ (norm_nonneg x) (norm_nonneg (x + c • y))).mpr h4

private lemma cstarInner_self_mul_self_le (x : M) :
    cstarInner A x x * cstarInner A x x ≤ ‖x‖ ^ 2 • cstarInner A x x := by
  let a : A⁺¹ := (cstarInner A x x : A⁺¹)
  have ha_nn : 0 ≤ a := Unitization.inr_nonneg_iff.mpr (cstarInner_self_nonneg A x)
  have ha_le : a ≤ ‖x‖ ^ 2 • (1 : A⁺¹) := by
    have hnorm_a : ‖a‖ = ‖x‖ ^ 2 := by
      dsimp [a]
      rw [Unitization.norm_inr, norm_cstarInner_self A x]
    simpa [Algebra.algebraMap_eq_smul_one, hnorm_a] using
      ha_nn.isSelfAdjoint.le_algebraMap_norm_self
  have hconj := conjugate_le_conjugate_unitization ha_le (CFC.sqrt a)
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt a) := (CFC.sqrt_nonneg a).isSelfAdjoint
  have hsqrt_mul : CFC.sqrt a * CFC.sqrt a = a := CFC.sqrt_mul_sqrt_self a ha_nn
  rw [← sub_nonneg, ← Unitization.inr_nonneg_iff, Unitization.inr_sub, Unitization.inr_smul,
    Unitization.inr_mul]
  change 0 ≤ ‖x‖ ^ 2 • a - a * a
  have hrew : ‖x‖ ^ 2 • a - a * a =
      CFC.sqrt a * (‖x‖ ^ 2 • (1 : A⁺¹)) * star (CFC.sqrt a) -
        CFC.sqrt a * a * star (CFC.sqrt a) := by
    have hmul4 : CFC.sqrt a * a * CFC.sqrt a = a * a := by
      calc CFC.sqrt a * a * CFC.sqrt a
        _ = CFC.sqrt a * (CFC.sqrt a * CFC.sqrt a) * CFC.sqrt a := by nth_rw 2 [← hsqrt_mul]
        _ = (CFC.sqrt a * CFC.sqrt a) * (CFC.sqrt a * CFC.sqrt a) := by simp only [mul_assoc]
        _ = a * a := by rw [hsqrt_mul]
    rw [hsqrt_sa.star_eq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, hmul4, hsqrt_mul]
  rw [hrew]
  exact sub_nonneg.mpr hconj

private lemma state_cstarInner_self_mul_self_le {ρ : WeakDual ℂ A}
    (hρ : ρ ∈ TauCeti.stateSpace A) (x : M) :
    ρ (cstarInner A x x * cstarInner A x x) ≤ ((‖x‖ ^ 2 : ℝ) : ℂ) * ρ (cstarInner A x x) := by
  have hnn := TauCeti.map_nonneg_of_mem_stateSpace hρ
    (sub_nonneg.mpr (cstarInner_self_mul_self_le (A := A) x))
  rw [← sub_nonneg]
  have hlin : ρ (‖x‖ ^ 2 • cstarInner A x x - cstarInner A x x * cstarInner A x x) =
      ((‖x‖ ^ 2 : ℝ) : ℂ) * ρ (cstarInner A x x) - ρ (cstarInner A x x * cstarInner A x x) := by
    rw [← Complex.coe_smul]
    change (WeakDual.toStrongDual ρ) _ = _
    rw [map_sub, map_smul, smul_eq_mul, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply]
  rwa [hlin] at hnn

private lemma state_cstarInner_mul_eq_of_eq_norm_sq {ρ : WeakDual ℂ A}
    (hρ : ρ ∈ TauCeti.stateSpace A) {x : M}
    (hρxx : ρ (cstarInner A x x) = ((‖x‖ ^ 2 : ℝ) : ℂ))
    (hρxxxx : ρ (cstarInner A x x * cstarInner A x x) = ((‖x‖ ^ 4 : ℝ) : ℂ)) (y : M) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) * ρ (cstarInner A x y) = ρ (cstarInner A x x * cstarInner A x y) := by
  let φ₁ := CStarAlgebra.unitizationExtend ρ
  have hφ₁_mem : φ₁ ∈ TauCeti.stateSpace A⁺¹ := CStarAlgebra.unitizationExtend_mem_stateSpace hρ
  let diff : A⁺¹ := ‖x‖ ^ 2 • (1 : A⁺¹) - (cstarInner A x x : A⁺¹)
  have hdiff_sa : IsSelfAdjoint diff := by
    dsimp [diff]
    rw [IsSelfAdjoint, star_sub, star_smul, star_one, ← Unitization.inr_star,
      star_cstarInner, star_trivial (‖x‖ ^ 2)]
  have hdiff_sq : φ₁ (star diff * diff) = 0 := by
    rw [hdiff_sa.star_eq]
    have hexp : diff * diff =
        (‖x‖ ^ 4 : ℝ) • (1 : A⁺¹) - (2 * ‖x‖ ^ 2 : ℝ) • (cstarInner A x x : A⁺¹) +
          ((cstarInner A x x * cstarInner A x x : A) : A⁺¹) := by
      dsimp [diff]
      rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, one_mul, mul_one, smul_smul, one_mul, ← Unitization.inr_mul]
      have h4 : ‖x‖ ^ 2 * ‖x‖ ^ 2 = ‖x‖ ^ 4 := by ring
      rw [h4]
      module
    rw [hexp, ← Complex.coe_smul, ← Complex.coe_smul]
    change (WeakDual.toStrongDual φ₁) _ = 0
    rw [map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
      TauCeti.map_one_of_mem_stateSpace hφ₁_mem, mul_one]
    have h1 : φ₁ (cstarInner A x x : A⁺¹) = ((‖x‖ ^ 2 : ℝ) : ℂ) :=
      (CStarAlgebra.unitizationExtend_inr ρ _).trans hρxx
    have h2 : φ₁ ((cstarInner A x x * cstarInner A x x : A) : A⁺¹) = ((‖x‖ ^ 4 : ℝ) : ℂ) :=
      (CStarAlgebra.unitizationExtend_inr ρ _).trans hρxxxx
    rw [h1, h2]
    push_cast
    ring
  have hprod0 := state_unitization_mul_eq_zero_of_star_mul_self_eq_zero hφ₁_mem
    hdiff_sq (cstarInner A x y : A⁺¹)
  rw [hdiff_sa.star_eq] at hprod0
  have hexp2 : diff * (cstarInner A x y : A⁺¹) =
      (‖x‖ ^ 2 : ℝ) • (cstarInner A x y : A⁺¹) -
        ((cstarInner A x x * cstarInner A x y : A) : A⁺¹) := by
    dsimp [diff]
    rw [Unitization.inr_mul, sub_mul, smul_mul_assoc, one_mul]
  rw [hexp2, ← Complex.coe_smul] at hprod0
  change (WeakDual.toStrongDual φ₁) _ = 0 at hprod0
  rw [map_sub, map_smul, smul_eq_mul, WeakDual.toStrongDual_apply,
    WeakDual.toStrongDual_apply] at hprod0
  have h3 : φ₁ (cstarInner A x y : A⁺¹) = ρ (cstarInner A x y) :=
    CStarAlgebra.unitizationExtend_inr ρ _
  have h4 : φ₁ ((cstarInner A x x * cstarInner A x y : A) : A⁺¹) =
      ρ (cstarInner A x x * cstarInner A x y) :=
    CStarAlgebra.unitizationExtend_inr ρ _
  rw [h3, h4, sub_eq_zero] at hprod0
  exact hprod0

/-- In any right Hilbert `A`-module `M`, `x ⊥_q y` in `M` holds if and only if
`⟨x, x⟩_A ⊥_q ⟨x, y⟩_A` in `A`. -/
theorem quasiStrongBirkhoffJamesOrthogonal_iff_cstarInner (x y : M) :
    QuasiStrongBirkhoffJamesOrthogonal A x y ↔
      QuasiStrongBirkhoffJamesOrthogonal A (cstarInner A x x) (cstarInner A x y) := by
  refine ⟨fun ⟨ρ, hρ, hρxx, hρxy⟩ ↦ ?_, fun ⟨ρ, hρ, hρxxxx, hρxxxy⟩ ↦ ?_⟩
  · have hω_le : ρ (cstarInner A x x * cstarInner A x x) ≤ ((‖x‖ ^ 4 : ℝ) : ℂ) := by
      have hm := state_cstarInner_self_mul_self_le (A := A) hρ.1 x
      have hsm : ((‖x‖ ^ 2 : ℝ) : ℂ) * ρ (cstarInner A x x) = ((‖x‖ ^ 4 : ℝ) : ℂ) := by
        rw [hρxx, ← Complex.ofReal_mul, ← pow_add]
      exact hm.trans_eq hsm
    have hω_ge : ((‖x‖ ^ 4 : ℝ) : ℂ) ≤ ρ (cstarInner A x x * cstarInner A x x) := by
      let φ₁ := CStarAlgebra.unitizationExtend ρ
      have hφ₁_mem : φ₁ ∈ TauCeti.stateSpace A⁺¹ :=
        CStarAlgebra.unitizationExtend_mem_stateSpace hρ.1
      let diff : A⁺¹ := (cstarInner A x x : A⁺¹) - ‖x‖ ^ 2 • (1 : A⁺¹)
      have hdiff_sa : IsSelfAdjoint diff := by
        dsimp [diff]
        rw [IsSelfAdjoint, star_sub, star_smul, star_one, ← Unitization.inr_star,
          star_cstarInner, star_trivial (‖x‖ ^ 2)]
      have hdiff_nn : 0 ≤ φ₁ (star diff * diff) :=
        TauCeti.map_nonneg_of_mem_stateSpace hφ₁_mem (star_mul_self_nonneg diff)
      rw [hdiff_sa.star_eq] at hdiff_nn
      have hexp : diff * diff =
          ((cstarInner A x x * cstarInner A x x : A) : A⁺¹) -
            (2 * ‖x‖ ^ 2 : ℝ) • (cstarInner A x x : A⁺¹) +
            (‖x‖ ^ 4 : ℝ) • (1 : A⁺¹) := by
        dsimp [diff]
        rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_one, smul_smul, one_mul, ← Unitization.inr_mul]
        have h4 : ‖x‖ ^ 2 * ‖x‖ ^ 2 = ‖x‖ ^ 4 := by ring
        rw [h4]
        module
      rw [hexp, ← Complex.coe_smul, ← Complex.coe_smul] at hdiff_nn
      have hval : φ₁ (((cstarInner A x x * cstarInner A x x : A) : A⁺¹) -
          ((2 * ‖x‖ ^ 2 : ℝ) : ℂ) • (cstarInner A x x : A⁺¹) +
          ((‖x‖ ^ 4 : ℝ) : ℂ) • (1 : A⁺¹)) =
          ρ (cstarInner A x x * cstarInner A x x) - ((‖x‖ ^ 4 : ℝ) : ℂ) := by
        change (WeakDual.toStrongDual φ₁) _ = _
        rw [map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
          WeakDual.toStrongDual_apply, TauCeti.map_one_of_mem_stateSpace hφ₁_mem, mul_one]
        have h1 : φ₁ (cstarInner A x x : A⁺¹) = ((‖x‖ ^ 2 : ℝ) : ℂ) :=
          (CStarAlgebra.unitizationExtend_inr ρ _).trans hρxx
        have h2 : φ₁ ((cstarInner A x x * cstarInner A x x : A) : A⁺¹) =
            ρ (cstarInner A x x * cstarInner A x x) :=
          CStarAlgebra.unitizationExtend_inr ρ _
        rw [h1, h2]
        push_cast
        ring
      rwa [hval, sub_nonneg] at hdiff_nn
    have hρxxxx : ρ (cstarInner A x x * cstarInner A x x) = ((‖x‖ ^ 4 : ℝ) : ℂ) :=
      le_antisymm hω_le hω_ge
    refine ⟨ρ, hρ, ?_, ?_⟩
    · rw [cstarInner_self_apply, star_cstarInner, norm_cstarInner_self A x, ← pow_mul]
      exact hρxxxx
    · rw [cstarInner_self_apply, star_cstarInner]
      have hprod := state_cstarInner_mul_eq_of_eq_norm_sq (A := A) hρ.1 hρxx hρxxxx y
      rw [hρxy, mul_zero] at hprod
      exact hprod.symm
  · by_cases hx : x = 0
    · exact ⟨ρ, hρ, by simp [hx], by simp [hx]⟩
    · rw [cstarInner_self_apply, star_cstarInner, norm_cstarInner_self A x, ← pow_mul] at hρxxxx
      rw [cstarInner_self_apply, star_cstarInner] at hρxxxy
      have hxx_nn := TauCeti.map_nonneg_of_mem_stateSpace hρ.1 (cstarInner_self_nonneg A x)
      have hxx_re_ge : ‖x‖ ^ 2 ≤ (ρ (cstarInner A x x)).re := by
        have hm := state_cstarInner_self_mul_self_le (A := A) hρ.1 x
        rw [hρxxxx] at hm
        have hre := (Complex.nonneg_iff.mp (sub_nonneg.mpr hm)).1
        rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.ofReal_re, sub_nonneg] at hre
        norm_num at hre
        have hx2_pos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
        have hmul : ‖x‖ ^ 2 * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 * (ρ (cstarInner A x x)).re := by
          linarith [show ‖x‖ ^ 4 = ‖x‖ ^ 2 * ‖x‖ ^ 2 by ring]
        exact le_of_mul_le_mul_left hmul hx2_pos
      have hxx_re_le : (ρ (cstarInner A x x)).re ≤ ‖x‖ ^ 2 := by
        have hle := TauCeti.norm_apply_le_of_mem_stateSpace hρ.1 (cstarInner A x x)
        rw [norm_cstarInner_self A x] at hle
        exact (Complex.re_le_norm _).trans hle
      have hρxx : ρ (cstarInner A x x) = ((‖x‖ ^ 2 : ℝ) : ℂ) :=
        Complex.ext (le_antisymm hxx_re_le hxx_re_ge) (Complex.nonneg_iff.mp hxx_nn).2.symm
      have hprod := state_cstarInner_mul_eq_of_eq_norm_sq (A := A) hρ.1 hρxx hρxxxx y
      rw [hρxxxy] at hprod
      have hx2_ne : ((‖x‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
      exact ⟨ρ, hρ, hρxx, (mul_eq_zero.mp hprod).resolve_left hx2_ne⟩

end InnerProductReductions

end Papers.arxiv_2511_15086
