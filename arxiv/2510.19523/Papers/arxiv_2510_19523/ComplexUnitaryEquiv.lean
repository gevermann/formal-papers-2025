module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Feng, Bingzhe Hou, Kui Ji,
   "Cowen-Douglas operators on quaternionic Hilbert spaces", arXiv:2510.19523,
   https://arxiv.org/abs/2510.19523. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19523.CanonicalMatrix

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Complex Representation Unitary Classification for $B_1^s(\Omega_q)$

This module formalizes Section 5.3 (Theorem 5.7) of `arXiv:2510.19523` under standard Lean axioms,
proving that two quaternionic Cowen--Douglas operators $T, \widetilde{T} \in B_1^s(\Omega_q)$ on a
connected axially symmetric open domain $\Omega_q \subseteq \mathbb{H} \setminus \mathbb{R}$ are
quaternionic unitarily equivalent if and only if their complex representations $T_{\mathbb{C}},
\widetilde{T}_{\mathbb{C}}$ are unitarily equivalent as bounded complex linear operators on
$(E)_{\mathbb{C}}$:

1. **Complex unitary operators and unitary equivalence (`IsComplexUnitary`,
   `IsComplexUnitarilyEquiv`)**: defines unitary operators $W^* W = 1 \land W W^* = 1$ and unitary
   equivalence on complex Hilbert spaces together with norm/inner-product preservation, reflexivity,
   symmetry, transitivity, and equivalence with `LinearIsometryEquiv`.
2. **Rank-$1$ Theorem 5.7 (`isQuatUnitarilyEquiv_iff_toComplexCLM_unitarilyEquiv_red`,
   `isQuatUnitarilyEquiv_iff_toComplexCLM_unitarilyEquiv`)**: establishes the characterization
   both on axially reduced domains $\Omega_{\mathrm{red}} \subseteq \mathbb{C} \setminus \mathbb{R}$
   and on full axially symmetric domains $\Omega_q \subseteq \mathbb{H} \setminus \mathbb{R}$.

## Main declarations

- `Papers.arxiv_2510_19523.IsComplexUnitary`,
  `Papers.arxiv_2510_19523.isComplexUnitary_def`,
  `Papers.arxiv_2510_19523.IsComplexUnitary.adjoint_mul_self`,
  `Papers.arxiv_2510_19523.IsComplexUnitary.mul_adjoint_self`,
  `Papers.arxiv_2510_19523.isComplexUnitary_iff`,
  `Papers.arxiv_2510_19523.IsComplexUnitary.inner_map`,
  `Papers.arxiv_2510_19523.IsComplexUnitary.norm_map`,
  `Papers.arxiv_2510_19523.isComplexUnitary_toComplexCLM_iff`.
- `Papers.arxiv_2510_19523.IsComplexUnitarilyEquiv`,
  `Papers.arxiv_2510_19523.isComplexUnitarilyEquiv_def`,
  `Papers.arxiv_2510_19523.isComplexUnitarilyEquiv_iff`,
  `Papers.arxiv_2510_19523.isComplexUnitarilyEquiv_iff_linearIsometryEquiv`,
  `Papers.arxiv_2510_19523.isComplexUnitarilyEquiv_iff_conj_adjoint`,
  `Papers.arxiv_2510_19523.isComplexUnitarilyEquiv_equivalence`.
- `Papers.arxiv_2510_19523.isQuatUnitarilyEquiv_iff_toComplexCLM_unitarilyEquiv_red`,
  `Papers.arxiv_2510_19523.isQuatUnitarilyEquiv_iff_toComplexCLM_unitarilyEquiv`.

## Source correspondence

Corresponds to `sn-article.tex` (Section 5.3, lines 1478--1841):
- Theorem 5.7 (lines 1480--1841): `isQuatUnitarilyEquiv_iff_toComplexCLM_unitarilyEquiv_red`,
  `isQuatUnitarilyEquiv_iff_toComplexCLM_unitarilyEquiv`

## Formalization Notes

- In `sn-article.tex`, lines 1558--1566 write $(T_{\mathbb{C}} - \mathbf{I}\overline{\omega})$ and
  $(T - \overline{\omega})_{\mathbb{C}}$ in place of $(T_{\mathbb{C}} - \overline{\omega} I)$ and
  $(T - \mathbf{I}\overline{\omega})_{\mathbb{C}}$.
- In lines 1584--1587 vs. 1717--1728 and 1779--1791, substituting
  $f(\omega) = e^{\mathbf{i}\theta_0}$ into $-\overline{\widetilde{\beta}(\omega) f(\omega)}$ and
  $\overline{\widetilde{\alpha}(\omega) f(\omega)}$ yields the conjugated phase
  $e^{-\mathbf{i}\theta_0}$ rather than $e^{\mathbf{i}\theta_0}$, so the matching right scaling on
  $\widetilde{\gamma}$ is $u = e^{\mathbf{i}\theta_0/2}$ (rather than $e^{-\mathbf{i}\theta_0/2}$
  in lines 1618--1628 and 1814--1838). Additionally, line 1736--1745 drops the antiunitary
  conjugation on the final inner product, and line 1808 prints $\bigvee_{\mathbb{C}}$ instead of
  $\bigvee_{\mathbb{H}}$. The formalized proof uses the exact phase $u = e^{\mathbf{i}\theta_0/2}$
  and constructs $U$ directly via `existsUnique_quatUnitary_of_quatInner_eq`.
-/

public section

open Filter Set Topology MulOpposite
open scoped Quaternion RealInnerProductSpace ComplexInnerProductSpace InnerProductSpace
open scoped RightActions

namespace Papers.arxiv_2510_19523

/-! ### 1. Complex Unitary Operators and Complex Unitary Equivalence -/

section ComplexUnitaryDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Complex Hilbert-space unitary predicate: $W^* W = 1$ and $W W^* = 1$ for
$W : H \to_L[\mathbb{C}] H$. -/
def IsComplexUnitary (W : H →L[ℂ] H) : Prop :=
  ContinuousLinearMap.adjoint W * W = 1 ∧ W * ContinuousLinearMap.adjoint W = 1

/-- Definitional unfolding of `IsComplexUnitary`. -/
theorem isComplexUnitary_def (W : H →L[ℂ] H) :
    IsComplexUnitary W =
      (ContinuousLinearMap.adjoint W * W = 1 ∧ W * ContinuousLinearMap.adjoint W = 1) := by
  rw [IsComplexUnitary]

/-- Left inverse identity $W^* W = 1$ for a complex unitary operator. -/
theorem IsComplexUnitary.adjoint_mul_self {W : H →L[ℂ] H} (hW : IsComplexUnitary W) :
    ContinuousLinearMap.adjoint W * W = 1 :=
  (isComplexUnitary_def W ▸ hW).1

/-- Right inverse identity $W W^* = 1$ for a complex unitary operator. -/
theorem IsComplexUnitary.mul_adjoint_self {W : H →L[ℂ] H} (hW : IsComplexUnitary W) :
    W * ContinuousLinearMap.adjoint W = 1 :=
  (isComplexUnitary_def W ▸ hW).2

/-- Logical characterization of `IsComplexUnitary` via surjectivity and inner-product
preservation. -/
theorem isComplexUnitary_iff (W : H →L[ℂ] H) :
    IsComplexUnitary W ↔ Function.Surjective W ∧ ∀ x y : H, ⟪W x, W y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [isComplexUnitary_def]
  constructor
  · rintro ⟨hL, hR⟩
    refine ⟨fun y ↦ ⟨ContinuousLinearMap.adjoint W y, DFunLike.congr_fun hR y⟩, fun x y ↦ ?_⟩
    rw [← ContinuousLinearMap.adjoint_inner_left]
    change ⟪(ContinuousLinearMap.adjoint W * W) x, y⟫_ℂ = ⟪x, y⟫_ℂ
    rw [hL, one_apply_eq_self]
  · rintro ⟨hsurj, hiso⟩
    have hL : ContinuousLinearMap.adjoint W * W = 1 := by
      ext x
      refine ext_inner_right ℂ fun y ↦ ?_
      change ⟪ContinuousLinearMap.adjoint W (W x), y⟫_ℂ = ⟪x, y⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_left, hiso]
    refine ⟨hL, ?_⟩
    ext y
    obtain ⟨x, rfl⟩ := hsurj y
    calc (W * ContinuousLinearMap.adjoint W) (W x)
        = W ((ContinuousLinearMap.adjoint W * W) x) := rfl
      _ = W x := by rw [hL, one_apply_eq_self]

/-- A complex unitary operator preserves complex inner products. -/
theorem IsComplexUnitary.inner_map {W : H →L[ℂ] H} (hW : IsComplexUnitary W) (x y : H) :
    ⟪W x, W y⟫_ℂ = ⟪x, y⟫_ℂ :=
  ((isComplexUnitary_iff W).mp hW).2 x y

/-- A complex unitary operator preserves norms. -/
theorem IsComplexUnitary.norm_map {W : H →L[ℂ] H} (hW : IsComplexUnitary W) (x : H) :
    ‖W x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h1 : RCLike.re ⟪W x, W x⟫_ℂ = RCLike.re ⟪x, x⟫_ℂ :=
    congrArg RCLike.re (hW.inner_map x x)
  rwa [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h1

/-- A complex unitary operator is surjective. -/
theorem IsComplexUnitary.surjective {W : H →L[ℂ] H} (hW : IsComplexUnitary W) :
    Function.Surjective W :=
  ((isComplexUnitary_iff W).mp hW).1

/-- A complex unitary operator is injective. -/
theorem IsComplexUnitary.injective {W : H →L[ℂ] H} (hW : IsComplexUnitary W) :
    Function.Injective W :=
  (AddMonoidHomClass.isometry_of_norm W hW.norm_map).injective

/-- The identity operator is complex unitary. -/
theorem isComplexUnitary_one : IsComplexUnitary (1 : H →L[ℂ] H) := by
  rw [isComplexUnitary_def]
  exact ⟨by simp [ContinuousLinearMap.adjoint_one], by simp [ContinuousLinearMap.adjoint_one]⟩

/-- The adjoint of a complex unitary operator is complex unitary. -/
theorem IsComplexUnitary.adjoint {W : H →L[ℂ] H} (hW : IsComplexUnitary W) :
    IsComplexUnitary (ContinuousLinearMap.adjoint W) := by
  rw [isComplexUnitary_def]
  exact ⟨by simpa only [ContinuousLinearMap.adjoint_adjoint] using hW.mul_adjoint_self,
    by simpa only [ContinuousLinearMap.adjoint_adjoint] using hW.adjoint_mul_self⟩

/-- The composition/product of two complex unitary operators is complex unitary. -/
theorem IsComplexUnitary.mul {W₁ W₂ : H →L[ℂ] H}
    (h₁ : IsComplexUnitary W₁) (h₂ : IsComplexUnitary W₂) :
    IsComplexUnitary (W₂ * W₁) := by
  rw [isComplexUnitary_def]
  have hadj : ContinuousLinearMap.adjoint (W₂ * W₁) =
      ContinuousLinearMap.adjoint W₁ * ContinuousLinearMap.adjoint W₂ :=
    ContinuousLinearMap.adjoint_comp W₂ W₁
  refine ⟨?_, ?_⟩
  · calc ContinuousLinearMap.adjoint (W₂ * W₁) * (W₂ * W₁)
        = ContinuousLinearMap.adjoint W₁ * (ContinuousLinearMap.adjoint W₂ * W₂) * W₁ := by
            rw [hadj]; simp only [mul_assoc]
      _ = 1 := by rw [h₂.adjoint_mul_self, mul_one, h₁.adjoint_mul_self]
  · calc (W₂ * W₁) * ContinuousLinearMap.adjoint (W₂ * W₁)
        = W₂ * (W₁ * ContinuousLinearMap.adjoint W₁) * ContinuousLinearMap.adjoint W₂ := by
            rw [hadj]; simp only [mul_assoc]
      _ = 1 := by rw [h₁.mul_adjoint_self, mul_one, h₂.mul_adjoint_self]

/-- Equivalence between `IsComplexUnitary W` and `W ∈ unitary (H →L[ℂ] H)`. -/
theorem isComplexUnitary_iff_mem_unitary (W : H →L[ℂ] H) :
    IsComplexUnitary W ↔ W ∈ unitary (H →L[ℂ] H) := by
  rw [isComplexUnitary_def, Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint]

/-- Complex unitary equivalence of bounded operators on a complex Hilbert space $H$:
$W A = B W$ for a complex unitary operator $W : H \to_L[\mathbb{C}] H$. -/
def IsComplexUnitarilyEquiv (A B : H →L[ℂ] H) : Prop :=
  ∃ W : H →L[ℂ] H, IsComplexUnitary W ∧ W * A = B * W

/-- Definitional unfolding of `IsComplexUnitarilyEquiv`. -/
theorem isComplexUnitarilyEquiv_def (A B : H →L[ℂ] H) :
    IsComplexUnitarilyEquiv A B =
      ∃ W : H →L[ℂ] H, IsComplexUnitary W ∧ W * A = B * W := by
  rw [IsComplexUnitarilyEquiv]

/-- Logical characterization of `IsComplexUnitarilyEquiv`. -/
@[simp, grind =]
theorem isComplexUnitarilyEquiv_iff {A B : H →L[ℂ] H} :
    IsComplexUnitarilyEquiv A B ↔
      ∃ W : H →L[ℂ] H, IsComplexUnitary W ∧ W * A = B * W := by
  rw [isComplexUnitarilyEquiv_def]

/-- Characterization of `IsComplexUnitarilyEquiv` via conjugation by a complex unitary operator's
adjoint: $\exists W,\ \mathrm{IsComplexUnitary}\ W \land B = W A W^*$. -/
theorem isComplexUnitarilyEquiv_iff_conj_adjoint {A B : H →L[ℂ] H} :
    IsComplexUnitarilyEquiv A B ↔
      ∃ W : H →L[ℂ] H, IsComplexUnitary W ∧ B = W * A * ContinuousLinearMap.adjoint W := by
  rw [isComplexUnitarilyEquiv_iff]
  constructor
  · rintro ⟨W, hW, hWA⟩
    refine ⟨W, hW, ?_⟩
    calc B = B * (W * ContinuousLinearMap.adjoint W) := by rw [hW.mul_adjoint_self, mul_one]
      _ = (B * W) * ContinuousLinearMap.adjoint W := by rw [mul_assoc]
      _ = W * A * ContinuousLinearMap.adjoint W := by rw [← hWA]
  · rintro ⟨W, hW, rfl⟩
    refine ⟨W, hW, ?_⟩
    calc W * A = W * A * (ContinuousLinearMap.adjoint W * W) := by
          rw [hW.adjoint_mul_self, mul_one]
      _ = (W * A * ContinuousLinearMap.adjoint W) * W := by simp only [mul_assoc]

/-- Characterization of `IsComplexUnitarilyEquiv` via linear isometric equivalences
`H ≃ₗᵢ[ℂ] H`. -/
theorem isComplexUnitarilyEquiv_iff_linearIsometryEquiv {A B : H →L[ℂ] H} :
    IsComplexUnitarilyEquiv A B ↔
      ∃ W : H ≃ₗᵢ[ℂ] H, (W : H →L[ℂ] H) * A = B * (W : H →L[ℂ] H) := by
  rw [isComplexUnitarilyEquiv_iff]
  constructor
  · rintro ⟨W, hW, hWA⟩
    let u : unitary (H →L[ℂ] H) := ⟨W, (isComplexUnitary_iff_mem_unitary W).mp hW⟩
    exact ⟨Unitary.linearIsometryEquiv u, hWA⟩
  · rintro ⟨W, hWA⟩
    let u : unitary (H →L[ℂ] H) := Unitary.linearIsometryEquiv.symm W
    exact ⟨(u : H →L[ℂ] H), (isComplexUnitary_iff_mem_unitary (u : H →L[ℂ] H)).mpr u.2, hWA⟩

/-- `IsComplexUnitarilyEquiv` is reflexive. -/
@[refl]
theorem IsComplexUnitarilyEquiv.refl (A : H →L[ℂ] H) : IsComplexUnitarilyEquiv A A :=
  isComplexUnitarilyEquiv_iff.mpr ⟨1, isComplexUnitary_one, by simp⟩

/-- `IsComplexUnitarilyEquiv` is symmetric. -/
@[symm]
theorem IsComplexUnitarilyEquiv.symm {A B : H →L[ℂ] H} (h : IsComplexUnitarilyEquiv A B) :
    IsComplexUnitarilyEquiv B A := by
  obtain ⟨W, hW, hWA⟩ := isComplexUnitarilyEquiv_iff.mp h
  refine isComplexUnitarilyEquiv_iff.mpr ⟨ContinuousLinearMap.adjoint W, hW.adjoint, ?_⟩
  calc ContinuousLinearMap.adjoint W * B
      = ContinuousLinearMap.adjoint W * (B * W) * ContinuousLinearMap.adjoint W := by
          rw [mul_assoc, mul_assoc, hW.mul_adjoint_self, mul_one]
    _ = (ContinuousLinearMap.adjoint W * W) * A * ContinuousLinearMap.adjoint W := by
          rw [← hWA]; simp only [mul_assoc]
    _ = A * ContinuousLinearMap.adjoint W := by rw [hW.adjoint_mul_self, one_mul]

/-- `IsComplexUnitarilyEquiv` is transitive. -/
@[trans]
theorem IsComplexUnitarilyEquiv.trans {A B C : H →L[ℂ] H}
    (h₁₂ : IsComplexUnitarilyEquiv A B) (h₂₃ : IsComplexUnitarilyEquiv B C) :
    IsComplexUnitarilyEquiv A C := by
  obtain ⟨W₁, hW₁, h₁⟩ := isComplexUnitarilyEquiv_iff.mp h₁₂
  obtain ⟨W₂, hW₂, h₂⟩ := isComplexUnitarilyEquiv_iff.mp h₂₃
  refine isComplexUnitarilyEquiv_iff.mpr ⟨W₂ * W₁, hW₁.mul hW₂, ?_⟩
  calc (W₂ * W₁) * A = W₂ * (W₁ * A) := by rw [mul_assoc]
    _ = (W₂ * B) * W₁ := by rw [h₁, mul_assoc]
    _ = C * (W₂ * W₁) := by rw [h₂, mul_assoc]

/-- `IsComplexUnitarilyEquiv` is an equivalence relation on `H →L[ℂ] H`. -/
theorem isComplexUnitarilyEquiv_equivalence : Equivalence (IsComplexUnitarilyEquiv (H := H)) :=
  ⟨IsComplexUnitarilyEquiv.refl, IsComplexUnitarilyEquiv.symm, IsComplexUnitarilyEquiv.trans⟩

end ComplexUnitaryDefs

section ComplexUnitaryBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [CompleteSpace E]

/-- `toComplexCLM U` is complex unitary if and only if $U$ is quaternionic unitary. -/
theorem isComplexUnitary_toComplexCLM_iff (U : E →L[ℍᵐᵒᵖ] E) :
    IsComplexUnitary (toComplexCLM U) ↔ IsQuatUnitary U := by
  rw [isComplexUnitary_def, isQuatUnitary_def, adjoint_toComplexCLM, ← toComplexCLM_mul,
    ← toComplexCLM_mul, ← toComplexCLM_one, toComplexCLM_injective.eq_iff,
    toComplexCLM_injective.eq_iff]

/-- Quaternionic unitary equivalence implies complex unitary equivalence of complex
representations. -/
theorem IsQuatUnitarilyEquiv.toComplexCLM {T₁ T₂ : E →L[ℍᵐᵒᵖ] E}
    (h : IsQuatUnitarilyEquiv T₁ T₂) :
    IsComplexUnitarilyEquiv (toComplexCLM T₁) (toComplexCLM T₂) := by
  obtain ⟨U, hU, hUT⟩ := h
  refine isComplexUnitarilyEquiv_iff.mpr
    ⟨Papers.arxiv_2510_19523.toComplexCLM U, (isComplexUnitary_toComplexCLM_iff U).mpr hU, ?_⟩
  rw [← toComplexCLM_mul, ← toComplexCLM_mul, hUT]

end ComplexUnitaryBridge

/-! ### 2. Theorem 5.7: Complex Representation Unitary Equivalence for $B_1^s(\Omega_q)$ -/

section Theorem57

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Module ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [CompleteSpace E]

private noncomputable def conjQuatJNegCLM (W : ComplexRep E →L[ℂ] ComplexRep E) :
    ComplexRep E →L[ℂ] ComplexRep E where
  toFun v := -quatJ (W (quatJ v))
  map_add' u v := by simp only [map_add, neg_add]
  map_smul' c v := by
    simp only [RingHom.id_apply, quatJ.map_smulₛₗ, map_smul, starRingEnd_self_apply, smul_neg]
  cont := (quatJ.continuous.comp (W.continuous.comp quatJ.continuous)).neg

omit [CompleteSpace E] in
private theorem conjQuatJNegCLM_apply (W : ComplexRep E →L[ℂ] ComplexRep E) (v : ComplexRep E) :
    conjQuatJNegCLM W v = -quatJ (W (quatJ v)) :=
  rfl

private theorem norm_conjQuatJNegCLM {W : ComplexRep E →L[ℂ] ComplexRep E}
    (hW : IsComplexUnitary W) (v : ComplexRep E) :
    ‖conjQuatJNegCLM W v‖ = ‖v‖ := by
  rw [conjQuatJNegCLM_apply, norm_neg, quatJ.norm_map, hW.norm_map, quatJ.norm_map]

private theorem iteratedDeriv_comp_clm_end {g : ℂ → ComplexRep E} {Δ : Set ℂ}
    (hΔ : IsOpen Δ) (hg : DifferentiableOn ℂ g Δ) (L : ComplexRep E →L[ℂ] ComplexRep E)
    (k : ℕ) {z : ℂ} (hz : z ∈ Δ) :
    iteratedDeriv k (fun w ↦ L (g w)) z = L (iteratedDeriv k g z) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hgk : DifferentiableAt ℂ (iteratedDeriv k g) z := by
      have han : AnalyticAt ℂ (iteratedDeriv k g) z := by
        rw [iteratedDeriv_eq_iterate]
        exact (hg.analyticOnNhd hΔ).iterated_deriv k z hz
      exact han.differentiableAt
    have heq : iteratedDeriv k (fun w ↦ L (g w)) =ᶠ[𝓝 z] fun w ↦ L (iteratedDeriv k g w) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Δ, hΔ.mem_nhds hz, fun w hw ↦ ih hw⟩
    rw [heq.deriv_eq]
    exact (L.hasFDerivAt.comp_hasDerivAt z hgk.hasDerivAt).deriv

omit [NormSMulClass ℍᵐᵒᵖ E] [CompleteSpace E] in
private theorem rankOneFrame_of_image_ker {T : E →L[ℍᵐᵒᵖ] E} {Δ : Set ℂ} {ψ : ℂ → E}
    (hIm : ∀ ω ∈ Δ, ω.im ≠ 0)
    (hhol : IsRightHolomorphicOn ψ Δ)
    (heig : ∀ ω ∈ Δ, ψ ω ∈ rightEigenspace T (ω : ℍ))
    (hne : ∀ ω ∈ Δ, ψ ω ≠ 0)
    (hrank : ∀ ω ∈ Δ, Module.rank ℍᵐᵒᵖ (cowenDouglasCurve T ω) = (1 : Cardinal)) :
    RightHolomorphicFrame (cowenDouglasCurve T) Δ 1 (fun _ ↦ ψ) := by
  refine ⟨fun _ ↦ hhol, fun ω hω ↦ ?_⟩
  have hliC : LinearIndependent ℂ (fun _ : Fin 1 ↦ ComplexRep.ofQuat (ψ ω)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_one] at hg
    rcases smul_eq_zero.mp hg with hg0 | hψ0
    · exact Fin.eq_zero i ▸ hg0
    · exact absurd (congrArg ComplexRep.toQuat hψ0) (hne ω hω)
  have hliH : LinearIndependent ℍᵐᵒᵖ (fun _ : Fin 1 ↦ ψ ω) :=
    (linearIndependent_quatOp_iff_complex_of_mem_rightEigenspace T (hIm ω hω)
      (fun _ ↦ heig ω hω)).mpr hliC
  refine ⟨hliH, ?_⟩
  have hle : Submodule.span ℍᵐᵒᵖ (Set.range (fun _ : Fin 1 ↦ ψ ω)) ≤ cowenDouglasCurve T ω := by
    rw [Submodule.span_le]
    rintro _ ⟨_, rfl⟩
    rw [SetLike.mem_coe, mem_cowenDouglasCurve_iff, sQuadraticPencil_apply_eq_rightShift_comp_star,
      mem_rightEigenspace_iff.mp (heig ω hω), sub_self, map_zero, smul_zero, sub_self]
  have : FiniteDimensional ℍᵐᵒᵖ (cowenDouglasCurve T ω) :=
    Module.rank_lt_aleph0_iff.mp ((hrank ω hω).trans_lt Cardinal.natCast_lt_aleph0)
  have hfin_span : Module.finrank ℍᵐᵒᵖ
      (Submodule.span ℍᵐᵒᵖ (Set.range (fun _ : Fin 1 ↦ ψ ω))) = 1 := by
    rw [finrank_span_eq_card hliH, Fintype.card_fin]
  have hfin_ker : Module.finrank ℍᵐᵒᵖ (cowenDouglasCurve T ω) = 1 := by
    rw [Module.finrank, hrank ω hω, ← Nat.cast_one, Cardinal.toNat_natCast]
  exact Submodule.eq_of_le_of_finrank_eq hle (hfin_span.trans hfin_ker.symm)

omit [InnerProductSpace ℝ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [CompleteSpace E] in
private theorem clm_eq_of_eqOn_quatClosedSpan_eq_top {F : Set E}
    (hspan : quatClosedSpan F = ⊤) {A B : E →L[ℍᵐᵒᵖ] E}
    (hagree : ∀ x ∈ F, A x = B x) : A = B := by
  have : IsBoundedSMul ℍᵐᵒᵖ E := IsBoundedSMul.of_norm_smul_le fun q x ↦ (norm_smul q x).le
  let D : E →L[ℍᵐᵒᵖ] E := A - B
  have hker_sub : (quatClosedSpan F : Set E) ⊆ {x : E | D x = 0} := by
    rw [quatClosedSpan_def, Submodule.topologicalClosure_coe]
    refine closure_minimal ?_ (isClosed_eq D.continuous continuous_const)
    intro x hx
    refine Submodule.span_induction (fun y hy ↦ sub_eq_zero.mpr (hagree y hy)) (map_zero D)
      (fun _ _ _ _ ha hb ↦ by rw [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, ha, hb, add_zero])
      (fun q _ _ ha ↦ by rw [Set.mem_ofPred_eq] at ha ⊢; rw [D.map_smul, ha, smul_zero]) hx
  ext x
  exact sub_eq_zero.mp (hker_sub (by simp [hspan]) : D x = 0)

private theorem quatClosedSpan_iteratedDeriv_rankOne {Ω_red Δ : Set ℂ} {T : E →L[ℍᵐᵒᵖ] E}
    {γ : ℂ → E} {ω₀ : ℂ} (hΩ_open : IsOpen Ω_red) (hΩ_conn : IsConnected Ω_red)
    (hIm : ∀ ω ∈ Ω_red, ω.im ≠ 0) (hT : IsQuatCowenDouglasRed 1 Ω_red T)
    (hΔ_sub : Δ ⊆ Ω_red) (hΔ_open : IsOpen Δ) (hω₀ : ω₀ ∈ Δ)
    (hγ : RightHolomorphicFrame (cowenDouglasCurve T) Δ 1 (fun _ ↦ γ)) :
    quatClosedSpan (Set.range fun l : ℕ ↦ iteratedRightHolomDeriv l γ ω₀) = ⊤ := by
  have h0 := (hT.isRightHolomorphicCurve hΩ_open hIm).quatClosedSpan_iteratedDeriv_eq_top
    hΩ_open hΩ_conn hT.quatClosedSpan_ker_eq_top hΔ_sub hΔ_open hω₀ hγ
  have hrange : Set.range (fun p : ℕ × Fin 1 ↦ iteratedRightHolomDeriv p.1 γ ω₀) =
      Set.range (fun l : ℕ ↦ iteratedRightHolomDeriv l γ ω₀) := by
    ext x; simp only [Set.mem_range, Prod.exists, Fin.exists_fin_one]
  rwa [← hrange]

/-- Theorem 5.7 (axially reduced domain version): For $T, \widetilde{T} \in
B_1^s(\Omega_{\mathrm{red}})$ on a connected open domain $\Omega_{\mathrm{red}} \subseteq
\mathbb{C} \setminus \mathbb{R}$, $T$ and $\widetilde{T}$ are quaternionic unitarily equivalent
if and only if their complex representations $T_{\mathbb{C}}$ and $\widetilde{T}_{\mathbb{C}}$ are
unitarily equivalent as bounded complex linear operators on $(E)_{\mathbb{C}}$. -/
theorem isQuatUnitarilyEquiv_iff_toComplexCLM_unitarilyEquiv_red
    {Ω_red : Set ℂ} (hΩ_open : IsOpen Ω_red) (hΩ_conn : IsConnected Ω_red)
    (hIm : ∀ ω ∈ Ω_red, ω.im ≠ 0) {T Ttilde : E →L[ℍᵐᵒᵖ] E}
    (hT : IsQuatCowenDouglasRed 1 Ω_red T) (hTtilde : IsQuatCowenDouglasRed 1 Ω_red Ttilde) :
    IsQuatUnitarilyEquiv T Ttilde ↔
      IsComplexUnitarilyEquiv (toComplexCLM T) (toComplexCLM Ttilde) := by
  refine ⟨fun h ↦ h.toComplexCLM, fun hW_eq ↦ ?_⟩
  obtain ⟨W, hW_unit, hWT⟩ := isComplexUnitarilyEquiv_iff.mp hW_eq
  obtain ⟨ω₀, hω₀⟩ := hΩ_conn.nonempty
  obtain ⟨r, hr_pos, hball_sub, γ₀, hγ₀⟩ := hT.exists_rightHolomorphicFrame_ball hΩ_open hIm hω₀
  let Δ : Set ℂ := Metric.ball ω₀ r
  let γ : ℂ → E := γ₀ 0
  have hΔ_open : IsOpen Δ := Metric.isOpen_ball
  have hω₀_Δ : ω₀ ∈ Δ := Metric.mem_ball_self hr_pos
  have hγ : RightHolomorphicFrame (cowenDouglasCurve T) Δ 1 (fun _ ↦ γ) :=
    ⟨fun _ ↦ hγ₀.isRightHolomorphicOn 0, fun ω hω ↦ by
      have hrange : Set.range (fun _ : Fin 1 ↦ γ ω) = Set.range (fun i : Fin 1 ↦ γ₀ i ω) := by
        ext x; simp [γ, Fin.exists_fin_one, eq_comm]
      exact ⟨(hγ₀.linearIndependent hω).comp (fun _ : Fin 1 ↦ (0 : Fin 1))
        fun _ _ _ ↦ Subsingleton.elim _ _, hrange.symm ▸ hγ₀.span_eq hω⟩⟩
  let γtilde : ℂ → E := fun ω ↦ ComplexRep.toQuat (W (ComplexRep.ofQuat (γ ω)))
  have hγ_diff : DifferentiableOn ℂ (fun ω ↦ ComplexRep.ofQuat (γ ω)) Δ :=
    (isRightHolomorphicOn_iff_differentiableOn_ofQuat hΔ_open).mp (hγ.isRightHolomorphicOn 0)
  have hγ_eig : ∀ ω ∈ Δ, γ ω ∈ rightEigenspace T (ω : ℍ) := fun ω hω ↦
    (hγ.isRightHolomorphicSection 0).mem_rightEigenspace hΔ_open hω
  have hγ_ne : ∀ ω ∈ Δ, γ ω ≠ 0 := fun ω hω ↦ (hγ.linearIndependent hω).ne_zero 0
  have hγ_ker : ∀ ω ∈ Δ, (toComplexCLM T - ω • (1 : ComplexRep E →L[ℂ] ComplexRep E))
      (ComplexRep.ofQuat (γ ω)) = 0 := fun ω hω ↦
    LinearMap.mem_ker.mp <| (mem_ker_toComplexCLM_sub_iff T ω _).mpr (hγ_eig ω hω)
  have hW_sub : ∀ (ω : ℂ) (v : ComplexRep E),
      (toComplexCLM Ttilde - ω • (1 : ComplexRep E →L[ℂ] ComplexRep E)) (W v) =
        W ((toComplexCLM T - ω • (1 : ComplexRep E →L[ℂ] ComplexRep E)) v) := fun ω v ↦ by
    simp only [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul]
    congr 1; exact (DFunLike.congr_fun hWT v).symm
  have hγtilde_hol : IsRightHolomorphicOn γtilde Δ :=
    (isRightHolomorphicOn_iff_differentiableOn_ofQuat hΔ_open).mpr fun ω hω ↦
      W.differentiableAt.differentiableWithinAt.comp ω (hγ_diff ω hω) (Set.mapsTo_univ _ _)
  have hγtilde_eig : ∀ ω ∈ Δ, γtilde ω ∈ rightEigenspace Ttilde (ω : ℍ) := fun ω hω ↦ by
    rw [← mem_ker_toComplexCLM_sub_iff Ttilde ω (ComplexRep.ofQuat (γtilde ω)), LinearMap.mem_ker]
    change (toComplexCLM Ttilde - ω • (1 : ComplexRep E →L[ℂ] ComplexRep E))
        (W (ComplexRep.ofQuat (γ ω))) = 0
    rw [hW_sub, hγ_ker ω hω, map_zero]
  have hγtilde_ne : ∀ ω ∈ Δ, γtilde ω ≠ 0 := fun ω hω h0 ↦
    hγ_ne ω hω <| norm_eq_zero.mp <| by
      calc ‖γ ω‖ = ‖W (ComplexRep.ofQuat (γ ω))‖ := by
            rw [hW_unit.norm_map, ComplexRep.norm_ofQuat]
        _ = ‖γtilde ω‖ := (ComplexRep.norm_toQuat (W (ComplexRep.ofQuat (γ ω)))).symm
        _ = 0 := by rw [h0, norm_zero]
  have hγtilde : RightHolomorphicFrame (cowenDouglasCurve Ttilde) Δ 1 (fun _ ↦ γtilde) :=
    rankOneFrame_of_image_ker (fun ω hω ↦ hIm ω (hball_sub hω))
      hγtilde_hol hγtilde_eig hγtilde_ne (fun ω hω ↦ hTtilde.rank_ker_eq (hball_sub hω))
  let Ψ : ComplexRep E →L[ℂ] ComplexRep E := conjQuatJNegCLM W
  let ψ : ℂ → E := fun ω ↦ ComplexRep.toQuat (Ψ (ComplexRep.ofQuat (γ ω)))
  have hψ_hol : IsRightHolomorphicOn ψ Δ :=
    (isRightHolomorphicOn_iff_differentiableOn_ofQuat hΔ_open).mpr fun ω hω ↦
      Ψ.differentiableAt.differentiableWithinAt.comp ω (hγ_diff ω hω) (Set.mapsTo_univ _ _)
  have hψ_eig : ∀ ω ∈ Δ, ψ ω ∈ rightEigenspace Ttilde (ω : ℍ) := fun ω hω ↦ by
    rw [← mem_ker_toComplexCLM_sub_iff Ttilde ω (ComplexRep.ofQuat (ψ ω)), LinearMap.mem_ker]
    change (toComplexCLM Ttilde - ω • (1 : ComplexRep E →L[ℂ] ComplexRep E))
        (-quatJ (W (quatJ (ComplexRep.ofQuat (γ ω))))) = 0
    rw [map_neg, neg_eq_zero]
    have hker₁ : (toComplexCLM T - star ω • (1 : ComplexRep E →L[ℂ] ComplexRep E))
        (quatJ (ComplexRep.ofQuat (γ ω))) = 0 := by
      rw [← quatJ_sub_smul, hγ_ker ω hω, map_zero]
    have hconj := quatJ_sub_smul Ttilde (star ω) (W (quatJ (ComplexRep.ofQuat (γ ω))))
    rw [star_star, hW_sub, hker₁, map_zero, map_zero] at hconj
    exact hconj.symm
  have hψ_ne : ∀ ω ∈ Δ, ψ ω ≠ 0 := fun ω hω h0 ↦
    hγ_ne ω hω <| norm_eq_zero.mp <| by
      calc ‖γ ω‖ = ‖Ψ (ComplexRep.ofQuat (γ ω))‖ := by
            rw [norm_conjQuatJNegCLM hW_unit, ComplexRep.norm_ofQuat]
        _ = ‖ψ ω‖ := (ComplexRep.norm_toQuat (Ψ (ComplexRep.ofQuat (γ ω)))).symm
        _ = 0 := by rw [h0, norm_zero]
  have hψ : RightHolomorphicFrame (cowenDouglasCurve Ttilde) Δ 1 (fun _ ↦ ψ) :=
    rankOneFrame_of_image_ker (fun ω hω ↦ hIm ω (hball_sub hω))
      hψ_hol hψ_eig hψ_ne (fun ω hω ↦ hTtilde.rank_ker_eq (hball_sub hω))
  obtain ⟨f, hf_diff, _, hf_eq⟩ := exists_holomorphic_scale_of_rankOne_frames
    hΔ_open (fun ω hω ↦ hIm ω (hball_sub hω)) hγtilde hψ
  have hf_norm : ∀ ω ∈ Δ, ‖f ω‖ = 1 := fun ω hω ↦ by
    have hψ_norm : ‖ψ ω‖ = ‖f ω‖ * ‖γtilde ω‖ := by
      rw [hf_eq ω hω, norm_smul, norm_op]
      congr 1
      simpa only [Quaternion.sliceEmbed_imI] using
        Quaternion.norm_sliceEmbed Quaternion.imI_mem_imaginaryUnitSphere (f ω)
    have heq_norm : ‖ψ ω‖ = ‖γtilde ω‖ :=
      calc ‖ψ ω‖ = ‖Ψ (ComplexRep.ofQuat (γ ω))‖ :=
            ComplexRep.norm_toQuat (Ψ (ComplexRep.ofQuat (γ ω)))
        _ = ‖ComplexRep.ofQuat (γ ω)‖ := norm_conjQuatJNegCLM hW_unit _
        _ = ‖W (ComplexRep.ofQuat (γ ω))‖ := (hW_unit.norm_map _).symm
        _ = ‖γtilde ω‖ := (ComplexRep.norm_toQuat (W (ComplexRep.ofQuat (γ ω)))).symm
    have hpos : 0 < ‖γtilde ω‖ := norm_pos_iff.mpr (hγtilde_ne ω hω)
    nlinarith
  obtain ⟨θ₀, _, hθ₀⟩ := exists_phase_of_differentiableOn_norm_eq_one
    hΔ_open (convex_ball ω₀ r).isPreconnected hf_diff hf_norm
  let phase : ℂ := Complex.exp ((θ₀ : ℂ) * Complex.I)
  have hΨ_eq : ∀ ω ∈ Δ, Ψ (ComplexRep.ofQuat (γ ω)) = phase • ComplexRep.ofQuat (γtilde ω) :=
    fun ω hω ↦ by
      have h1 := congrArg ComplexRep.ofQuat (hf_eq ω hω)
      rwa [ComplexRep.ofQuat_op_smul_coeComplex, hθ₀ ω hω] at h1
  let v : ℕ → ComplexRep E := fun l ↦ ComplexRep.ofQuat (iteratedRightHolomDeriv l γ ω₀)
  let vtilde : ℕ → ComplexRep E := fun l ↦ ComplexRep.ofQuat (iteratedRightHolomDeriv l γtilde ω₀)
  have hWv : ∀ l : ℕ, W (v l) = vtilde l := fun l ↦ by
    have h1 := iteratedDeriv_comp_clm_end hΔ_open hγ_diff W l hω₀_Δ
    simpa only [v, vtilde, ofQuat_iteratedRightHolomDeriv] using h1.symm
  have hΨv : ∀ l : ℕ, Ψ (v l) = phase • vtilde l := fun l ↦ by
    have hev : (fun ω ↦ Ψ (ComplexRep.ofQuat (γ ω))) =ᶠ[𝓝 ω₀]
        (fun ω ↦ phase • ComplexRep.ofQuat (γtilde ω)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Δ, hΔ_open.mem_nhds hω₀_Δ, hΨ_eq⟩
    have h2 : iteratedDeriv l (fun ω ↦ Ψ (ComplexRep.ofQuat (γ ω))) ω₀ =
        phase • iteratedDeriv l (fun ω ↦ ComplexRep.ofQuat (γtilde ω)) ω₀ := by
      rw [hev.iteratedDeriv_eq l, iteratedDeriv_fun_const_smul_field]
    rw [iteratedDeriv_comp_clm_end hΔ_open hγ_diff Ψ l hω₀_Δ] at h2
    simpa only [v, vtilde, ofQuat_iteratedRightHolomDeriv] using h2
  have hW_quatJ : ∀ l : ℕ, W (quatJ (v l)) = star phase • quatJ (vtilde l) := fun l ↦ by
    have h2 := congrArg quatJ (neg_eq_iff_eq_neg.mp (hΨv l : -quatJ (W (quatJ (v l))) = _))
    rw [quatJ_quatJ, map_neg, quatJ.map_smulₛₗ, starRingEnd_apply] at h2
    exact neg_inj.mp h2
  let u : ℂ := Complex.exp (((θ₀ / 2 : ℝ) : ℂ) * Complex.I)
  have hu_star_mul_self : star u * u = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
  have hu_mul_u : u * u = phase := by
    dsimp only [u, phase]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hstar_u_mul : star u * star u = star phase := by rw [← star_mul, hu_mul_u]
  let γstar : ℂ → E := fun ω ↦ γtilde ω <• (u : ℍ)
  have hγstar_hol : IsRightHolomorphicOn γstar Δ :=
    (hγtilde.isRightHolomorphicOn 0).op_smul_coeComplex hΔ_open (differentiableOn_const u)
  have hγstar_eig : ∀ ω ∈ Δ, γstar ω ∈ rightEigenspace Ttilde (ω : ℍ) := fun ω hω ↦ by
    rw [mem_rightEigenspace_iff]
    have hcomm : (ω : ℍ) * (u : ℍ) = (u : ℍ) * (ω : ℍ) := by
      rw [← Quaternion.coeComplex_mul, mul_comm ω u, Quaternion.coeComplex_mul]
    calc Ttilde (γtilde ω <• (u : ℍ)) = (Ttilde (γtilde ω)) <• (u : ℍ) := Ttilde.map_smul _ _
      _ = (γtilde ω <• (ω : ℍ)) <• (u : ℍ) := by rw [mem_rightEigenspace_iff.mp (hγtilde_eig ω hω)]
      _ = γtilde ω <• ((ω : ℍ) * (u : ℍ)) := by rw [← mul_smul, ← op_mul]
      _ = γtilde ω <• ((u : ℍ) * (ω : ℍ)) := by rw [hcomm]
      _ = (γtilde ω <• (u : ℍ)) <• (ω : ℍ) := by rw [← mul_smul, ← op_mul]
  have hγstar_ne : ∀ ω ∈ Δ, γstar ω ≠ 0 := fun ω hω h0 ↦ by
    have hu_norm : ‖(u : ℍ)‖ = 1 := by
      have h1 : ‖(u : ℍ)‖ = ‖u‖ := by
        simpa only [Quaternion.sliceEmbed_imI] using
          Quaternion.norm_sliceEmbed Quaternion.imI_mem_imaginaryUnitSphere u
      rw [h1, Complex.norm_exp_ofReal_mul_I]
    have hnorm : ‖γstar ω‖ = ‖γtilde ω‖ := by
      change ‖γtilde ω <• (u : ℍ)‖ = ‖γtilde ω‖
      rw [norm_smul, norm_op, hu_norm, one_mul]
    rw [h0, norm_zero, eq_comm, norm_eq_zero] at hnorm
    exact hγtilde_ne ω hω hnorm
  have hγstar : RightHolomorphicFrame (cowenDouglasCurve Ttilde) Δ 1 (fun _ ↦ γstar) :=
    rankOneFrame_of_image_ker (fun ω hω ↦ hIm ω (hball_sub hω))
      hγstar_hol hγstar_eig hγstar_ne (fun ω hω ↦ hTtilde.rank_ker_eq (hball_sub hω))
  have hderiv_star : ∀ l : ℕ,
      ComplexRep.ofQuat (iteratedRightHolomDeriv l γstar ω₀) = u • vtilde l := fun l ↦ by
    have hfun : (fun ω ↦ ComplexRep.ofQuat (γstar ω)) = fun ω ↦ u • ComplexRep.ofQuat (γtilde ω) :=
      funext fun ω ↦ ComplexRep.ofQuat_op_smul_coeComplex (γtilde ω) u
    rw [ofQuat_iteratedRightHolomDeriv, hfun, iteratedDeriv_fun_const_smul_field]; rfl
  have hinner_eq : ∀ l k : ℕ,
      quatInner (iteratedRightHolomDeriv l γstar ω₀) (iteratedRightHolomDeriv k γstar ω₀) =
        quatInner (iteratedRightHolomDeriv l γ ω₀) (iteratedRightHolomDeriv k γ ω₀) :=
    fun l k ↦ by
      rw [quatInner_eq_ofComplex_inner, quatInner_eq_ofComplex_inner]
      have hc₁ : ⟪ComplexRep.ofQuat (iteratedRightHolomDeriv k γstar ω₀),
            ComplexRep.ofQuat (iteratedRightHolomDeriv l γstar ω₀)⟫_ℂ = ⟪v k, v l⟫_ℂ := by
        rw [hderiv_star k, hderiv_star l, inner_smul_left, inner_smul_right, starRingEnd_apply,
          ← mul_assoc, hu_star_mul_self, one_mul, ← hWv k, ← hWv l, hW_unit.inner_map]
      have hc₂ : ⟪ComplexRep.ofQuat (iteratedRightHolomDeriv l γstar ω₀),
            quatJ (ComplexRep.ofQuat (iteratedRightHolomDeriv k γstar ω₀))⟫_ℂ =
          ⟪v l, quatJ (v k)⟫_ℂ := by
        rw [hderiv_star l, hderiv_star k, quatJ.map_smulₛₗ, starRingEnd_apply, inner_smul_left,
          inner_smul_right, starRingEnd_apply, ← mul_assoc, hstar_u_mul, ← inner_smul_right,
          ← hW_quatJ k, ← hWv l, hW_unit.inner_map]
      rw [hc₁, hc₂]
  have hspan_γ : quatClosedSpan (Set.range fun l : ℕ ↦ iteratedRightHolomDeriv l γ ω₀) = ⊤ :=
    quatClosedSpan_iteratedDeriv_rankOne hΩ_open hΩ_conn hIm hT hball_sub hΔ_open hω₀_Δ hγ
  have hspan_γstar :
      quatClosedSpan (Set.range fun l : ℕ ↦ iteratedRightHolomDeriv l γstar ω₀) = ⊤ :=
    quatClosedSpan_iteratedDeriv_rankOne hΩ_open hΩ_conn hIm hTtilde hball_sub hΔ_open hω₀_Δ hγstar
  obtain ⟨U, ⟨hU_unit, hU_deriv⟩, _⟩ :=
    existsUnique_quatUnitary_of_quatInner_eq hspan_γ hspan_γstar hinner_eq
  refine ⟨U, hU_unit, clm_eq_of_eqOn_quatClosedSpan_eq_top hspan_γ ?_⟩
  rintro _ ⟨l, rfl⟩
  have hsec₁ := hγ.isRightHolomorphicSection 0
  have hsec₂ := hγstar.isRightHolomorphicSection 0
  cases l with
  | zero =>
    simp only [mul_apply_eq_comp, iteratedRightHolomDeriv_zero]
    rw [hsec₁.mem_rightEigenspace hΔ_open hω₀_Δ, U.map_smul,
      show γ ω₀ = iteratedRightHolomDeriv 0 γ ω₀ from rfl, hU_deriv 0,
      iteratedRightHolomDeriv_zero, hsec₂.mem_rightEigenspace hΔ_open hω₀_Δ]
  | succ m =>
    simp only [mul_apply_eq_comp]
    rw [hsec₁.apply_iteratedRightHolomDeriv_succ hΔ_open m hω₀_Δ, map_add, U.map_smul,
      show U (((m + 1 : ℕ) : ℝ) • iteratedRightHolomDeriv m γ ω₀) =
        ((m + 1 : ℕ) : ℝ) • U (iteratedRightHolomDeriv m γ ω₀) from by
          have hreal : ∀ (r : ℝ) (x : E), x <• (r : ℍ) = r • x := fun r x ↦ by
            rw [show (r : ℍ) = r • (1 : ℍ) from Algebra.algebraMap_eq_smul_one r,
              op_smul, smul_assoc, op_one, one_smul]
          rw [← hreal, U.map_smul, hreal],
      hU_deriv (m + 1), hU_deriv m,
      ← hsec₂.apply_iteratedRightHolomDeriv_succ hΔ_open m hω₀_Δ]

/-- Theorem 5.7: Two operators $T, \widetilde{T} \in B_1^s(\Omega_q)$ on a connected axially
symmetric open domain $\Omega_q \subseteq \mathbb{H} \setminus \mathbb{R}$ are quaternionic
unitarily equivalent if and only if their complex representations $T_{\mathbb{C}}$ and
$\widetilde{T}_{\mathbb{C}}$ are unitarily equivalent as bounded complex linear operators on
$(E)_{\mathbb{C}}$. -/
theorem isQuatUnitarilyEquiv_iff_toComplexCLM_unitarilyEquiv
    {Ω_q : Set ℍ} (hΩ_sym : Quaternion.IsAxiallySymmetric Ω_q) (hΩ_open : IsOpen Ω_q)
    (hΩ_conn : IsConnected Ω_q) (hΩ_im : ∀ ω ∈ Ω_q, ω.im ≠ 0) {T Ttilde : E →L[ℍᵐᵒᵖ] E}
    (hT : IsQuatCowenDouglas 1 Ω_q T) (hTtilde : IsQuatCowenDouglas 1 Ω_q Ttilde) :
    IsQuatUnitarilyEquiv T Ttilde ↔
      IsComplexUnitarilyEquiv (toComplexCLM T) (toComplexCLM Ttilde) := by
  have hdisj : Disjoint Ω_q (Set.range ((↑) : ℝ → ℍ)) :=
    Set.disjoint_left.mpr fun q hq ⟨r, hr⟩ ↦ hΩ_im q hq (hr ▸ Quaternion.im_coe r)
  exact isQuatUnitarilyEquiv_iff_toComplexCLM_unitarilyEquiv_red
    (isOpen_axiallyReducedSet hΩ_open hdisj) (isConnected_axiallyReducedSet hΩ_conn)
    (fun ω hω ↦ (axiallyReducedSet_subset_upperHalfPlane hdisj hω).ne')
    ((isQuatCowenDouglas_iff_red hΩ_sym T).mp hT)
    ((isQuatCowenDouglas_iff_red hΩ_sym Ttilde).mp hTtilde)

end Theorem57

end Papers.arxiv_2510_19523
