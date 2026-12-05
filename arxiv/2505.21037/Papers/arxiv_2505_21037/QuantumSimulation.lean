module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palle E. T. Jorgensen, James Tian,
   "Factorization of positive definite kernels. Correspondences: $C^{*}$-algebraic and operator
   valued context vs scalar valued kernels", arXiv:2505.21037, https://arxiv.org/abs/2505.21037.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Stinespring
public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.CompletelyPositive
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Papers.arxiv_2505_21037.Domination
public import Papers.arxiv_2505_21037.Factorization

import PaperLib.Analysis.InnerProductSpace.BlockOperator
import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.Bimodule
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.OperatorIdeal.Carrier

/-!
# Irreducibility, Generalized Pure States, and Quantum Channel Simulation

This module formalizes Corollary 6, Remark 7, Corollary 8, and Remark 9 in
Section 3 of Jorgensen and Tian, *"Factorization of positive definite kernels. Correspondences:
$C^{*}$-algebraic and operator valued context vs scalar valued kernels"* (`arXiv:2505.21037`),
together with minimal-factorization transport of Theorem 4 and noncommutative $B(\mathbb{C}^2)$
counterexamples and witnesses, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_21037.isIrreducible_iff_of_minimal`,
  `Papers.arxiv_2505_21037.le_iff_exists_commutant_op_of_minimal`,
  `Papers.arxiv_2505_21037.existsUnique_commutant_op_of_minimal`: transport of irreducibility
  and Theorem 4 along `minimalEquiv` to arbitrary minimal factorizations.
* `Papers.arxiv_2505_21037.KernelSet.ne_zero_iff_nontrivial_rkhs`,
  `Papers.arxiv_2505_21037.KernelSet.rep_toNonUnitalStarAlgHom_ne_zero_iff`,
  `Papers.arxiv_2505_21037.KernelSet.irreducible_rep_tfae`,
  `Papers.arxiv_2505_21037.irreducible_of_minimal_tfae`: non-degeneracy characterizations and
  the sharp repaired Corollary 6 equivalence between irreducibility of $\pi_L$, scalar
  attenuation $K = c \bullet L$ ($0 \le c \le 1$), and scalar Radon--Nikodym derivative.
* `Papers.arxiv_2505_21037.KernelSet.generalizedState`,
  `Papers.arxiv_2505_21037.KernelSet.posSemidef_generalizedState_of_nonneg`,
  `Papers.arxiv_2505_21037.KernelSet.matrixPosSemidef_generalizedState_of_nonneg`: Remark 7
  generalized state $\Phi_K(a)(s, t) = K(s, t)(a)$ and operator/matrix positive definiteness for
  $a \ge 0$.
* `Papers.arxiv_2505_21037.idMatrixKernel`,
  `Papers.arxiv_2505_21037.isIrreducible_rep_idMatrixKernel`,
  `Papers.arxiv_2505_21037.counterexample_cor6_unbounded_scalar`,
  `Papers.arxiv_2505_21037.counterexample_cor6_zero_kernel`: $B(\mathbb{C}^2)$ witnesses
  confirming the sharpness of the `[0, 1]` scalar bound and `L ≠ 0` hypothesis in Corollary 6.
* `Papers.arxiv_2505_21037.quantumEffectCP`,
  `Papers.arxiv_2505_21037.quantumEffectTraceClass`,
  `Papers.arxiv_2505_21037.operatorTrace_quantumEffectCP_le`,
  `Papers.arxiv_2505_21037.isTraceClassCP_quantumEffectTraceClass`,
  `Papers.arxiv_2505_21037.traceClassTraceCLM_quantumEffectTraceClass_le`,
  `Papers.arxiv_2505_21037.KernelSet.quantum_channel_simulation`,
  `Papers.arxiv_2505_21037.quantum_channel_simulation`: Corollary 8
  quantum-effect post-processing $\Phi(T) = A^{1/2} T A^{1/2}$ on $B(\mathscr{L}_L)$ and its
  trace-class completely positive trace-nonincreasing predual.
* `Papers.arxiv_2505_21037.quantumEffectCP_mapsTo_range_iff`,
  `Papers.arxiv_2505_21037.quantumEffectCP_mapsTo_range_of_isIrreducible`,
  `Papers.arxiv_2505_21037.counterexample_cor8_codomain_not_in_range`: exact range-invariance
  criterion $\Phi(\pi_L(\mathfrak{A})) \subseteq \pi_L(\mathfrak{A})$ iff
  $A \in \pi_L(\mathfrak{A})$, irreducible range preservation (Remark 9), and reducible
  $B(\mathbb{C}^2)$ counterexample.
* `Papers.arxiv_2505_21037.exists_nontrivial_nonscalar_domination_witness`: joint
  satisfiability witness with non-scalar $A = \frac{1}{2} I \oplus \frac{1}{4} I$ over
  $B(\mathbb{C}^2)$ verifying Theorem 4 and Corollary 8 simultaneously.

## Source correspondence

* `gpd.tex`, Section 3:
  - Corollary 6 (lines 379–387): `KernelSet.irreducible_rep_tfae`,
    `irreducible_of_minimal_tfae`, `counterexample_cor6_unbounded_scalar`,
    `counterexample_cor6_zero_kernel`.
  - Remark 7 (lines 389–425): `KernelSet.generalizedState`,
    `KernelSet.posSemidef_generalizedState_of_nonneg`,
    `KernelSet.matrixPosSemidef_generalizedState_of_nonneg`.
  - Corollary 8 (`\label{cor:8}`, lines 427–457) and Remark 9 (lines 459–502):
    `quantumEffectCP`, `quantumEffectTraceClass`, `KernelSet.quantum_channel_simulation`,
    `quantum_channel_simulation`, `quantumEffectCP_mapsTo_range_iff`,
    `quantumEffectCP_mapsTo_range_of_isIrreducible`,
    `counterexample_cor8_codomain_not_in_range`.

## Formalization Notes

* In Corollary 6 (`gpd.tex` lines 379–387), item (2) writes $K \le L \iff K = \lambda L$ for
  arbitrary $\lambda \in \mathbb{C}$ and omits $L \neq 0$; `counterexample_cor6_unbounded_scalar`
  and `counterexample_cor6_zero_kernel` on $B(\mathbb{C}^2)$ show that the sharp equivalence
  requires $L \neq 0$ and $\lambda \in [0, 1]$.
* In Corollary 8 (`gpd.tex` line 445), the codomain of $\Phi(T) = A^{1/2} T A^{1/2}$ is written
  as $\pi_L(\mathfrak{A})$; `quantumEffectCP_mapsTo_range_iff` and
  `counterexample_cor8_codomain_not_in_range` show that $\Phi$ maps $\pi_L(\mathfrak{A})$ into
  $B(\mathscr{L}_L)$, and lands in $\pi_L(\mathfrak{A})$ iff $A \in \pi_L(\mathfrak{A})$.
-/

public section

noncomputable section

open ComplexConjugate ContinuousLinearMap InnerProductSpace
open scoped ComplexOrder InnerProduct NNReal

namespace Papers.arxiv_2505_21037

/-! ### Unitary conjugation and minimal-factorization transport of Theorem 4 -/

section MinimalTransport

universe r r₁ r₂

section ConjLIE

section ConjLIEBasic

variable {E : Type r₁} {F : Type r₂}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private def conjLIE (U : E ≃ₗᵢ[ℂ] F) (T : E →L[ℂ] E) : F →L[ℂ] F :=
  (U : E →L[ℂ] F) ∘L T ∘L (U.symm : F →L[ℂ] E)

private lemma conjLIE_apply (U : E ≃ₗᵢ[ℂ] F) (T : E →L[ℂ] E) (y : F) :
    conjLIE U T y = U (T (U.symm y)) := by
  simp [conjLIE]

private lemma conjLIE_symm_conjLIE (U : E ≃ₗᵢ[ℂ] F) (T : E →L[ℂ] E) :
    conjLIE U.symm (conjLIE U T) = T := by
  ext x; simp [conjLIE_apply]

private lemma conjLIE_conjLIE_symm (U : E ≃ₗᵢ[ℂ] F) (S : F →L[ℂ] F) :
    conjLIE U (conjLIE U.symm S) = S := by
  ext y; simp [conjLIE_apply]

private lemma conjLIE_mul (U : E ≃ₗᵢ[ℂ] F) (T₁ T₂ : E →L[ℂ] E) :
    conjLIE U (T₁ * T₂) = conjLIE U T₁ * conjLIE U T₂ := by
  ext y; simp [conjLIE_apply, mul_apply_eq_comp]

private lemma conjLIE_one (U : E ≃ₗᵢ[ℂ] F) : conjLIE U 1 = 1 := by
  ext y; simp [conjLIE_apply]

private lemma conjLIE_zero (U : E ≃ₗᵢ[ℂ] F) : conjLIE U 0 = 0 := by
  ext y; simp [conjLIE_apply]

private lemma conjLIE_sub (U : E ≃ₗᵢ[ℂ] F) (T₁ T₂ : E →L[ℂ] E) :
    conjLIE U (T₁ - T₂) = conjLIE U T₁ - conjLIE U T₂ := by
  ext y; simp [conjLIE_apply]

private lemma conjLIE_smul (U : E ≃ₗᵢ[ℂ] F) (z : ℂ) (T : E →L[ℂ] E) :
    conjLIE U (z • T) = z • conjLIE U T := by
  ext y; simp [conjLIE_apply]

private lemma lie_symm_intertwine (U : E ≃ₗᵢ[ℂ] F) {T₁ : E →L[ℂ] E} {T₂ : F →L[ℂ] F}
    (hU : ∀ x, U (T₁ x) = T₂ (U x)) (y : F) :
    U.symm (T₂ y) = T₁ (U.symm y) := by
  apply U.injective
  rw [U.apply_symm_apply, hU, U.apply_symm_apply]

end ConjLIEBasic

section ConjLIEComplete

variable {E : Type r₁} {F : Type r₂}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private lemma adjoint_toContinuousLinearMap_lie (U : E ≃ₗᵢ[ℂ] F) :
    (U : E →L[ℂ] F)† = (U.symm : F →L[ℂ] E) := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  calc ⟪(U : E →L[ℂ] F) x, y⟫_ℂ
      = ⟪U x, U (U.symm y)⟫_ℂ := by simp
    _ = ⟪x, U.symm y⟫_ℂ := U.inner_map_map x (U.symm y)
    _ = ⟪x, (U.symm : F →L[ℂ] E) y⟫_ℂ := rfl

private lemma conjLIE_adjoint (U : E ≃ₗᵢ[ℂ] F) (T : E →L[ℂ] E) :
    (conjLIE U T)† = conjLIE U (T†) := by
  simp only [conjLIE, ContinuousLinearMap.adjoint_comp, adjoint_toContinuousLinearMap_lie,
    LinearIsometryEquiv.symm_symm, ContinuousLinearMap.comp_assoc]

private lemma conjLIE_isPositive_iff (U : E ≃ₗᵢ[ℂ] F) (T : E →L[ℂ] E) :
    (conjLIE U T).IsPositive ↔ T.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff', ContinuousLinearMap.isPositive_iff']
  constructor
  · rintro ⟨hsa, hnn⟩
    refine ⟨?_, fun x ↦ ?_⟩
    · have h1 : (conjLIE U T)† = conjLIE U T := by
        rw [← ContinuousLinearMap.star_eq_adjoint]
        exact hsa.star_eq
      rw [conjLIE_adjoint] at h1
      have hT : T† = T := by
        simpa only [conjLIE_symm_conjLIE] using congrArg (conjLIE U.symm) h1
      rwa [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    · simpa only [conjLIE_apply, LinearIsometryEquiv.symm_apply_apply,
        LinearIsometryEquiv.inner_map_map] using hnn (U x)
  · rintro ⟨hsa, hnn⟩
    refine ⟨?_, fun y ↦ ?_⟩
    · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, conjLIE_adjoint]
      have hT : T† = T := by
        rw [← ContinuousLinearMap.star_eq_adjoint]
        exact hsa.star_eq
      rw [hT]
    · have hinner : ⟪conjLIE U T y, y⟫_ℂ = ⟪T (U.symm y), U.symm y⟫_ℂ := by
        calc ⟪conjLIE U T y, y⟫_ℂ
            = ⟪U (T (U.symm y)), U (U.symm y)⟫_ℂ := by simp [conjLIE_apply]
          _ = ⟪T (U.symm y), U.symm y⟫_ℂ := U.inner_map_map _ _
      rw [hinner]
      exact hnn (U.symm y)

private lemma conjLIE_nonneg_iff (U : E ≃ₗᵢ[ℂ] F) (T : E →L[ℂ] E) :
    0 ≤ conjLIE U T ↔ 0 ≤ T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.nonneg_iff_isPositive]
  exact conjLIE_isPositive_iff U T

private lemma conjLIE_le_one_iff (U : E ≃ₗᵢ[ℂ] F) (T : E →L[ℂ] E) :
    conjLIE U T ≤ 1 ↔ T ≤ 1 := by
  rw [← sub_nonneg (b := conjLIE U T), ← sub_nonneg (b := T), ← conjLIE_one U, ← conjLIE_sub U]
  exact conjLIE_nonneg_iff U (1 - T)

private lemma conjLIE_mem_commutant_iff {A : Type*} [CStarAlgebra A]
    {π₁ : A →⋆ₐ[ℂ] (E →L[ℂ] E)} {π₂ : A →⋆ₐ[ℂ] (F →L[ℂ] F)} (U : E ≃ₗᵢ[ℂ] F)
    (hU : ∀ a x, U (π₁ a x) = π₂ a (U x)) (T : E →L[ℂ] E) :
    conjLIE U T ∈ π₂.toNonUnitalStarAlgHom.commutant ↔
      T ∈ π₁.toNonUnitalStarAlgHom.commutant := by
  have hrep : ∀ a : A, conjLIE U (π₁ a) = π₂ a := fun a ↦ by
    ext y
    simp only [conjLIE_apply, hU a (U.symm y), LinearIsometryEquiv.apply_symm_apply]
  rw [NonUnitalStarAlgHom.mem_commutant_iff, NonUnitalStarAlgHom.mem_commutant_iff]
  constructor
  · intro h a
    have h1 : conjLIE U T * π₂ a = π₂ a * conjLIE U T := h a
    rw [← hrep a, ← conjLIE_mul, ← conjLIE_mul] at h1
    have h2 : conjLIE U.symm (conjLIE U (T * π₁ a)) = conjLIE U.symm (conjLIE U (π₁ a * T)) :=
      congrArg (conjLIE U.symm) h1
    rwa [conjLIE_symm_conjLIE, conjLIE_symm_conjLIE] at h2
  · intro h a
    change conjLIE U T * π₂ a = π₂ a * conjLIE U T
    rw [← hrep a, ← conjLIE_mul, ← conjLIE_mul]
    exact congrArg (conjLIE U) (h a)

private lemma isIrreducible_iff_of_intertwiner {A : Type*} [CStarAlgebra A]
    {π₁ : A →⋆ₐ[ℂ] (E →L[ℂ] E)} {π₂ : A →⋆ₐ[ℂ] (F →L[ℂ] F)} (U : E ≃ₗᵢ[ℂ] F)
    (hU : ∀ a x, U (π₁ a x) = π₂ a (U x)) :
    π₁.IsIrreducible ↔ π₂.IsIrreducible := by
  have hrep : ∀ a : A, conjLIE U (π₁ a) = π₂ a := fun a ↦ by
    ext y
    simp only [conjLIE_apply, hU a (U.symm y), LinearIsometryEquiv.apply_symm_apply]
  rw [StarAlgHom.isIrreducible_iff, StarAlgHom.isIrreducible_iff,
    NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot,
    NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot]
  have hne : π₁.toNonUnitalStarAlgHom ≠ 0 ↔ π₂.toNonUnitalStarAlgHom ≠ 0 := by
    refine not_congr ⟨fun h1 ↦ NonUnitalStarAlgHom.ext fun a ↦ ?_,
        fun h2 ↦ NonUnitalStarAlgHom.ext fun a ↦ ?_⟩
    · have ha : π₁ a = 0 := by
        simpa using congrArg (fun f : A →⋆ₙₐ[ℂ] (E →L[ℂ] E) ↦ f a) h1
      rw [NonUnitalStarAlgHom.zero_apply]
      change π₂ a = 0
      rw [← hrep a, ha, conjLIE_zero]
    · have ha : π₂ a = 0 := by
        simpa using congrArg (fun f : A →⋆ₙₐ[ℂ] (F →L[ℂ] F) ↦ f a) h2
      rw [NonUnitalStarAlgHom.zero_apply]
      change π₁ a = 0
      have h0 := congrArg (conjLIE U.symm) ((hrep a).trans ha)
      simpa only [conjLIE_symm_conjLIE, conjLIE_zero] using h0
  have hbot : π₁.toNonUnitalStarAlgHom.commutant = ⊥ ↔
      π₂.toNonUnitalStarAlgHom.commutant = ⊥ := by
    constructor
    · intro h1
      refine le_antisymm (fun S hS ↦ ?_) bot_le
      have hT : conjLIE U.symm S ∈ π₁.toNonUnitalStarAlgHom.commutant := by
        rw [← conjLIE_mem_commutant_iff U hU, conjLIE_conjLIE_symm]
        exact hS
      rw [h1, VonNeumannAlgebra.mem_bot] at hT
      obtain ⟨z, hz⟩ := hT
      rw [VonNeumannAlgebra.mem_bot]
      refine ⟨z, ?_⟩
      have hconj := congrArg (conjLIE U) hz
      rw [conjLIE_conjLIE_symm, Algebra.algebraMap_eq_smul_one, conjLIE_smul, conjLIE_one]
        at hconj
      simpa only [Algebra.algebraMap_eq_smul_one] using hconj
    · intro h2
      refine le_antisymm (fun T hT ↦ ?_) bot_le
      have hS : conjLIE U T ∈ π₂.toNonUnitalStarAlgHom.commutant :=
        (conjLIE_mem_commutant_iff U hU T).mpr hT
      rw [h2, VonNeumannAlgebra.mem_bot] at hS
      obtain ⟨z, hz⟩ := hS
      rw [VonNeumannAlgebra.mem_bot]
      refine ⟨z, ?_⟩
      have hconj := congrArg (conjLIE U.symm) hz
      rw [conjLIE_symm_conjLIE, Algebra.algebraMap_eq_smul_one, conjLIE_smul, conjLIE_one]
        at hconj
      simpa only [Algebra.algebraMap_eq_smul_one] using hconj
  exact and_congr hne hbot

end ConjLIEComplete

private lemma lie_conj_comp_adjoint_self {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    (U₁ : E₁ ≃ₗᵢ[ℂ] F₁) (U₂ : E₂ ≃ₗᵢ[ℂ] F₂) (D : E₂ →L[ℂ] E₁) :
    ((U₁ : E₁ →L[ℂ] F₁) ∘L D ∘L (U₂.symm : F₂ →L[ℂ] E₂))† ∘L
      ((U₁ : E₁ →L[ℂ] F₁) ∘L D ∘L (U₂.symm : F₂ →L[ℂ] E₂)) =
      conjLIE U₂ (D† ∘L D) := by
  ext y
  simp only [ContinuousLinearMap.adjoint_comp, adjoint_toContinuousLinearMap_lie,
    LinearIsometryEquiv.symm_symm, ContinuousLinearMap.comp_assoc, comp_apply,
    conjLIE_apply, LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.symm_apply_apply]

end ConjLIE

variable {X A H : Type*} {ℒ : Type r}
  [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup ℒ] [InnerProductSpace ℂ ℒ] [CompleteSpace ℒ]

private lemma minimalEquiv_intertwines_rep {L : KernelSet X A H}
    (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ))
    (hfac : ∀ s t a, L s t a = (V s)† ∘L (π a ∘L V t))
    (hmin : IsMinimalFactorization V π) (a : A) (η : L.rkhs) :
    minimalEquiv L.isGeneralizedPD V π
        (fun s t b ↦ by rw [KernelSet.toLinearKernel_def]; exact hfac s t b) hmin
        (L.rep a η) =
      π a (minimalEquiv L.isGeneralizedPD V π
        (fun s t b ↦ by rw [KernelSet.toLinearKernel_def]; exact hfac s t b) hmin η) := by
  rw [KernelSet.rep_def]
  exact minimalEquiv_apply_kernelRep L.isGeneralizedPD
    (isAdmissibleKernel_of_cstarAlgebra L.isGeneralizedPD) V π
    (fun s t b ↦ by rw [KernelSet.toLinearKernel_def]; exact hfac s t b) hmin a η

private lemma minimalEquiv_comp_factorV {L : KernelSet X A H}
    (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ))
    (hfac : ∀ s t a, L s t a = (V s)† ∘L (π a ∘L V t))
    (hmin : IsMinimalFactorization V π) (t : X) :
    (minimalEquiv L.isGeneralizedPD V π
        (fun s t b ↦ by rw [KernelSet.toLinearKernel_def]; exact hfac s t b) hmin :
        L.rkhs →L[ℂ] ℒ) ∘L L.factorV t = V t := by
  ext u
  rw [comp_apply, LinearIsometryEquiv.coe_coe'', KernelSet.factorV_def]
  exact minimalEquiv_apply_kernelFactorV L.isGeneralizedPD V π
    (fun s t b ↦ by rw [KernelSet.toLinearKernel_def]; exact hfac s t b) hmin t u

private lemma factorV_adjoint_comp_minimalEquiv_symm {L : KernelSet X A H}
    (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ))
    (hfac : ∀ s t a, L s t a = (V s)† ∘L (π a ∘L V t))
    (hmin : IsMinimalFactorization V π) (s : X) :
    (L.factorV s)† ∘L ((minimalEquiv L.isGeneralizedPD V π
        (fun s t b ↦ by rw [KernelSet.toLinearKernel_def]; exact hfac s t b) hmin
        ).symm : ℒ →L[ℂ] L.rkhs) = (V s)† := by
  have hadj := congrArg ContinuousLinearMap.adjoint
    (minimalEquiv_comp_factorV V π hfac hmin s)
  simpa only [ContinuousLinearMap.adjoint_comp, adjoint_toContinuousLinearMap_lie] using hadj

private lemma minimal_factorization_conjLIE {L : KernelSet X A H}
    (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ))
    (hfac : ∀ s t a, L s t a = (V s)† ∘L (π a ∘L V t))
    (hmin : IsMinimalFactorization V π) (B : L.rkhs →L[ℂ] L.rkhs) (s t : X) (a : A) :
    (V s)† ∘L (π a ∘L
        (conjLIE (minimalEquiv L.isGeneralizedPD V π
          (fun s t b ↦ by rw [KernelSet.toLinearKernel_def]; exact hfac s t b) hmin) B ∘L V t)) =
      (L.factorV s)† ∘L (L.rep a ∘L (B ∘L L.factorV t)) := by
  set U := minimalEquiv L.isGeneralizedPD V π
    (fun s t b ↦ by rw [KernelSet.toLinearKernel_def]; exact hfac s t b) hmin
  have hVs : (V s)† = (L.factorV s)† ∘L (U.symm : ℒ →L[ℂ] L.rkhs) :=
    (factorV_adjoint_comp_minimalEquiv_symm V π hfac hmin s).symm
  have hVt : V t = (U : L.rkhs →L[ℂ] ℒ) ∘L L.factorV t :=
    (minimalEquiv_comp_factorV V π hfac hmin t).symm
  have hπ : π a = conjLIE U (L.rep a) := by
    ext y
    rw [conjLIE_apply, minimalEquiv_intertwines_rep V π hfac hmin a (U.symm y),
      LinearIsometryEquiv.apply_symm_apply]
  ext u
  rw [hVs, hVt, hπ]
  simp only [comp_apply, conjLIE_apply, LinearIsometryEquiv.coe_coe'',
    LinearIsometryEquiv.symm_apply_apply]

/-- Irreducibility is preserved across all minimal factorizations of a kernel `L`. -/
theorem isIrreducible_iff_of_minimal {L : KernelSet X A H}
    (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ))
    (hfac : ∀ s t a, L s t a = (V s)† ∘L (π a ∘L V t))
    (hmin : IsMinimalFactorization V π) :
    L.rep.IsIrreducible ↔ π.IsIrreducible :=
  isIrreducible_iff_of_intertwiner
    (minimalEquiv L.isGeneralizedPD V π
      (fun s t b ↦ by rw [KernelSet.toLinearKernel_def]; exact hfac s t b) hmin)
    (minimalEquiv_intertwines_rep V π hfac hmin)

/-- **Minimal-factorization transport of Theorem 4**: for any minimal factorization `(ℒ, V, π)`
of `L`, `K ≤ L` holds if and only if there exists a positive contraction `B ∈ π(A)'` on `ℒ`
mediating `K(s, t)(a) = V(s)* π(a) B V(t)`. -/
theorem le_iff_exists_commutant_op_of_minimal {K L : KernelSet X A H}
    (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ))
    (hfac : ∀ s t a, L s t a = (V s)† ∘L (π a ∘L V t))
    (hmin : IsMinimalFactorization V π) :
    K ≤ L ↔
      ∃ B : ℒ →L[ℂ] ℒ,
        0 ≤ B ∧ B ≤ 1 ∧ B ∈ π.toNonUnitalStarAlgHom.commutant ∧
          ∀ s t a, K s t a = (V s)† ∘L (π a ∘L (B ∘L V t)) := by
  let U := minimalEquiv L.isGeneralizedPD V π
    (fun s t b ↦ by rw [KernelSet.toLinearKernel_def]; exact hfac s t b) hmin
  have hU := minimalEquiv_intertwines_rep V π hfac hmin
  rw [KernelSet.le_iff_exists_commutant_op]
  constructor
  · rintro ⟨B₀, h0, h1, hcomm, hK⟩
    refine ⟨conjLIE U B₀, (conjLIE_nonneg_iff U B₀).mpr h0, (conjLIE_le_one_iff U B₀).mpr h1,
      (conjLIE_mem_commutant_iff U hU B₀).mpr hcomm, fun s t a ↦ ?_⟩
    rw [minimal_factorization_conjLIE V π hfac hmin B₀ s t a]
    exact hK s t a
  · rintro ⟨B, h0, h1, hcomm, hK⟩
    refine ⟨conjLIE U.symm B,
      (conjLIE_nonneg_iff U _).mp (by simpa only [conjLIE_conjLIE_symm] using h0),
      (conjLIE_le_one_iff U _).mp (by simpa only [conjLIE_conjLIE_symm] using h1),
      (conjLIE_mem_commutant_iff U hU _).mp (by simpa only [conjLIE_conjLIE_symm] using hcomm),
      fun s t a ↦ ?_⟩
    have hconj := minimal_factorization_conjLIE V π hfac hmin (conjLIE U.symm B) s t a
    rw [conjLIE_conjLIE_symm] at hconj
    rw [← hconj]
    exact hK s t a

/-- Uniqueness refinement of `le_iff_exists_commutant_op_of_minimal`: when `K ≤ L`, the positive
contraction `B ∈ π(A)'` in any minimal factorization `(ℒ, V, π)` of `L` is strictly unique. -/
theorem existsUnique_commutant_op_of_minimal {K L : KernelSet X A H}
    (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ))
    (hfac : ∀ s t a, L s t a = (V s)† ∘L (π a ∘L V t))
    (hmin : IsMinimalFactorization V π) (hKL : K ≤ L) :
    ∃! B : ℒ →L[ℂ] ℒ,
      0 ≤ B ∧ B ≤ 1 ∧ B ∈ π.toNonUnitalStarAlgHom.commutant ∧
        ∀ s t a, K s t a = (V s)† ∘L (π a ∘L (B ∘L V t)) := by
  let U := minimalEquiv L.isGeneralizedPD V π
    (fun s t b ↦ by rw [KernelSet.toLinearKernel_def]; exact hfac s t b) hmin
  have hU := minimalEquiv_intertwines_rep V π hfac hmin
  obtain ⟨B₀, hB₀, huniq⟩ := KernelSet.existsUnique_commutant_op_of_le hKL
  refine ⟨conjLIE U B₀,
    ⟨(conjLIE_nonneg_iff U B₀).mpr hB₀.1, (conjLIE_le_one_iff U B₀).mpr hB₀.2.1,
      (conjLIE_mem_commutant_iff U hU B₀).mpr hB₀.2.2.1, fun s t a ↦ ?_⟩,
    fun B hB ↦ ?_⟩
  · rw [minimal_factorization_conjLIE V π hfac hmin B₀ s t a]
    exact hB₀.2.2.2 s t a
  · have hB' : 0 ≤ conjLIE U.symm B ∧ conjLIE U.symm B ≤ 1 ∧
        conjLIE U.symm B ∈ L.rep.toNonUnitalStarAlgHom.commutant ∧
        ∀ s t a, K s t a = (L.factorV s)† ∘L (L.rep a ∘L (conjLIE U.symm B ∘L L.factorV t)) := by
      refine ⟨(conjLIE_nonneg_iff U _).mp (by simpa only [conjLIE_conjLIE_symm] using hB.1),
        (conjLIE_le_one_iff U _).mp (by simpa only [conjLIE_conjLIE_symm] using hB.2.1),
        (conjLIE_mem_commutant_iff U hU _).mp
          (by simpa only [conjLIE_conjLIE_symm] using hB.2.2.1),
        fun s t a ↦ ?_⟩
      have hconj := minimal_factorization_conjLIE V π hfac hmin (conjLIE U.symm B) s t a
      rw [conjLIE_conjLIE_symm] at hconj
      rw [← hconj]
      exact hB.2.2.2 s t a
    simpa only [conjLIE_conjLIE_symm] using congrArg (conjLIE U) (huniq _ hB')

end MinimalTransport

/-! ### Kernel non-degeneracy, Corollary 6, and Remark 7 -/

section IrreducibilityAndStates

variable {X A H : Type*} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A kernel `L : KernelSet X A H` is nonzero if and only if its canonical RKHS `L.rkhs` is
nontrivial. -/
theorem KernelSet.ne_zero_iff_nontrivial_rkhs {L : KernelSet X A H} :
    L ≠ 0 ↔ Nontrivial L.rkhs := by
  rw [← not_subsingleton_iff_nontrivial]
  refine not_congr ⟨fun h0 ↦ ⟨fun η₁ η₂ ↦ ?_⟩, fun _ ↦ ?_⟩
  · refine eq_of_inner_kernelFeature_eq L.isGeneralizedPD fun s a u ↦ ?_
    have hfeat : kernelFeature L.isGeneralizedPD s a u = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_eq_re_inner (𝕜 := ℂ), ← L.feature_def,
        L.inner_feature, h0]
      simp
    rw [hfeat, inner_zero_left, inner_zero_left]
  · ext s t a v
    refine ext_inner_left ℂ fun u ↦ ?_
    have hfeat : L.feature s 1 u = 0 := Subsingleton.elim _ _
    have hinner := L.inner_feature s t 1 a u v
    rw [hfeat, inner_zero_left, star_one, one_mul] at hinner
    rw [KernelSet.zero_apply, _root_.zero_apply, inner_zero_right]
    exact hinner.symm

/-- The canonical unital $\ast$-representation `L.rep` is nonzero if and only if `L ≠ 0`. -/
theorem KernelSet.rep_toNonUnitalStarAlgHom_ne_zero_iff {L : KernelSet X A H} :
    L.rep.toNonUnitalStarAlgHom ≠ 0 ↔ L ≠ 0 := by
  rw [KernelSet.ne_zero_iff_nontrivial_rkhs, ← not_subsingleton_iff_nontrivial]
  refine not_congr ⟨fun h0 ↦ ⟨fun η₁ η₂ ↦ ?_⟩, fun _ ↦ ?_⟩
  · have h1 : L.rep 1 = 0 := by
      simpa using congrArg (fun f : A →⋆ₙₐ[ℂ] (L.rkhs →L[ℂ] L.rkhs) ↦ f 1) h0
    rw [map_one] at h1
    have hη (η : L.rkhs) : η = 0 := by simpa using DFunLike.congr_fun h1 η
    rw [hη η₁, hη η₂]
  · exact NonUnitalStarAlgHom.ext fun a ↦ ContinuousLinearMap.ext fun η ↦ Subsingleton.elim _ _

private lemma exists_nnreal_le_one_of_smul_one {ℒ : Type*}
    [NormedAddCommGroup ℒ] [InnerProductSpace ℂ ℒ] [Nontrivial ℒ]
    {z : ℂ} (h0 : 0 ≤ z • (1 : ℒ →L[ℂ] ℒ)) (h1 : z • (1 : ℒ →L[ℂ] ℒ) ≤ 1) :
    ∃ c : ℝ≥0, c ≤ 1 ∧ z = ((c : ℝ) : ℂ) := by
  obtain ⟨η, hη⟩ := exists_ne (0 : ℒ)
  have hnorm_pos : (0 : ℝ) < ‖η‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hη)
  have hpos0 := (ContinuousLinearMap.nonneg_iff_isPositive.mp h0).inner_nonneg_right η
  have hinner0 : ⟪η, (z • (1 : ℒ →L[ℂ] ℒ)) η⟫_ℂ = z * ((‖η‖ ^ 2 : ℝ) : ℂ) := by
    rw [smul_apply, one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal]
    push_cast
    rfl
  rw [hinner0] at hpos0
  have hre0 : 0 ≤ z.re := by
    have hmul : 0 ≤ z.re * ‖η‖ ^ 2 := by
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.zero_re] using hpos0.1
    exact nonneg_of_mul_nonneg_left hmul hnorm_pos
  have him0 : z.im = 0 := by
    have hmul : z.im * ‖η‖ ^ 2 = 0 := by
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        Complex.zero_im] using hpos0.2.symm
    exact (mul_eq_zero.mp hmul).resolve_right hnorm_pos.ne'
  have hpos1 :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr h1)).inner_nonneg_right η
  have hinner1 : ⟪η, (1 - z • (1 : ℒ →L[ℂ] ℒ)) η⟫_ℂ = (1 - z) * ((‖η‖ ^ 2 : ℝ) : ℂ) := by
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    push_cast
    ring
  rw [hinner1] at hpos1
  have hre1 : z.re ≤ 1 := by
    have hmul : 0 ≤ (1 - z.re) * ‖η‖ ^ 2 := by
      simpa only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] using hpos1.1
    linarith [nonneg_of_mul_nonneg_left hmul hnorm_pos]
  refine ⟨⟨z.re, hre0⟩, hre1, Complex.ext rfl him0⟩

/-- **Corollary 6 (`gpd.tex` lines 379–387, sharp repaired form)**: for every nonzero kernel
$L \in \mathcal{M}$, irreducibility of $\pi_L$ is equivalent to scalar attenuation
($K \le L \iff K = c \bullet L$ with $0 \le c \le 1$) and to scalar-valued Radon--Nikodym
derivatives $dK/dL$. -/
theorem KernelSet.irreducible_rep_tfae [CompleteSpace H] {L : KernelSet X A H} (hL : L ≠ 0) :
    List.TFAE [
      L.rep.IsIrreducible,
      ∀ K : KernelSet X A H, K ≤ L ↔ ∃ c : ℝ≥0, c ≤ 1 ∧ K = c • L,
      ∀ (K : KernelSet X A H) (hKL : K ≤ L),
        ∃ c : ℝ≥0, c ≤ 1 ∧ KernelSet.radonNikodymDeriv hKL = ((c : ℝ) : ℂ) • 1,
      ∀ (K : KernelSet X A H) (hKL : K ≤ L),
        ∃ z : ℂ, KernelSet.radonNikodymDeriv hKL = z • 1
    ] := by
  have hnt : Nontrivial L.rkhs := KernelSet.ne_zero_iff_nontrivial_rkhs.mp hL
  tfae_have 1 → 2 := by
    intro hirr K
    constructor
    · intro hKL
      have hbot : L.rep.toNonUnitalStarAlgHom.commutant = ⊥ :=
        (NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot.mp
          (StarAlgHom.isIrreducible_iff.mp hirr)).2
      have hmem : KernelSet.radonNikodymDeriv hKL ∈ (⊥ : VonNeumannAlgebra L.rkhs) :=
        hbot ▸ KernelSet.radonNikodymDeriv_mem_commutant hKL
      obtain ⟨z, hz⟩ := VonNeumannAlgebra.mem_bot.mp hmem
      have hz_eq : KernelSet.radonNikodymDeriv hKL = z • (1 : L.rkhs →L[ℂ] L.rkhs) := by
        rw [← hz, Algebra.algebraMap_eq_smul_one]
      obtain ⟨c, hc1, rfl⟩ := exists_nnreal_le_one_of_smul_one
        (hz_eq ▸ KernelSet.radonNikodymDeriv_nonneg hKL)
        (hz_eq ▸ KernelSet.radonNikodymDeriv_le_one hKL)
      refine ⟨c, hc1, KernelSet.ext fun s t a ↦ ?_⟩
      have hfac := KernelSet.factorV_adjoint_comp_rep_comp_radonNikodymDeriv hKL s t a
      rw [hz_eq] at hfac
      rw [← hfac]
      ext v
      have hLfac := DFunLike.congr_fun (L.factorV_adjoint_comp_rep_comp_factorV s t a) v
      have h1v : (1 : L.rkhs →L[ℂ] L.rkhs) (L.factorV t v) = L.factorV t v := rfl
      simp only [comp_apply, smul_apply, h1v, map_smul, KernelSet.nnreal_smul_apply]
      rw [← Complex.coe_smul, ← hLfac]
      rfl
    · rintro ⟨c, hc1, rfl⟩
      exact KernelSet.smul_le_self hc1 L
  tfae_have 2 → 3 := by
    intro h2 K hKL
    obtain ⟨c, hc1, rfl⟩ := (h2 K).mp hKL
    exact ⟨c, hc1, KernelSet.radonNikodymDeriv_smul_self hc1 L⟩
  tfae_have 3 → 4 := fun h3 K hKL ↦
    let ⟨c, _, hc⟩ := h3 K hKL
    ⟨((c : ℝ) : ℂ), hc⟩
  tfae_have 4 → 1 := by
    intro h4
    rw [StarAlgHom.isIrreducible_iff,
      NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot]
    refine ⟨KernelSet.rep_toNonUnitalStarAlgHom_ne_zero_iff.mpr hL,
      NonUnitalStarAlgHom.eq_bot_of_projections_trivial fun p hp_mem hp_proj ↦ ?_⟩
    have hp_nonneg : 0 ≤ p :=
      ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (ContinuousLinearMap.IsPositive.of_isStarProjection hp_proj)
    have hp_le_one : p ≤ 1 :=
      sub_nonneg.mp (ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (ContinuousLinearMap.IsPositive.of_isStarProjection hp_proj.one_sub))
    let Kp : KernelSet X A H := KernelSet.ofFactorization (fun t ↦ p ∘L L.factorV t) L.rep
    have hKp_fac : ∀ s t a, Kp s t a = (L.factorV s)† ∘L (L.rep a ∘L (p ∘L L.factorV t)) := by
      intro s t a
      have hp_adj : p† = p := by
        rw [← ContinuousLinearMap.star_eq_adjoint]
        exact hp_proj.isSelfAdjoint.star_eq
      have hp_comm : p * L.rep a = L.rep a * p :=
        NonUnitalStarAlgHom.mem_commutant_iff.mp hp_mem a
      have hp_idem : p * p = p := hp_proj.isIdempotentElem
      simp only [Kp, KernelSet.ofFactorization_apply, ContinuousLinearMap.adjoint_comp, hp_adj]
      ext v
      have hcomm_apply := DFunLike.congr_fun hp_comm (p (L.factorV t v))
      have hidem_apply := DFunLike.congr_fun hp_idem (L.factorV t v)
      simp only [comp_apply, mul_apply_eq_comp] at hcomm_apply hidem_apply ⊢
      rw [hcomm_apply, hidem_apply]
    have hKp_le : Kp ≤ L :=
      KernelSet.le_iff_exists_commutant_op.mpr ⟨p, hp_nonneg, hp_le_one, hp_mem, hKp_fac⟩
    have hp_eq_rn : p = KernelSet.radonNikodymDeriv hKp_le :=
      KernelSet.eq_radonNikodymDeriv_of_eq hKp_le hp_mem fun s t a ↦ (hKp_fac s t a).symm
    obtain ⟨z, hz⟩ := h4 Kp hKp_le
    rw [← hp_eq_rn] at hz
    have hidem : (z * z) • (1 : L.rkhs →L[ℂ] L.rkhs) = z • (1 : L.rkhs →L[ℂ] L.rkhs) := by
      have hp2 : p * p = p := hp_proj.isIdempotentElem
      rw [hz, smul_mul_smul_comm, mul_one] at hp2
      exact hp2
    have hz_sq : z * z = z := smul_left_injective ℂ (one_ne_zero : (1 : L.rkhs →L[ℂ] L.rkhs) ≠ 0)
      hidem
    have hz_fac : z * (z - 1) = 0 := by linear_combination hz_sq
    rcases mul_eq_zero.mp hz_fac with rfl | hz1
    · left; simpa using hz
    · right; rw [sub_eq_zero.mp hz1, one_smul] at hz; exact hz
  tfae_finish

/-- Minimal-factorization form of Corollary 6 (`gpd.tex` lines 379–387) for any minimal
factorization `(ℒ, V, π)` of a nonzero kernel `L : KernelSet X A H`. -/
theorem irreducible_of_minimal_tfae {ℒ : Type*}
    [CompleteSpace H] [NormedAddCommGroup ℒ] [InnerProductSpace ℂ ℒ] [CompleteSpace ℒ]
    {L : KernelSet X A H} (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ))
    (hfac : ∀ s t a, L s t a = (V s)† ∘L (π a ∘L V t))
    (hmin : IsMinimalFactorization V π) (hL : L ≠ 0) :
    List.TFAE [
      π.IsIrreducible,
      ∀ K : KernelSet X A H, K ≤ L ↔ ∃ c : ℝ≥0, c ≤ 1 ∧ K = c • L,
      ∀ K : KernelSet X A H, K ≤ L →
        ∃ c : ℝ≥0, c ≤ 1 ∧
          ∀ B : ℒ →L[ℂ] ℒ,
            (0 ≤ B ∧ B ≤ 1 ∧ B ∈ π.toNonUnitalStarAlgHom.commutant ∧
              ∀ s t a, K s t a = (V s)† ∘L (π a ∘L (B ∘L V t))) →
            B = ((c : ℝ) : ℂ) • 1,
      ∀ K : KernelSet X A H, K ≤ L →
        ∃ z : ℂ,
          ∀ B : ℒ →L[ℂ] ℒ,
            (0 ≤ B ∧ B ≤ 1 ∧ B ∈ π.toNonUnitalStarAlgHom.commutant ∧
              ∀ s t a, K s t a = (V s)† ∘L (π a ∘L (B ∘L V t))) →
            B = z • 1
    ] := by
  let U := minimalEquiv L.isGeneralizedPD V π
    (fun s t b ↦ by rw [KernelSet.toLinearKernel_def]; exact hfac s t b) hmin
  have hU := minimalEquiv_intertwines_rep V π hfac hmin
  have htfae := KernelSet.irreducible_rep_tfae hL
  have hconj_rn : ∀ {K : KernelSet X A H} (hKL : K ≤ L) (B : ℒ →L[ℂ] ℒ),
      (0 ≤ B ∧ B ≤ 1 ∧ B ∈ π.toNonUnitalStarAlgHom.commutant ∧
        ∀ s t a, K s t a = (V s)† ∘L (π a ∘L (B ∘L V t))) →
      B = conjLIE U (KernelSet.radonNikodymDeriv hKL) := by
    intro K hKL B hB
    have huniq := existsUnique_commutant_op_of_minimal V π hfac hmin hKL
    refine huniq.unique hB ⟨(conjLIE_nonneg_iff U _).mpr (KernelSet.radonNikodymDeriv_nonneg hKL),
      (conjLIE_le_one_iff U _).mpr (KernelSet.radonNikodymDeriv_le_one hKL),
      (conjLIE_mem_commutant_iff U hU _).mpr (KernelSet.radonNikodymDeriv_mem_commutant hKL),
      fun s t a ↦ ?_⟩
    rw [minimal_factorization_conjLIE V π hfac hmin _ s t a,
      KernelSet.factorV_adjoint_comp_rep_comp_radonNikodymDeriv hKL s t a]
  tfae_have 1 ↔ 2 := by
    rw [← isIrreducible_iff_of_minimal V π hfac hmin]
    exact htfae.out 1 2
  tfae_have 2 → 3 := by
    intro h2 K hKL
    obtain ⟨c, hc1, rfl⟩ := (h2 K).mp hKL
    refine ⟨c, hc1, fun B hB ↦ ?_⟩
    rw [hconj_rn hKL B hB, KernelSet.radonNikodymDeriv_smul_self hc1 L, conjLIE_smul, conjLIE_one]
  tfae_have 3 → 4 := fun h3 K hKL ↦
    let ⟨c, _, hc⟩ := h3 K hKL
    ⟨((c : ℝ) : ℂ), hc⟩
  tfae_have 4 → 1 := by
    intro h4
    rw [← isIrreducible_iff_of_minimal V π hfac hmin]
    have h41 : (∀ (K : KernelSet X A H) (hKL : K ≤ L),
          ∃ z : ℂ, KernelSet.radonNikodymDeriv hKL = z • 1) ↔
        L.rep.IsIrreducible := htfae.out 4 1
    refine h41.mp fun K hKL ↦ ?_
    obtain ⟨z, hz⟩ := h4 K hKL
    obtain ⟨B, hB, _⟩ := existsUnique_commutant_op_of_minimal V π hfac hmin hKL
    have hBeq := hz B hB
    rw [hconj_rn hKL B hB] at hBeq
    exact ⟨z, by
      simpa only [conjLIE_symm_conjLIE, conjLIE_smul, conjLIE_one] using
        congrArg (conjLIE U.symm) hBeq⟩
  tfae_finish

/-- **Remark 7 (`gpd.tex` line 395)**: the generalized state map
$\Phi_K(a) : X \times X \to L(H)$ defined by $\Phi_K(a)(s, t) := K(s, t)(a)$. -/
def KernelSet.generalizedState (K : KernelSet X A H) (a : A) (s t : X) : H →L[ℂ] H :=
  K s t a

/-- Definitional equality for `KernelSet.generalizedState`. -/
theorem KernelSet.generalizedState_def (K : KernelSet X A H) (a : A) :
    K.generalizedState a = fun s t ↦ K s t a := by
  rfl

/-- Pointwise evaluation of `KernelSet.generalizedState`. -/
@[simp]
theorem KernelSet.generalizedState_apply (K : KernelSet X A H) (a : A) (s t : X) :
    K.generalizedState a s t = K s t a := by
  rfl

/-- For every positive element $a \ge 0$ in the $C^*$-algebra spectral order, the generalized
state $\Phi_K(a)(s, t) = K(s, t)(a)$ is an $L(H)$-valued positive definite kernel on $X$. -/
theorem KernelSet.posSemidef_generalizedState_of_nonneg [PartialOrder A] [StarOrderedRing A]
    (K : KernelSet X A H) {a : A} (ha : 0 ≤ a) :
    ∀ (N : ℕ) (s : Fin N → X) (u : Fin N → H),
      0 ≤ ∑ i : Fin N, ∑ j : Fin N, ⟪u i, K.generalizedState a (s i) (s j) (u j)⟫_ℂ := by
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  intro N s u
  have hpd := (isGeneralizedPD_iff _).mp K.isGeneralizedPD N s (fun _ ↦ b) u
  simpa only [KernelSet.toLinearKernel_def, KernelSet.generalizedState_apply,
    ContinuousLinearMap.coe_coe] using hpd

/-- Scalar-kernel matrix form of `KernelSet.posSemidef_generalizedState_of_nonneg`: for $a \ge 0$,
$( (s, u), (t, v) ) \mapsto \langle u, \Phi_K(a)(s, t) v \rangle_H$ is positive semidefinite. -/
theorem KernelSet.matrixPosSemidef_generalizedState_of_nonneg [PartialOrder A] [StarOrderedRing A]
    (K : KernelSet X A H) {a : A} (ha : 0 ≤ a) :
    Matrix.PosSemidef (fun p q : X × H ↦ ⟪p.2, K.generalizedState a p.1 q.1 q.2⟫_ℂ) := by
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  have hpsd := posSemidef_scalarKernel K.isGeneralizedPD
  constructor
  · ext ⟨s, u⟩ ⟨t, v⟩
    have hh := (isHermitian_scalarKernel K.isGeneralizedPD).apply (s, b, u) (t, b, v)
    change star ⟪v, K.generalizedState (star b * b) t s u⟫_ℂ =
      ⟪u, K.generalizedState (star b * b) s t v⟫_ℂ
    simpa only [scalarKernel_apply, KernelSet.toLinearKernel_def,
      KernelSet.generalizedState_apply, ContinuousLinearMap.coe_coe] using hh
  · intro f
    let g : (X × A × H) →₀ ℂ := f.mapDomain fun p ↦ (p.1, b, p.2)
    have hinj : Function.Injective (fun p : X × H ↦ (p.1, b, p.2)) := by
      rintro ⟨s₁, u₁⟩ ⟨s₂, u₂⟩ h
      cases h
      rfl
    have hsum : (g.sum fun p z ↦ g.sum fun q w ↦
          star z * scalarKernel K.toLinearKernel p q * w) =
        f.sum fun p z ↦ f.sum fun q w ↦
          star z * ⟪p.2, K.generalizedState (star b * b) p.1 q.1 q.2⟫_ℂ * w := by
      simp only [g, Finsupp.sum_mapDomain_index_inj hinj, scalarKernel_apply,
        KernelSet.toLinearKernel_def, KernelSet.generalizedState_apply,
        ContinuousLinearMap.coe_coe]
    rw [← hsum]
    exact hpsd.2 g

end IrreducibilityAndStates

/-! ### Compiling counterexamples for Corollary 6 on $B(\mathbb{C}^2)$ -/

section Corollary6Counterexamples

/-- Concrete noncommutative kernel over $B(\mathbb{C}^2)$ on `Fin 2` factored via the identity
representation on $\mathbb{C}^2$. -/
def idMatrixKernel :
    KernelSet (Fin 2) (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2)) :=
  KernelSet.ofFactorization (fun _ : Fin 2 ↦ ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)))
    (StarAlgHom.id ℂ _)

/-- Definitional equality for `idMatrixKernel`. -/
theorem idMatrixKernel_def :
    idMatrixKernel =
      KernelSet.ofFactorization
        (fun _ : Fin 2 ↦ ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)))
        (StarAlgHom.id ℂ _) := by
  rfl

/-- Pointwise evaluation of `idMatrixKernel`. -/
@[simp]
theorem idMatrixKernel_apply (s t : Fin 2)
    (a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    idMatrixKernel s t a = a := by
  rw [idMatrixKernel_def, KernelSet.ofFactorization_apply]
  simp [ContinuousLinearMap.adjoint_id]

/-- The canonical representation `idMatrixKernel.rep` over the noncommutative $C^*$-algebra
$B(\mathbb{C}^2)$ is irreducible. -/
theorem isIrreducible_rep_idMatrixKernel : idMatrixKernel.rep.IsIrreducible := by
  have hmin : IsMinimalFactorization
      (fun _ : Fin 2 ↦ ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)))
      (StarAlgHom.id ℂ _) := by
    rw [isMinimalFactorization_iff]
    have hset : {η : EuclideanSpace ℂ (Fin 2) |
          ∃ (a : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (t : Fin 2)
            (u : EuclideanSpace ℂ (Fin 2)),
            (StarAlgHom.id ℂ _ a) ((ContinuousLinearMap.id ℂ _) u) = η} = Set.univ := by
      ext η
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨1, 0, η, by simp⟩
    rw [hset, Submodule.span_univ]
    exact le_antisymm le_top (Submodule.le_topologicalClosure ⊤)
  have hfac : ∀ s t a, idMatrixKernel s t a =
      (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)))† ∘L
        ((StarAlgHom.id ℂ _ a) ∘L ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) := by
    intro s t a
    simp [ContinuousLinearMap.adjoint_id]
  exact (isIrreducible_iff_of_minimal _ _ hfac hmin).mpr StarAlgHom.isIrreducible_id

/-- **Corollary 6 counterexample (unbounded scalar $\lambda = 2$)**: on the noncommutative
$C^*$-algebra $B(\mathbb{C}^2)$, `idMatrixKernel` is nonzero and has irreducible representation,
yet $K = 2 \bullet L$ satisfies $K(s,t)(a) = 2 \cdot L(s,t)(a)$ while $K \not\le L$. -/
theorem counterexample_cor6_unbounded_scalar :
    idMatrixKernel ≠ 0 ∧ idMatrixKernel.rep.IsIrreducible ∧
      (∃ z : ℂ, ∀ s t a, ((2 : ℝ≥0) • idMatrixKernel) s t a = z • idMatrixKernel s t a) ∧
      ¬ ((2 : ℝ≥0) • idMatrixKernel ≤ idMatrixKernel) := by
  refine ⟨?_, isIrreducible_rep_idMatrixKernel, ⟨(2 : ℂ), fun s t a ↦ ?_⟩, ?_⟩
  · intro h0
    have h1 := congrArg
      (fun M : KernelSet (Fin 2)
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          (EuclideanSpace ℂ (Fin 2)) ↦
        M 0 0 1) h0
    simp only [idMatrixKernel_apply, KernelSet.zero_apply] at h1
    exact one_ne_zero h1
  · simp only [KernelSet.nnreal_smul_apply, NNReal.coe_ofNat]
    exact (Complex.coe_smul (2 : ℝ) (idMatrixKernel s t a)).symm
  · intro hle
    let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    have hsum := (KernelSet.le_iff_sum_le.mp hle) 1 (fun _ ↦ (0 : Fin 2))
      (fun _ ↦ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) (fun _ ↦ e0)
    have he0 : ⟪e0, e0⟫_ℂ = 1 := by simp [e0]
    have hlhs : (∑ i : Fin 1, ∑ j : Fin 1,
          ⟪e0, ((2 : ℝ≥0) • idMatrixKernel) 0 0 (star 1 * 1) e0⟫_ℂ) = (2 : ℂ) := by
      simp only [Fin.sum_univ_one, star_one, one_mul, KernelSet.nnreal_smul_apply,
        idMatrixKernel_apply, NNReal.coe_ofNat, smul_apply, one_apply_eq_self]
      rw [← Complex.coe_smul, inner_smul_right, he0, mul_one]
      norm_num
    have hrhs : (∑ i : Fin 1, ∑ j : Fin 1,
          ⟪e0, idMatrixKernel 0 0 (star 1 * 1) e0⟫_ℂ) = (1 : ℂ) := by
      simp only [Fin.sum_univ_one, star_one, one_mul, idMatrixKernel_apply,
        one_apply_eq_self, he0]
    rw [hlhs, hrhs] at hsum
    have hre : (2 : ℝ) ≤ 1 := hsum.1
    linarith

/-- **Corollary 6 counterexample (degenerate zero kernel)**: for $L = 0$ over $B(\mathbb{C}^2)$,
bounded scalar domination and scalar Radon--Nikodym derivatives hold vacuously, yet
$\pi_L$ is not irreducible. -/
theorem counterexample_cor6_zero_kernel :
    let L : KernelSet (Fin 2)
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (EuclideanSpace ℂ (Fin 2)) := 0
    (∀ K, K ≤ L ↔ ∃ c : ℝ≥0, c ≤ 1 ∧ K = c • L) ∧
      (∀ (K) (hKL : K ≤ L), ∃ z : ℂ, KernelSet.radonNikodymDeriv hKL = z • 1) ∧
      ¬ L.rep.IsIrreducible := by
  intro L
  have hsub : Subsingleton L.rkhs := by
    rw [← not_nontrivial_iff_subsingleton, ← KernelSet.ne_zero_iff_nontrivial_rkhs]
    exact not_not.mpr rfl
  refine ⟨fun K ↦ ⟨fun hKL ↦ ⟨0, zero_le_one, ?_⟩, ?_⟩, fun K hKL ↦ ⟨0, ?_⟩, fun hirr ↦ ?_⟩
  · rw [zero_smul]
    exact le_antisymm hKL (KernelSet.zero_le K)
  · rintro ⟨c, hc1, rfl⟩
    exact KernelSet.smul_le_self hc1 L
  · exact ContinuousLinearMap.ext fun η ↦ Subsingleton.elim _ _
  · have hne := (NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot.mp
      (StarAlgHom.isIrreducible_iff.mp hirr)).1
    exact KernelSet.rep_toNonUnitalStarAlgHom_ne_zero_iff.mp hne rfl

end Corollary6Counterexamples

/-! ### Corollary 8: Quantum Channel Simulation and Range-Invariance -/

section QuantumChannelSimulation

universe r r₁ r₂

open scoped CStarAlgebra

section QuantumEffect

variable {ℒ : Type r} [NormedAddCommGroup ℒ] [InnerProductSpace ℂ ℒ] [CompleteSpace ℒ]

private lemma adjoint_cfc_sqrt (B : ℒ →L[ℂ] ℒ) :
    (CFC.sqrt B)† = CFC.sqrt B := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg B)).isSelfAdjoint.star_eq

/-- Heisenberg-picture quantum-effect map $\Phi_B(T) = B^{1/2} T B^{1/2}$ on $B(\mathscr{L})$
built via `CStarAlgebra.compressionCP`. -/
def quantumEffectCP (B : ℒ →L[ℂ] ℒ) : (ℒ →L[ℂ] ℒ) →CP (ℒ →L[ℂ] ℒ) :=
  CStarAlgebra.compressionCP (NonUnitalStarAlgHom.id ℂ (ℒ →L[ℂ] ℒ)) (CFC.sqrt B)

/-- Definitional equality for `quantumEffectCP`. -/
theorem quantumEffectCP_def (B : ℒ →L[ℂ] ℒ) :
    quantumEffectCP B =
      CStarAlgebra.compressionCP (NonUnitalStarAlgHom.id ℂ (ℒ →L[ℂ] ℒ)) (CFC.sqrt B) := by
  rfl

/-- Evaluation formula $\Phi_B(T) = B^{1/2} T B^{1/2}$ for `quantumEffectCP`. -/
@[simp]
theorem quantumEffectCP_apply (B T : ℒ →L[ℂ] ℒ) :
    quantumEffectCP B T = CFC.sqrt B * T * CFC.sqrt B := by
  rw [quantumEffectCP_def, CStarAlgebra.compressionCP_apply, adjoint_cfc_sqrt]
  rfl

/-- Evaluation on the identity operator: for $B \ge 0$, $\Phi_B(1) = B$. -/
theorem quantumEffectCP_one {B : ℒ →L[ℂ] ℒ} (hB0 : 0 ≤ B) :
    quantumEffectCP B 1 = B := by
  rw [quantumEffectCP_apply, mul_one, CFC.sqrt_mul_sqrt_self B hB0]

/-- Subunitality of `quantumEffectCP`: for $0 \le B \le 1$, $\Phi_B(1) \le 1$. -/
theorem quantumEffectCP_subunital {B : ℒ →L[ℂ] ℒ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1) :
    quantumEffectCP B 1 ≤ 1 := by
  rw [quantumEffectCP_one hB0]
  exact hB1

/-- If $B \ge 0$ commutes with $T$, then $\Phi_B(T) = T B$. -/
theorem quantumEffectCP_apply_of_commute {B T : ℒ →L[ℂ] ℒ} (hB0 : 0 ≤ B) (hcomm : Commute B T) :
    quantumEffectCP B T = T * B := by
  have hsqrt_comm : Commute (CFC.sqrt B) T := by
    rw [CFC.sqrt_eq_cfc]
    exact hcomm.cfc_nnreal NNReal.sqrt
  rw [quantumEffectCP_apply, hsqrt_comm.eq, mul_assoc, CFC.sqrt_mul_sqrt_self B hB0]

/-- Schrödinger-picture trace-class quantum operation $\rho \mapsto B^{1/2} \rho B^{1/2}$ on
`PaperLib.OperatorIdeal.TraceClassEnd ℒ`. -/
def quantumEffectTraceClass (B : ℒ →L[ℂ] ℒ) :
    PaperLib.OperatorIdeal.TraceClassEnd ℒ →L[ℂ] PaperLib.OperatorIdeal.TraceClassEnd ℒ :=
  PaperLib.OperatorIdeal.unitaryConjCLM (CFC.sqrt B)

/-- Definitional equality for `quantumEffectTraceClass`. -/
theorem quantumEffectTraceClass_def (B : ℒ →L[ℂ] ℒ) :
    quantumEffectTraceClass B = PaperLib.OperatorIdeal.unitaryConjCLM (CFC.sqrt B) := by
  rfl

/-- Underlying bounded operator of `quantumEffectTraceClass B ρ`. -/
theorem toContinuousLinearMap_quantumEffectTraceClass (B : ℒ →L[ℂ] ℒ)
    (ρ : PaperLib.OperatorIdeal.TraceClassEnd ℒ) :
    (quantumEffectTraceClass B ρ).toContinuousLinearMap =
      quantumEffectCP B ρ.toContinuousLinearMap := by
  rw [quantumEffectTraceClass_def,
    PaperLib.OperatorIdeal.toContinuousLinearMap_unitaryConjCLM,
    adjoint_cfc_sqrt, quantumEffectCP_apply]
  rfl

/-- `quantumEffectTraceClass B` is completely positive on
`PaperLib.OperatorIdeal.TraceClassEnd ℒ`. -/
theorem isTraceClassCP_quantumEffectTraceClass (B : ℒ →L[ℂ] ℒ) :
    PaperLib.OperatorIdeal.IsTraceClassCP (quantumEffectTraceClass B) :=
  PaperLib.OperatorIdeal.isTraceClassCP_unitaryConjCLM (CFC.sqrt B)

/-- `quantumEffectTraceClass B` is trace-nonincreasing on positive trace-class operators whenever
$0 \le B \le 1$. -/
theorem traceClassTraceCLM_quantumEffectTraceClass_le {B : ℒ →L[ℂ] ℒ}
    (hB0 : 0 ≤ B) (hB1 : B ≤ 1) {ρ : PaperLib.OperatorIdeal.TraceClassEnd ℒ}
    (hρ : PaperLib.OperatorIdeal.IsTraceClassPositive ρ) :
    TauCeti.traceClassTraceCLM ℂ ℒ (quantumEffectTraceClass B ρ) ≤
      TauCeti.traceClassTraceCLM ℂ ℒ ρ := by
  set S : ℒ →L[ℂ] ℒ := CFC.sqrt B
  set R : ℒ →L[ℂ] ℒ := CFC.sqrt (1 - B)
  have hS_sq : S† ∘L S = B := by
    rw [adjoint_cfc_sqrt]
    exact CFC.sqrt_mul_sqrt_self B hB0
  have hR_sq : R† ∘L R = 1 - B := by
    rw [adjoint_cfc_sqrt]
    exact CFC.sqrt_mul_sqrt_self (1 - B) (sub_nonneg.mpr hB1)
  have hmul_sub : PaperLib.OperatorIdeal.mulLeftCLM (1 - B) ρ =
      ρ - PaperLib.OperatorIdeal.mulLeftCLM B ρ := by
    apply TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective
    simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
      PaperLib.OperatorIdeal.toContinuousLinearMap_mulLeftCLM, ContinuousLinearMap.sub_comp]
    rfl
  have hS_tr : TauCeti.traceClassTraceCLM ℂ ℒ (quantumEffectTraceClass B ρ) =
      TauCeti.traceClassTraceCLM ℂ ℒ (PaperLib.OperatorIdeal.mulLeftCLM B ρ) := by
    rw [quantumEffectTraceClass_def, PaperLib.OperatorIdeal.unitaryConjCLM_def,
      PaperLib.OperatorIdeal.traceClassTraceCLM_sandwichCLM S (S†) ρ, hS_sq]
  have hR_tr : TauCeti.traceClassTraceCLM ℂ ℒ (PaperLib.OperatorIdeal.unitaryConjCLM R ρ) =
      TauCeti.traceClassTraceCLM ℂ ℒ (PaperLib.OperatorIdeal.mulLeftCLM (1 - B) ρ) := by
    rw [PaperLib.OperatorIdeal.unitaryConjCLM_def,
      PaperLib.OperatorIdeal.traceClassTraceCLM_sandwichCLM R (R†) ρ, hR_sq]
  have hdiff : TauCeti.traceClassTraceCLM ℂ ℒ ρ -
        TauCeti.traceClassTraceCLM ℂ ℒ (quantumEffectTraceClass B ρ) =
      TauCeti.traceClassTraceCLM ℂ ℒ (PaperLib.OperatorIdeal.unitaryConjCLM R ρ) := by
    rw [hS_tr, hR_tr, hmul_sub, map_sub]
  rw [← sub_nonneg, hdiff]
  exact ((PaperLib.OperatorIdeal.isTraceClassCP_unitaryConjCLM R).map_isTraceClassPositive hρ
    ).traceClassTraceCLM_nonneg

/-- `quantumEffectCP B` preserves the trace-class operator ideal. -/
theorem quantumEffectCP_mem_traceClass (B : ℒ →L[ℂ] ℒ) {T : ℒ →L[ℂ] ℒ}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge ℒ ℒ).finiteSubmodule) :
    quantumEffectCP B T ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge ℒ ℒ).finiteSubmodule := by
  let ρ : PaperLib.OperatorIdeal.TraceClassEnd ℒ := ⟨T, hT⟩
  rw [← toContinuousLinearMap_quantumEffectTraceClass B ρ]
  exact (quantumEffectTraceClass B ρ).mem_finiteSubmodule

/-- `quantumEffectCP B` is trace-nonincreasing on positive trace-class operators whenever
$0 \le B \le 1$. -/
theorem operatorTrace_quantumEffectCP_le {B T : ℒ →L[ℂ] ℒ}
    (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hT0 : 0 ≤ T)
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge ℒ ℒ).finiteSubmodule) :
    (quantumEffectCP B T).operatorTrace ≤ T.operatorTrace := by
  let ρ : PaperLib.OperatorIdeal.TraceClassEnd ℒ := ⟨T, hT⟩
  have hρ : PaperLib.OperatorIdeal.IsTraceClassPositive ρ :=
    PaperLib.OperatorIdeal.isTraceClassPositive_iff_nonneg.mpr hT0
  have hle := traceClassTraceCLM_quantumEffectTraceClass_le hB0 hB1 hρ
  rw [TauCeti.traceClassTraceCLM_apply, TauCeti.traceClassTraceCLM_apply,
    toContinuousLinearMap_quantumEffectTraceClass] at hle
  exact hle

/-- Exact range-invariance characterization for `quantumEffectCP`: for a positive commutant
operator $B \in \pi(\mathfrak{A})'$, $\Phi_B$ maps $\pi(\mathfrak{A})$ into $\pi(\mathfrak{A})$
if and only if $B \in \pi(\mathfrak{A})$. -/
theorem quantumEffectCP_mapsTo_range_iff {A : Type*} [CStarAlgebra A]
    (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ)) {B : ℒ →L[ℂ] ℒ}
    (hB0 : 0 ≤ B) (hBcomm : B ∈ π.toNonUnitalStarAlgHom.commutant) :
    Set.MapsTo (quantumEffectCP B) (Set.range π) (Set.range π) ↔ B ∈ Set.range π := by
  constructor
  · intro hmap
    have hB := hmap ⟨1, map_one π⟩
    rwa [quantumEffectCP_one hB0] at hB
  · rintro ⟨b, hb⟩ _ ⟨a, rfl⟩
    refine ⟨a * b, ?_⟩
    have hcomm : Commute B (π a) := NonUnitalStarAlgHom.mem_commutant_iff.mp hBcomm a
    rw [map_mul, hb, quantumEffectCP_apply_of_commute hB0 hcomm]

/-- **Remark 9 (`gpd.tex` line 473)**: when $\pi$ is irreducible, every positive commutant
operator $B \in \pi(\mathfrak{A})'$ is scalar and hence $\Phi_B$ maps $\pi(\mathfrak{A})$ into
itself. -/
theorem quantumEffectCP_mapsTo_range_of_isIrreducible {A : Type*} [CStarAlgebra A]
    {π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ)} (hirr : π.IsIrreducible)
    {B : ℒ →L[ℂ] ℒ} (hB0 : 0 ≤ B) (hBcomm : B ∈ π.toNonUnitalStarAlgHom.commutant) :
    Set.MapsTo (quantumEffectCP B) (Set.range π) (Set.range π) := by
  rw [quantumEffectCP_mapsTo_range_iff π hB0 hBcomm]
  have hbot : π.toNonUnitalStarAlgHom.commutant = ⊥ :=
    (NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot.mp
      (StarAlgHom.isIrreducible_iff.mp hirr)).2
  rw [hbot, VonNeumannAlgebra.mem_bot] at hBcomm
  obtain ⟨z, rfl⟩ := hBcomm
  exact ⟨z • (1 : A), by rw [map_smul, map_one, Algebra.algebraMap_eq_smul_one]⟩

end QuantumEffect

variable {X A H : Type*} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Corollary 8 (canonical RKHS form)**: whenever $K \le L$ in $\mathcal{M}$,
the canonical Radon--Nikodym derivative $B = dK/dL \in \pi_L(\mathfrak{A})'$ induces a completely
positive, subunital, trace-nonincreasing quantum operation $\Phi(T) = B^{1/2} T B^{1/2}$ on
$B(H_{\tilde{L}})$ satisfying $K(s, t)(a) = V_L(s)^* \Phi(\pi_L(a)) V_L(t)$. -/
theorem KernelSet.quantum_channel_simulation {K L : KernelSet X A H} (hKL : K ≤ L) :
    ∃ (B : L.rkhs →L[ℂ] L.rkhs) (Φ : (L.rkhs →L[ℂ] L.rkhs) →CP (L.rkhs →L[ℂ] L.rkhs)),
      0 ≤ B ∧ B ≤ 1 ∧ B ∈ L.rep.toNonUnitalStarAlgHom.commutant ∧
        Φ = quantumEffectCP B ∧
        Φ 1 ≤ 1 ∧
        (∀ T : L.rkhs →L[ℂ] L.rkhs, 0 ≤ T →
          T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge L.rkhs L.rkhs
            ).finiteSubmodule →
          (Φ T).operatorTrace ≤ T.operatorTrace) ∧
        PaperLib.OperatorIdeal.IsTraceClassCP (quantumEffectTraceClass B) ∧
        (∀ ρ : PaperLib.OperatorIdeal.TraceClassEnd L.rkhs,
          PaperLib.OperatorIdeal.IsTraceClassPositive ρ →
          TauCeti.traceClassTraceCLM ℂ L.rkhs (quantumEffectTraceClass B ρ) ≤
            TauCeti.traceClassTraceCLM ℂ L.rkhs ρ) ∧
        ∀ s t a, K s t a = (L.factorV s)† ∘L (Φ (L.rep a) ∘L L.factorV t) := by
  let B := KernelSet.radonNikodymDeriv hKL
  have hB0 : 0 ≤ B := KernelSet.radonNikodymDeriv_nonneg hKL
  have hB1 : B ≤ 1 := KernelSet.radonNikodymDeriv_le_one hKL
  have hBcomm : B ∈ L.rep.toNonUnitalStarAlgHom.commutant :=
    KernelSet.radonNikodymDeriv_mem_commutant hKL
  refine ⟨B, quantumEffectCP B, hB0, hB1, hBcomm, rfl, quantumEffectCP_subunital hB0 hB1,
    fun T hT0 hT ↦ operatorTrace_quantumEffectCP_le hB0 hB1 hT0 hT,
    isTraceClassCP_quantumEffectTraceClass B,
    fun ρ hρ ↦ traceClassTraceCLM_quantumEffectTraceClass_le hB0 hB1 hρ, fun s t a ↦ ?_⟩
  have hcomm : Commute B (L.rep a) := NonUnitalStarAlgHom.mem_commutant_iff.mp hBcomm a
  rw [quantumEffectCP_apply_of_commute hB0 hcomm]
  exact (KernelSet.factorV_adjoint_comp_rep_comp_radonNikodymDeriv hKL s t a).symm

/-- **Corollary 8 (Quantum Channel Simulation, `gpd.tex` lines 427–457)**:
given minimal factorizations $(\mathscr{L}_K, V_K, \pi_K)$ of $K$ and
$(\mathscr{L}_L, V_L, \pi_L)$ of $L$ with $K \le L$, there exist a positive contraction
$B \in \pi_L(\mathfrak{A})'$, an intertwining contraction $S : \mathscr{L}_L \to \mathscr{L}_K$
with $S^\dagger S = B$, and a completely positive, subunital, trace-nonincreasing quantum
operation $\Phi(T) = B^{1/2} T B^{1/2}$ on $B(\mathscr{L}_L)$ (with completely positive
trace-nonincreasing predual on `TauCeti.TraceClassEnd ℒ_L`) simulating $K$ from $L$ via
$K(s, t)(a) = V_L(s)^* \Phi(\pi_L(a)) V_L(t)$. -/
theorem quantum_channel_simulation {ℒ_K : Type r₁} {ℒ_L : Type r₂}
    [NormedAddCommGroup ℒ_K] [InnerProductSpace ℂ ℒ_K] [CompleteSpace ℒ_K]
    [NormedAddCommGroup ℒ_L] [InnerProductSpace ℂ ℒ_L] [CompleteSpace ℒ_L]
    {K L : KernelSet X A H}
    (V_K : X → (H →L[ℂ] ℒ_K)) (π_K : A →⋆ₐ[ℂ] (ℒ_K →L[ℂ] ℒ_K))
    (hfac_K : ∀ s t a, K s t a = (V_K s)† ∘L (π_K a ∘L V_K t))
    (hmin_K : IsMinimalFactorization V_K π_K)
    (V_L : X → (H →L[ℂ] ℒ_L)) (π_L : A →⋆ₐ[ℂ] (ℒ_L →L[ℂ] ℒ_L))
    (hfac_L : ∀ s t a, L s t a = (V_L s)† ∘L (π_L a ∘L V_L t))
    (hmin_L : IsMinimalFactorization V_L π_L)
    (hKL : K ≤ L) :
    ∃ (B : ℒ_L →L[ℂ] ℒ_L) (Φ : (ℒ_L →L[ℂ] ℒ_L) →CP (ℒ_L →L[ℂ] ℒ_L)) (S : ℒ_L →L[ℂ] ℒ_K),
      0 ≤ B ∧ B ≤ 1 ∧ B ∈ π_L.toNonUnitalStarAlgHom.commutant ∧
        ‖S‖ ≤ 1 ∧ (∀ t, S ∘L V_L t = V_K t) ∧ (∀ a, S ∘L π_L a = π_K a ∘L S) ∧
        S† ∘L S = B ∧
        Φ = quantumEffectCP B ∧
        Φ 1 ≤ 1 ∧
        (∀ T : ℒ_L →L[ℂ] ℒ_L, 0 ≤ T →
          T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge ℒ_L ℒ_L
            ).finiteSubmodule →
          (Φ T).operatorTrace ≤ T.operatorTrace) ∧
        PaperLib.OperatorIdeal.IsTraceClassCP (quantumEffectTraceClass B) ∧
        (∀ ρ : PaperLib.OperatorIdeal.TraceClassEnd ℒ_L,
          PaperLib.OperatorIdeal.IsTraceClassPositive ρ →
          TauCeti.traceClassTraceCLM ℂ ℒ_L (quantumEffectTraceClass B ρ) ≤
            TauCeti.traceClassTraceCLM ℂ ℒ_L ρ) ∧
        ∀ s t a, K s t a = (V_L s)† ∘L (Φ (π_L a) ∘L V_L t) := by
  let U_K := minimalEquiv K.isGeneralizedPD V_K π_K
    (fun s t b ↦ by rw [KernelSet.toLinearKernel_def]; exact hfac_K s t b) hmin_K
  let U_L := minimalEquiv L.isGeneralizedPD V_L π_L
    (fun s t b ↦ by rw [KernelSet.toLinearKernel_def]; exact hfac_L s t b) hmin_L
  have hU_K := minimalEquiv_intertwines_rep V_K π_K hfac_K hmin_K
  have hU_L := minimalEquiv_intertwines_rep V_L π_L hfac_L hmin_L
  let S : ℒ_L →L[ℂ] ℒ_K :=
    (U_K : K.rkhs →L[ℂ] ℒ_K) ∘L KernelSet.dominationIntertwiner hKL ∘L
      (U_L.symm : ℒ_L →L[ℂ] L.rkhs)
  let B : ℒ_L →L[ℂ] ℒ_L := conjLIE U_L (KernelSet.radonNikodymDeriv hKL)
  have hB0 : 0 ≤ B := (conjLIE_nonneg_iff U_L _).mpr (KernelSet.radonNikodymDeriv_nonneg hKL)
  have hB1 : B ≤ 1 := (conjLIE_le_one_iff U_L _).mpr (KernelSet.radonNikodymDeriv_le_one hKL)
  have hBcomm : B ∈ π_L.toNonUnitalStarAlgHom.commutant :=
    (conjLIE_mem_commutant_iff U_L hU_L _).mpr (KernelSet.radonNikodymDeriv_mem_commutant hKL)
  have hS_norm : ‖S‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun η ↦ ?_
    rw [one_mul]
    calc ‖S η‖
        = ‖U_K (KernelSet.dominationIntertwiner hKL (U_L.symm η))‖ := by simp [S]
      _ = ‖KernelSet.dominationIntertwiner hKL (U_L.symm η)‖ := U_K.norm_map _
      _ ≤ ‖U_L.symm η‖ := KernelSet.norm_dominationIntertwiner_apply_le hKL _
      _ = ‖η‖ := U_L.symm.norm_map η
  have hS_V : ∀ t, S ∘L V_L t = V_K t := fun t ↦ by
    ext u
    have hVL : V_L t u = U_L (L.factorV t u) :=
      (DFunLike.congr_fun (minimalEquiv_comp_factorV V_L π_L hfac_L hmin_L t) u).symm
    have hVK : U_K (K.factorV t u) = V_K t u :=
      DFunLike.congr_fun (minimalEquiv_comp_factorV V_K π_K hfac_K hmin_K t) u
    have hdom : KernelSet.dominationIntertwiner hKL (L.factorV t u) = K.factorV t u :=
      DFunLike.congr_fun (KernelSet.dominationIntertwiner_comp_factorV hKL t) u
    simp only [S, comp_apply, hVL, LinearIsometryEquiv.coe_coe'',
      LinearIsometryEquiv.symm_apply_apply, hdom, hVK]
  have hS_rep : ∀ a, S ∘L π_L a = π_K a ∘L S := fun a ↦ by
    ext η
    have hL_symm : U_L.symm (π_L a η) = L.rep a (U_L.symm η) :=
      lie_symm_intertwine U_L (hU_L a) η
    have hdom : KernelSet.dominationIntertwiner hKL (L.rep a (U_L.symm η)) =
        K.rep a (KernelSet.dominationIntertwiner hKL (U_L.symm η)) :=
      DFunLike.congr_fun (KernelSet.dominationIntertwiner_comp_rep hKL a) (U_L.symm η)
    have hK_app := hU_K a (KernelSet.dominationIntertwiner hKL (U_L.symm η))
    simp only [S, comp_apply, LinearIsometryEquiv.coe_coe'']
    rw [hL_symm, hdom, hK_app]
  have hS_sq : S† ∘L S = B := by
    dsimp only [S, B]
    rw [KernelSet.radonNikodymDeriv_def hKL]
    exact lie_conj_comp_adjoint_self U_K U_L (KernelSet.dominationIntertwiner hKL)
  have hsim : ∀ s t a, K s t a = (V_L s)† ∘L (quantumEffectCP B (π_L a) ∘L V_L t) := by
    intro s t a
    have hcomm : Commute B (π_L a) := NonUnitalStarAlgHom.mem_commutant_iff.mp hBcomm a
    rw [quantumEffectCP_apply_of_commute (T := π_L a) hB0 hcomm]
    have hL : (V_L s)† ∘L (π_L a ∘L (B ∘L V_L t)) = K s t a :=
      (minimal_factorization_conjLIE V_L π_L hfac_L hmin_L
        (KernelSet.radonNikodymDeriv hKL) s t a).trans
        (KernelSet.factorV_adjoint_comp_rep_comp_radonNikodymDeriv hKL s t a)
    ext v
    simpa only [comp_apply, mul_apply_eq_comp] using (DFunLike.congr_fun hL v).symm
  exact ⟨B, quantumEffectCP B, S, hB0, hB1, hBcomm, hS_norm, hS_V, hS_rep, hS_sq, rfl,
    quantumEffectCP_subunital hB0 hB1,
    fun T hT0 hT ↦ operatorTrace_quantumEffectCP_le hB0 hB1 hT0 hT,
    isTraceClassCP_quantumEffectTraceClass B,
    fun ρ hρ ↦ traceClassTraceCLM_quantumEffectTraceClass_le hB0 hB1 hρ, hsim⟩

end QuantumChannelSimulation

/-! ### Noncommutative $B(\mathbb{C}^2)$ Corollary 8 counterexample and joint witness -/

section NoncommutativeBlockWitnesses

private abbrev C2 := EuclideanSpace ℂ (Fin 2)
private abbrev Mat2 := C2 →L[ℂ] C2
private abbrev C2Sum := WithLp 2 (C2 × C2)

private def diagDoubleRep : Mat2 →⋆ₐ[ℂ] (C2Sum →L[ℂ] C2Sum) where
  toFun a := ContinuousLinearMap.blockOp a 0 0 a
  map_one' := ContinuousLinearMap.blockOp_one
  map_mul' a b := by
    rw [ContinuousLinearMap.blockOp_mul_blockOp]
    simp [mul_def]
  map_zero' := ContinuousLinearMap.blockOp_zero
  map_add' a b := by rw [← ContinuousLinearMap.blockOp_add, add_zero]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      ← ContinuousLinearMap.blockOp_one, ← ContinuousLinearMap.blockOp_smul, smul_zero]
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_blockOp, map_zero]

private lemma diagDoubleRep_apply (a : Mat2) :
    diagDoubleRep a = ContinuousLinearMap.blockOp a 0 0 a := rfl

private lemma isMinimalFactorization_diagDoubleRep :
    IsMinimalFactorization (fun _ : Fin 2 ↦ ContinuousLinearMap.id ℂ C2Sum) diagDoubleRep := by
  rw [isMinimalFactorization_iff]
  have hset : {η : C2Sum | ∃ (a : Mat2) (t : Fin 2) (u : C2Sum),
      diagDoubleRep a (ContinuousLinearMap.id ℂ C2Sum u) = η} = Set.univ := by
    ext η; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact ⟨1, 0, η, by simp⟩
  rw [hset, Submodule.span_univ]
  exact le_antisymm le_top (Submodule.le_topologicalClosure ⊤)

private lemma blockDiag_scalar_nonneg {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    0 ≤ ContinuousLinearMap.blockOp (((r₁ : ℂ) • (1 : Mat2))) 0 0 (((r₂ : ℂ) • (1 : Mat2))) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_blockOp_iff]
    refine ⟨?_, ?_, by simp⟩ <;>
      rw [IsSelfAdjoint, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
  · rw [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd]
    simp only [ContinuousLinearMap.blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      smul_apply, one_apply_eq_self, zero_apply, add_zero, zero_add,
      inner_smul_left, Complex.conj_ofReal]
    have h1 : (0 : ℂ) ≤ (r₁ : ℂ) * ⟪x.fst, x.fst⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul]
      exact Complex.zero_le_real.mpr (mul_nonneg hr₁ (sq_nonneg _))
    have h2 : (0 : ℂ) ≤ (r₂ : ℂ) * ⟪x.snd, x.snd⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul]
      exact Complex.zero_le_real.mpr (mul_nonneg hr₂ (sq_nonneg _))
    exact add_nonneg h1 h2

private lemma blockDiag_scalar_mem_commutant (z₁ z₂ : ℂ) :
    ContinuousLinearMap.blockOp (z₁ • (1 : Mat2)) 0 0 (z₂ • (1 : Mat2)) ∈
      diagDoubleRep.toNonUnitalStarAlgHom.commutant := by
  rw [NonUnitalStarAlgHom.mem_commutant_iff]
  intro a
  change ContinuousLinearMap.blockOp (z₁ • (1 : Mat2)) 0 0 (z₂ • (1 : Mat2)) * diagDoubleRep a =
    diagDoubleRep a * ContinuousLinearMap.blockOp (z₁ • (1 : Mat2)) 0 0 (z₂ • (1 : Mat2))
  rw [diagDoubleRep_apply, ContinuousLinearMap.blockOp_mul_blockOp,
    ContinuousLinearMap.blockOp_mul_blockOp]
  simp [ContinuousLinearMap.one_def]

/-- **Corollary 8 counterexample (codomain $\pi_L(\mathfrak{A})$ not preserved)**: on the
noncommutative $C^*$-algebra $\mathfrak{A} = B(\mathbb{C}^2)$ with
$\mathscr{L}_L = H = \mathbb{C}^2 \oplus \mathbb{C}^2$, $\pi_L(a) = a \oplus a$,
$V_L = \mathrm{id}$, and $A = I \oplus 0 \in \pi_L(\mathfrak{A})'$, both factorizations are
minimal, $K \le L$, and $0 \le A \le 1$, yet
$\Phi(\pi_L(1)) = A^{1/2} \pi_L(1) A^{1/2} = A \notin \mathrm{range}(\pi_L)$. -/
theorem counterexample_cor8_codomain_not_in_range :
    ∃ (K L : KernelSet (Fin 2)
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          (WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))))
      (V_K : Fin 2 →
          (WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℂ]
            EuclideanSpace ℂ (Fin 2)))
      (π_K : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →⋆ₐ[ℂ]
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (V_L : Fin 2 →
          (WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℂ]
            WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))))
      (π_L : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →⋆ₐ[ℂ]
          (WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℂ]
            WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))))
      (B : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℂ]
          WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))),
      (∀ s t a, K s t a = (V_K s)† ∘L (π_K a ∘L V_K t)) ∧
        IsMinimalFactorization V_K π_K ∧
        (∀ s t a, L s t a = (V_L s)† ∘L (π_L a ∘L V_L t)) ∧
        IsMinimalFactorization V_L π_L ∧
        K ≤ L ∧
        0 ≤ B ∧ B ≤ 1 ∧ B ∈ π_L.toNonUnitalStarAlgHom.commutant ∧
        (∀ s t a, K s t a = (V_L s)† ∘L (π_L a ∘L (B ∘L V_L t))) ∧
        quantumEffectCP B (π_L 1) = B ∧
        B ∉ Set.range π_L ∧
        ¬ Set.MapsTo (quantumEffectCP B) (Set.range π_L) (Set.range π_L) := by
  let V_K : Fin 2 → (C2Sum →L[ℂ] C2) := fun _ ↦ WithLp.fstL 2 ℂ C2 C2
  let π_K : Mat2 →⋆ₐ[ℂ] Mat2 := StarAlgHom.id ℂ Mat2
  let V_L : Fin 2 → (C2Sum →L[ℂ] C2Sum) := fun _ ↦ ContinuousLinearMap.id ℂ C2Sum
  let π_L : Mat2 →⋆ₐ[ℂ] (C2Sum →L[ℂ] C2Sum) := diagDoubleRep
  let K : KernelSet (Fin 2) Mat2 C2Sum := KernelSet.ofFactorization V_K π_K
  let L : KernelSet (Fin 2) Mat2 C2Sum := KernelSet.ofFactorization V_L π_L
  let B : C2Sum →L[ℂ] C2Sum := ContinuousLinearMap.blockOp (1 : Mat2) 0 0 0
  have hfac_K : ∀ s t a, K s t a = (V_K s)† ∘L (π_K a ∘L V_K t) :=
    fun s t a ↦ KernelSet.ofFactorization_apply V_K π_K s t a
  have hfac_L : ∀ s t a, L s t a = (V_L s)† ∘L (π_L a ∘L V_L t) :=
    fun s t a ↦ KernelSet.ofFactorization_apply V_L π_L s t a
  have hmin_K : IsMinimalFactorization V_K π_K := by
    rw [isMinimalFactorization_iff]
    have hset : {η : C2 | ∃ (a : Mat2) (t : Fin 2) (u : C2Sum), π_K a (V_K t u) = η} =
        Set.univ := by
      ext η; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨1, 0, WithLp.toLp 2 (η, 0), by simp [π_K, V_K]⟩
    rw [hset, Submodule.span_univ]
    exact le_antisymm le_top (Submodule.le_topologicalClosure ⊤)
  have hsmul0 : (((0 : ℝ) : ℂ)) • (1 : Mat2) = 0 := by ext v; simp
  have hsmul1 : (((1 : ℝ) : ℂ)) • (1 : Mat2) = 1 := by ext v; simp
  have hB0 : 0 ≤ B := by
    have h := blockDiag_scalar_nonneg zero_le_one (le_refl (0 : ℝ))
    rwa [hsmul1, hsmul0] at h
  have hB1 : B ≤ 1 := by
    rw [← sub_nonneg]
    have hsub : (1 : C2Sum →L[ℂ] C2Sum) - B = ContinuousLinearMap.blockOp 0 0 0 (1 : Mat2) := by
      rw [← ContinuousLinearMap.blockOp_one, ← ContinuousLinearMap.blockOp_sub]
      simp only [sub_self, sub_zero]
    rw [hsub]
    have h := blockDiag_scalar_nonneg (le_refl (0 : ℝ)) zero_le_one
    rwa [hsmul0, hsmul1] at h
  have hBcomm : B ∈ π_L.toNonUnitalStarAlgHom.commutant := by
    have h := blockDiag_scalar_mem_commutant (1 : ℂ) (0 : ℂ)
    have h0 : (0 : ℂ) • (1 : Mat2) = 0 := by ext v; simp
    rw [one_smul, h0] at h
    exact h
  have hKB : ∀ s t a, K s t a = (V_L s)† ∘L (π_L a ∘L (B ∘L V_L t)) := by
    intro s t a
    rw [hfac_K s t a]
    ext x
    simp only [V_K, π_K, V_L, π_L, B, StarAlgHom.coe_id, id_eq, WithLp.adjoint_fstL,
      ContinuousLinearMap.adjoint_id, diagDoubleRep_apply, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.blockOp_comp_blockOp,
      ContinuousLinearMap.comp_zero, add_zero, ContinuousLinearMap.one_def, comp_apply,
      WithLp.inlL_apply, WithLp.fstL_apply, ContinuousLinearMap.blockOp_apply, zero_apply]
  have hKL : K ≤ L :=
    (le_iff_exists_commutant_op_of_minimal V_L π_L hfac_L
      isMinimalFactorization_diagDoubleRep).mpr ⟨B, hB0, hB1, hBcomm, hKB⟩
  have hnot_mem : B ∉ Set.range π_L := by
    rintro ⟨a, ha⟩
    rw [diagDoubleRep_apply, ContinuousLinearMap.blockOp_eq_iff] at ha
    exact one_ne_zero (ha.1.symm.trans ha.2.2.2)
  refine ⟨K, L, V_K, π_K, V_L, π_L, B, hfac_K, hmin_K, hfac_L,
    isMinimalFactorization_diagDoubleRep, hKL, hB0, hB1, hBcomm, hKB, ?_, hnot_mem, ?_⟩
  · rw [map_one, quantumEffectCP_one hB0]
  · rw [quantumEffectCP_mapsTo_range_iff π_L hB0 hBcomm]
    exact hnot_mem

/-- **Intended-domain noncommutative joint satisfiability witness**: over the noncommutative
$C^*$-algebra $\mathfrak{A} = B(\mathbb{C}^2)$ with
$H = \mathbb{C}^2 \oplus \mathbb{C}^2$, $\pi_L(a) = a \oplus a$, and non-scalar positive
contraction $A = \frac{1}{2} I \oplus \frac{1}{4} I \in \pi_L(\mathfrak{A})'$, the resulting
pair $0 < K < L$ satisfies $K \neq 0$, $K \neq L$, $K$ is not a scalar multiple of $L$, and
Theorem 4 and Corollary 8 hold jointly. -/
theorem exists_nontrivial_nonscalar_domination_witness :
    ∃ (K L : KernelSet (Fin 2)
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          (WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))))
      (V_L : Fin 2 →
          (WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℂ]
            WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))))
      (π_L : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →⋆ₐ[ℂ]
          (WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℂ]
            WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))))
      (B : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) →L[ℂ]
          WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))),
      (∃ a b : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2), a * b ≠ b * a) ∧
        (∀ s t a, L s t a = (V_L s)† ∘L (π_L a ∘L V_L t)) ∧
        IsMinimalFactorization V_L π_L ∧
        0 ≤ B ∧ B ≤ 1 ∧ B ∈ π_L.toNonUnitalStarAlgHom.commutant ∧
        (¬ ∃ z : ℂ, B = z • 1) ∧
        0 < K ∧ K < L ∧ K ≠ 0 ∧ K ≠ L ∧
        (¬ ∃ c : ℝ≥0, K = c • L) ∧
        (∀ s t a, K s t a = (V_L s)† ∘L (π_L a ∘L (B ∘L V_L t))) ∧
        quantumEffectCP B 1 ≤ 1 ∧
        PaperLib.OperatorIdeal.IsTraceClassCP (quantumEffectTraceClass B) ∧
        (∀ ρ : PaperLib.OperatorIdeal.TraceClassEnd
            (WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))),
          PaperLib.OperatorIdeal.IsTraceClassPositive ρ →
          TauCeti.traceClassTraceCLM ℂ _ (quantumEffectTraceClass B ρ) ≤
            TauCeti.traceClassTraceCLM ℂ _ ρ) ∧
        ∀ s t a, K s t a = (V_L s)† ∘L (quantumEffectCP B (π_L a) ∘L V_L t) := by
  let V_L : Fin 2 → (C2Sum →L[ℂ] C2Sum) := fun _ ↦ ContinuousLinearMap.id ℂ C2Sum
  let π_L : Mat2 →⋆ₐ[ℂ] (C2Sum →L[ℂ] C2Sum) := diagDoubleRep
  let L : KernelSet (Fin 2) Mat2 C2Sum := KernelSet.ofFactorization V_L π_L
  let B : C2Sum →L[ℂ] C2Sum :=
    ContinuousLinearMap.blockOp ((((1 / 2 : ℝ) : ℂ)) • (1 : Mat2)) 0 0
      ((((1 / 4 : ℝ) : ℂ)) • (1 : Mat2))
  let K : KernelSet (Fin 2) Mat2 C2Sum :=
    KernelSet.ofFactorization (fun _ : Fin 2 ↦ CFC.sqrt B) π_L
  have hfac_L : ∀ s t a, L s t a = (V_L s)† ∘L (π_L a ∘L V_L t) :=
    fun s t a ↦ KernelSet.ofFactorization_apply V_L π_L s t a
  have hB0 : 0 ≤ B :=
    blockDiag_scalar_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hB1 : B ≤ 1 := by
    rw [← sub_nonneg]
    have hsub : (1 : C2Sum →L[ℂ] C2Sum) - B =
        ContinuousLinearMap.blockOp ((((1 / 2 : ℝ) : ℂ)) • (1 : Mat2)) 0 0
          ((((3 / 4 : ℝ) : ℂ)) • (1 : Mat2)) := by
      rw [← ContinuousLinearMap.blockOp_one, ← ContinuousLinearMap.blockOp_sub]
      refine (ContinuousLinearMap.blockOp_eq_iff).mpr ⟨?_, by simp, by simp, ?_⟩
      · nth_rw 1 [← one_smul ℂ (1 : Mat2)]
        rw [← sub_smul]
        congr 1; norm_num
      · nth_rw 1 [← one_smul ℂ (1 : Mat2)]
        rw [← sub_smul]
        congr 1; norm_num
    rw [hsub]
    exact blockDiag_scalar_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hBcomm : B ∈ π_L.toNonUnitalStarAlgHom.commutant :=
    blockDiag_scalar_mem_commutant _ _
  have hB_not_scalar : ¬ ∃ z : ℂ, B = z • (1 : C2Sum →L[ℂ] C2Sum) := by
    rintro ⟨z, hz⟩
    rw [← ContinuousLinearMap.blockOp_one, ← ContinuousLinearMap.blockOp_smul, smul_zero,
      ContinuousLinearMap.blockOp_eq_iff] at hz
    have h1 : (((1 / 2 : ℝ) : ℂ)) = z := smul_left_injective ℂ (one_ne_zero : (1 : Mat2) ≠ 0) hz.1
    have h2 : (((1 / 4 : ℝ) : ℂ)) = z :=
      smul_left_injective ℂ (one_ne_zero : (1 : Mat2) ≠ 0) hz.2.2.2
    have h12 : (((1 / 2 : ℝ) : ℂ)) = (((1 / 4 : ℝ) : ℂ)) := h1.trans h2.symm
    norm_num at h12
  have hK_sim : ∀ s t a, K s t a = (V_L s)† ∘L (quantumEffectCP B (π_L a) ∘L V_L t) := by
    intro s t a
    rw [KernelSet.ofFactorization_apply, quantumEffectCP_apply, adjoint_cfc_sqrt]
    simp only [V_L, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id, mul_def, ContinuousLinearMap.comp_assoc]
  have hKB : ∀ s t a, K s t a = (V_L s)† ∘L (π_L a ∘L (B ∘L V_L t)) := by
    intro s t a
    have hcomm : Commute B (π_L a) := NonUnitalStarAlgHom.mem_commutant_iff.mp hBcomm a
    rw [hK_sim s t a, quantumEffectCP_apply_of_commute hB0 hcomm]
    simp only [mul_def, ContinuousLinearMap.comp_assoc]
  have hKL : K ≤ L :=
    (le_iff_exists_commutant_op_of_minimal V_L π_L hfac_L
      isMinimalFactorization_diagDoubleRep).mpr ⟨B, hB0, hB1, hBcomm, hKB⟩
  have hK001 : K 0 0 1 = B := by
    have h1 := hKB 0 0 1
    simp only [V_L, ContinuousLinearMap.adjoint_id, map_one, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id] at h1
    exact h1
  have hL001 : L 0 0 1 = 1 := by
    have h1 := hfac_L 0 0 1
    simp only [V_L, ContinuousLinearMap.adjoint_id, map_one, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id] at h1
    exact h1
  have hK_ne_zero : K ≠ 0 := by
    intro h0
    have hB_zero : B = 0 := by
      simpa only [hK001, KernelSet.zero_apply] using
        congrArg (fun M : KernelSet (Fin 2) Mat2 C2Sum ↦ M 0 0 1) h0
    exact hB_not_scalar ⟨0, hB_zero.trans (zero_smul ℂ (1 : C2Sum →L[ℂ] C2Sum)).symm⟩
  have hK_ne_L : K ≠ L := by
    intro hEq
    have hB_one : B = 1 := by
      simpa only [hK001, hL001] using
        congrArg (fun M : KernelSet (Fin 2) Mat2 C2Sum ↦ M 0 0 1) hEq
    exact hB_not_scalar ⟨1, hB_one.trans (one_smul ℂ (1 : C2Sum →L[ℂ] C2Sum)).symm⟩
  have hK_not_smul : ¬ ∃ c : ℝ≥0, K = c • L := by
    rintro ⟨c, hc⟩
    have hc' := congrArg (fun M : KernelSet (Fin 2) Mat2 C2Sum ↦ M 0 0 1) hc
    rw [hK001, KernelSet.nnreal_smul_apply, hL001, ← Complex.coe_smul] at hc'
    exact hB_not_scalar ⟨((c : ℝ) : ℂ), hc'⟩
  have hnoncomm : ∃ a b : Mat2, a * b ≠ b * a := by
    let e0 : C2 := EuclideanSpace.single 0 1
    let e1 : C2 := EuclideanSpace.single 1 1
    refine ⟨rankOne ℂ e0 e1, rankOne ℂ e1 e0, fun hab ↦ ?_⟩
    have hval := DFunLike.congr_fun hab e0
    have he01 : ⟪e1, e0⟫_ℂ = 0 := by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]; simp [e0]
    have he00 : ⟪e0, e0⟫_ℂ = 1 := by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]; simp [e0]
    have he11 : ⟪e1, e1⟫_ℂ = 1 := by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]; simp [e1]
    have hne : e0 ≠ (0 : C2) := fun h0 ↦ by
      have := congrArg (fun v : C2 ↦ v 0) h0; simp [e0] at this
    simp only [mul_apply_eq_comp, rankOne_apply, he00, he01, he11, one_smul, zero_smul,
      map_zero] at hval
    exact hne hval
  exact ⟨K, L, V_L, π_L, B, hnoncomm, hfac_L, isMinimalFactorization_diagDoubleRep, hB0, hB1,
    hBcomm, hB_not_scalar, lt_of_le_of_ne (KernelSet.zero_le K) hK_ne_zero.symm,
    lt_of_le_of_ne hKL hK_ne_L, hK_ne_zero, hK_ne_L, hK_not_smul, hKB,
    quantumEffectCP_subunital hB0 hB1, isTraceClassCP_quantumEffectTraceClass B,
    fun ρ hρ ↦ traceClassTraceCLM_quantumEffectTraceClass_le hB0 hB1 hρ, hK_sim⟩

end NoncommutativeBlockWitnesses

end Papers.arxiv_2505_21037

end
