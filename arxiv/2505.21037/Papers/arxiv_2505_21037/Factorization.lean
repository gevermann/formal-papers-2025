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

public import PaperLib.Algebra.Category.StarAlgCat.Adjunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2505_21037.Basic

import Mathlib.Algebra.MonoidAlgebra.Module
import TauCeti.Analysis.InnerProductSpace.LinearCombination

/-!
# Factorization, Uniqueness of Minimal Realizations, and Group Algebra Kernels

This module formalizes the Stinespring-type factorization theorem and uniqueness of minimal
realizations (Section 2, Theorem 2) together with the group-algebra specialization (Section 3,
Remark 10) of Jorgensen and Tian, *"Factorization of positive definite kernels. Correspondences:
$C^{*}$-algebraic and operator valued context vs scalar valued kernels"* (`arXiv:2505.21037`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_21037.isGeneralizedPD_of_factorization`,
  `Papers.arxiv_2505_21037.KernelSet.ofFactorization`: converse direction constructing
  generalized positive definite kernels from $\ast$-representation factorizations.
* `Papers.arxiv_2505_21037.factorization_iff_isGeneralizedPD`,
  `Papers.arxiv_2505_21037.factorization_iff_isGeneralizedPD_and_isAdmissible`: complete
  factorization equivalences over unital $C^*$-algebras and admissible $\ast$-algebras.
* `Papers.arxiv_2505_21037.IsMinimalFactorization`, `Papers.arxiv_2505_21037.minimalEquiv`,
  `Papers.arxiv_2505_21037.existsUnique_minimal_equiv`,
  `Papers.arxiv_2505_21037.existsUnique_minimal_equiv_between`: minimality and uniqueness up
  to unitary equivalence of minimal realizations.
* `Papers.arxiv_2505_21037.IsGroupGeneralizedPD`,
  `Papers.arxiv_2505_21037.groupLinearKernel`,
  `Papers.arxiv_2505_21037.isGeneralizedPD_groupLinearKernel_iff`,
  `Papers.arxiv_2505_21037.isAdmissibleKernel_groupLinearKernel`,
  `Papers.arxiv_2505_21037.groupKernelRep`,
  `Papers.arxiv_2505_21037.group_factorization_iff_isGroupGeneralizedPD`,
  `Papers.arxiv_2505_21037.IsMinimalGroupFactorization`,
  `Papers.arxiv_2505_21037.existsUnique_minimal_group_equiv`,
  `Papers.arxiv_2505_21037.existsUnique_minimal_group_equiv_between`: group-algebra
  generalized positive definite kernels, automatic Hilbert-admissibility on $\mathbb{C}[G]$,
  unitary representation factorization, and uniqueness of minimal unitary realizations.
* `Papers.arxiv_2505_21037.matrixKernelExample`,
  `Papers.arxiv_2505_21037.exists_nontrivial_kernelSet_witness`,
  `Papers.arxiv_2505_21037.not_isGeneralizedPD_neg_matrixKernelExample`,
  `Papers.arxiv_2505_21037.permUnitaryRep`,
  `Papers.arxiv_2505_21037.permGroupKernelExample`,
  `Papers.arxiv_2505_21037.exists_nontrivial_nonabelian_groupKernel_witness`,
  `Papers.arxiv_2505_21037.not_isGroupGeneralizedPD_neg_permGroupKernelExample`:
  noncommutative $B(\mathbb{C}^2)$ and nonabelian $S_3$ witnesses.

## Source correspondence

* `gpd.tex`, Section 2, Theorem 2 (lines 250–318):
  `isGeneralizedPD_of_factorization`, `KernelSet.ofFactorization`,
  `factorization_iff_isGeneralizedPD`, `factorization_iff_isGeneralizedPD_and_isAdmissible`,
  `IsMinimalFactorization`, `minimalEquiv`, `existsUnique_minimal_equiv`,
  `existsUnique_minimal_equiv_between`.
* `gpd.tex`, Section 3, Remark 10 (lines 504–522):
  `IsGroupGeneralizedPD`, `groupLinearKernel`, `isGeneralizedPD_groupLinearKernel_iff`,
  `isAdmissibleKernel_groupLinearKernel`, `groupKernelRep`,
  `group_factorization_iff_isGroupGeneralizedPD`, `IsMinimalGroupFactorization`,
  `existsUnique_minimal_group_equiv`, `existsUnique_minimal_group_equiv_between`.

## Formalization Notes

None for the statements formalized in this module.
-/

public section

noncomputable section

open ComplexConjugate ContinuousLinearMap InnerProductSpace
open scoped ComplexOrder InnerProduct NNReal

namespace Papers.arxiv_2505_21037

/-! ### Stinespring-type factorization and uniqueness of minimal realizations -/

section FactorizationTheorem

universe u r r₁ r₂

/-- Every kernel factoring as $K(s,t)(a) = V(s)^* \pi(a) V(t)$ for a $\ast$-representation
$\pi : \mathfrak{A} \to L(\mathscr{L})$ is generalized positive definite. -/
theorem isGeneralizedPD_of_factorization {X A H : Type*} {ℒ : Type r}
    [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup ℒ] [InnerProductSpace ℂ ℒ] [CompleteSpace ℒ]
    (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₙₐ[ℂ] (ℒ →L[ℂ] ℒ))
    {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hfac : ∀ s t a, K s t a = (V s)† ∘L (π a ∘L V t)) :
    IsGeneralizedPD K := by
  rw [isGeneralizedPD_iff]
  intro N s a u
  have hsum : (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, K (s i) (s j) (star (a i) * a j) (u j)⟫_ℂ) =
      ⟪∑ i : Fin N, π (a i) (V (s i) (u i)), ∑ j : Fin N, π (a j) (V (s j) (u j))⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hfac (s i) (s j) (star (a i) * a j), ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      map_mul, map_star, ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_right]
  rw [hsum, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

/-- Bundled `KernelSet` version of `isGeneralizedPD_of_factorization` for unital
$C^*$-algebras. -/
def KernelSet.ofFactorization {X A H : Type*} {ℒ : Type r}
    [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup ℒ] [InnerProductSpace ℂ ℒ] [CompleteSpace ℒ]
    (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ)) : KernelSet X A H :=
  KernelSet.ofLinear (K := fun s t ↦
    { toFun a := (V s)† ∘L (π a ∘L V t)
      map_add' a b := by
        simp only [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      map_smul' c a := by
        simp only [map_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          RingHom.id_apply] })
    (isGeneralizedPD_of_factorization V π.toNonUnitalStarAlgHom fun _ _ _ ↦ rfl)

/-- Pointwise evaluation of `KernelSet.ofFactorization`. -/
@[simp]
theorem KernelSet.ofFactorization_apply {X A H : Type*} {ℒ : Type r}
    [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup ℒ] [InnerProductSpace ℂ ℒ] [CompleteSpace ℒ]
    (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ)) (s t : X) (a : A) :
    KernelSet.ofFactorization V π s t a = (V s)† ∘L (π a ∘L V t) := by
  simpa only [KernelSet.ofFactorization, LinearMap.coe_mk, AddHom.coe_mk] using
    KernelSet.ofLinear_apply (K := fun s t ↦
      { toFun a := (V s)† ∘L (π a ∘L V t)
        map_add' a b := by
          simp only [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
        map_smul' c a := by
          simp only [map_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
            RingHom.id_apply] })
      (isGeneralizedPD_of_factorization V π.toNonUnitalStarAlgHom fun _ _ _ ↦ rfl) s t a

/-- Main factorization equivalence over a unital $C^*$-algebra: a linear kernel
$K : X \times X \to L(\mathfrak{A}, L(H))$ is generalized positive definite if and only if it
factors as $K(s,t)(a) = V(s)^* \pi(a) V(t)$ for a Hilbert space $\mathscr{L}$, bounded operators
$V(t) : H \to \mathscr{L}$, and a unital $\ast$-representation
$\pi : \mathfrak{A} \to L(\mathscr{L})$. -/
theorem factorization_iff_isGeneralizedPD {X A H : Type u}
    [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))) :
    IsGeneralizedPD K ↔
      ∃ (ℒ : Type u) (_ : NormedAddCommGroup ℒ) (_ : InnerProductSpace ℂ ℒ)
        (_ : CompleteSpace ℒ) (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ)),
        ∀ s t a, K s t a = (V s)† ∘L (π a ∘L V t) := by
  constructor
  · intro hK
    have hadm := isAdmissibleKernel_of_cstarAlgebra hK
    refine ⟨KernelRKHS hK, inferInstance, inferInstance, inferInstance,
      kernelFactorV hK, kernelRep hK hadm, fun s t a ↦ ?_⟩
    exact (kernelFactorV_adjoint_comp_kernelRep_comp_kernelFactorV hK hadm s t a).symm
  · rintro ⟨ℒ, _, _, _, V, π, hfac⟩
    exact isGeneralizedPD_of_factorization V π.toNonUnitalStarAlgHom hfac

/-- Admissible $\ast$-algebra version of `factorization_iff_isGeneralizedPD`. -/
theorem factorization_iff_isGeneralizedPD_and_isAdmissible {X A H : Type u}
    [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))) :
    (IsGeneralizedPD K ∧ IsAdmissibleKernel K) ↔
      ∃ (ℒ : Type u) (_ : NormedAddCommGroup ℒ) (_ : InnerProductSpace ℂ ℒ)
        (_ : CompleteSpace ℒ) (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ)),
        ∀ s t a, K s t a = (V s)† ∘L (π a ∘L V t) := by
  constructor
  · rintro ⟨hK, hadm⟩
    refine ⟨KernelRKHS hK, inferInstance, inferInstance, inferInstance,
      kernelFactorV hK, kernelRep hK hadm, fun s t a ↦ ?_⟩
    exact (kernelFactorV_adjoint_comp_kernelRep_comp_kernelFactorV hK hadm s t a).symm
  · rintro ⟨ℒ, _, _, _, V, π, hfac⟩
    refine ⟨isGeneralizedPD_of_factorization V π.toNonUnitalStarAlgHom hfac,
      (isAdmissibleKernel_iff _).mpr fun a ↦ ?_⟩
    refine ⟨‖π a‖, norm_nonneg _, fun N s b u ↦ ?_⟩
    have hlhs : (∑ i : Fin N, ∑ j : Fin N,
          ⟪u i, K (s i) (s j) (star (a * b i) * (a * b j)) (u j)⟫_ℂ).re =
        ‖π a (∑ j : Fin N, π (b j) (V (s j) (u j)))‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), map_sum, sum_inner]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hfac, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right, map_mul, map_star,
        ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
        ContinuousLinearMap.adjoint_inner_right, map_mul, mul_apply_eq_comp,
        map_mul, mul_apply_eq_comp]
    have hrhs : (∑ i : Fin N, ∑ j : Fin N,
          ⟪u i, K (s i) (s j) (star (b i) * b j) (u j)⟫_ℂ).re =
        ‖∑ j : Fin N, π (b j) (V (s j) (u j))‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
      congr 1
      simp_rw [inner_sum, hfac, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right, map_mul, map_star,
        ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
        ContinuousLinearMap.adjoint_inner_right]
    rw [hlhs, hrhs, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((π a).le_opNorm _) 2

section MinimalRealization

variable {X A H : Type*} {ℒ : Type r}
  [Ring A] [StarRing A] [Algebra ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup ℒ] [InnerProductSpace ℂ ℒ] [CompleteSpace ℒ]

/-- Minimality of a factorization `(ℒ, V, π)`: the span of `{\pi(a) V(t) u}` is dense in `ℒ`. -/
def IsMinimalFactorization (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ)) : Prop :=
  (Submodule.span ℂ {η : ℒ | ∃ (a : A) (t : X) (u : H), π a (V t u) = η}).topologicalClosure = ⊤

/-- Definitional characterization of `IsMinimalFactorization`. -/
@[simp]
theorem isMinimalFactorization_iff (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ)) :
    IsMinimalFactorization V π ↔
      (Submodule.span ℂ {η : ℒ | ∃ (a : A) (t : X) (u : H), π a (V t u) = η}).topologicalClosure =
        ⊤ :=
  Iff.rfl

/-- The canonical factorization `(KernelRKHS hK, kernelFactorV hK, kernelRep hK hadm)` is
minimal. -/
theorem isMinimalFactorization_canonical
    {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K) (hadm : IsAdmissibleKernel K) :
    IsMinimalFactorization (kernelFactorV hK) (kernelRep hK hadm) := by
  have hset : {η : KernelRKHS hK |
        ∃ (a : A) (t : X) (u : H), kernelRep hK hadm a (kernelFactorV hK t u) = η} =
      {η : KernelRKHS hK | ∃ (t : X) (b : A) (v : H), kernelFeature hK t b v = η} := by
    ext η
    simp only [Set.mem_ofPred_eq, kernelRep_apply_kernelFactorV]
    exact ⟨fun ⟨a, t, u, h⟩ ↦ ⟨t, a, u, h⟩, fun ⟨t, a, u, h⟩ ↦ ⟨a, t, u, h⟩⟩
  rw [isMinimalFactorization_iff, hset]
  exact kernelFeature_dense hK

variable [CompleteSpace H]

private lemma inner_rep_factorV {V : X → (H →L[ℂ] ℒ)} {π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ)}
    {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hfac : ∀ s t a, K s t a = (V s)† ∘L (π a ∘L V t))
    (p q : X × A × H) :
    ⟪π p.2.1 (V p.1 p.2.2), π q.2.1 (V q.1 q.2.2)⟫_ℂ =
      ⟪p.2.2, K p.1 q.1 (star p.2.1 * q.2.1) q.2.2⟫_ℂ := by
  rw [hfac p.1 q.1 (star p.2.1 * q.2.1), ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, map_mul, map_star,
    ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right]

private def minimalIsometry {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K)
    (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ))
    (hfac : ∀ s t a, K s t a = (V s)† ∘L (π a ∘L V t)) :
    KernelRKHS hK →ₗᵢ[ℂ] ℒ := by
  let canonical :=
    Finsupp.linearCombination ℂ (fun p : X × A × H ↦ kernelFeature hK p.1 p.2.1 p.2.2)
  let target := Finsupp.linearCombination ℂ (fun p : X × A × H ↦ π p.2.1 (V p.1 p.2.2))
  have hdense : DenseRange canonical := denseRange_kernelFeatureCombination hK
  have hnorm : ∀ f, ‖target f‖ = ‖canonical f‖ := fun f ↦
    f.norm_linearCombination_eq_of_inner_eq fun p q ↦
      (inner_rep_factorV hfac p q).trans
        (inner_kernelFeature hK p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2).symm
  have hbound : ∃ C, ∀ f, ‖target f‖ ≤ C * ‖canonical f‖ := ⟨1, fun f ↦ by simp [hnorm f]⟩
  exact LinearIsometry.mk (target.extendOfNorm canonical).toLinearMap fun x ↦ by
    refine hdense.induction_on x (isClosed_eq (target.extendOfNorm canonical).continuous.norm
      continuous_norm) ?_
    intro f
    exact calc
      ‖target.extendOfNorm canonical (canonical f)‖ = ‖target f‖ :=
        congrArg norm (LinearMap.extendOfNorm_eq hdense hbound f)
      _ = ‖canonical f‖ := hnorm f

private lemma minimalIsometry_apply {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K)
    (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ))
    (hfac : ∀ s t a, K s t a = (V s)† ∘L (π a ∘L V t))
    (t : X) (a : A) (u : H) :
    minimalIsometry hK V π hfac (kernelFeature hK t a u) = π a (V t u) := by
  have hnorm : ∀ f : (X × A × H) →₀ ℂ,
      ‖Finsupp.linearCombination ℂ (fun p : X × A × H ↦ π p.2.1 (V p.1 p.2.2)) f‖ =
        ‖Finsupp.linearCombination ℂ
          (fun p : X × A × H ↦ kernelFeature hK p.1 p.2.1 p.2.2) f‖ := fun f ↦
    f.norm_linearCombination_eq_of_inner_eq fun p q ↦
      (inner_rep_factorV hfac p q).trans
        (inner_kernelFeature hK p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2).symm
  have happ := LinearMap.extendOfNorm_eq (denseRange_kernelFeatureCombination hK)
    ⟨1, fun f ↦ by simpa only [one_mul] using (hnorm f).le⟩ (Finsupp.single (t, a, u) 1)
  simpa only [minimalIsometry, LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe,
    Finsupp.linearCombination_single, one_smul] using happ

private lemma minimalIsometry_surjective {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ))
    (hfac : ∀ s t a, K s t a = (V s)† ∘L (π a ∘L V t))
    (hmin : IsMinimalFactorization V π) :
    Function.Surjective (minimalIsometry hK V π hfac) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [isMinimalFactorization_iff] at hmin
  rw [← hmin]
  apply Submodule.topologicalClosure_minimal
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, t, u, rfl⟩
    exact ⟨kernelFeature hK t a u, minimalIsometry_apply hK V π hfac t a u⟩
  · exact (minimalIsometry hK V π hfac).isometry.isClosedEmbedding.isClosed_range

private lemma minimalIsometry_unique {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K)
    (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ))
    (hfac : ∀ s t a, K s t a = (V s)† ∘L (π a ∘L V t))
    (T : KernelRKHS hK →ₗᵢ[ℂ] ℒ)
    (hT : ∀ t a u, T (kernelFeature hK t a u) = π a (V t u)) :
    T = minimalIsometry hK V π hfac := by
  have hdense : Dense (Submodule.span ℂ
      {η : KernelRKHS hK | ∃ (t : X) (b : A) (v : H), kernelFeature hK t b v = η} :
      Set (KernelRKHS hK)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (kernelFeature_dense hK)
  refine LinearIsometry.toContinuousLinearMap_injective (ContinuousLinearMap.ext_on hdense ?_)
  rintro _ ⟨t, a, u, rfl⟩
  rw [LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_toContinuousLinearMap,
    hT t a u, minimalIsometry_apply hK V π hfac t a u]

/-- Canonical unitary equivalence for a minimal factorization `(ℒ, V, π)` of `K`: a linear
isometry equivalence `KernelRKHS hK ≃ₗᵢ[ℂ] ℒ` intertwining `kernelFactorV hK` with `V` and
`kernelRep hK hadm` with `π`. -/
def minimalEquiv {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K)
    (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ))
    (hfac : ∀ s t a, K s t a = (V s)† ∘L (π a ∘L V t))
    (hmin : IsMinimalFactorization V π) :
    KernelRKHS hK ≃ₗᵢ[ℂ] ℒ :=
  LinearIsometryEquiv.ofSurjective (minimalIsometry hK V π hfac)
    (minimalIsometry_surjective hK V π hfac hmin)

/-- Action of `minimalEquiv` on generating feature vectors. -/
@[simp]
theorem minimalEquiv_apply_kernelFeature {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ))
    (hfac : ∀ s t a, K s t a = (V s)† ∘L (π a ∘L V t))
    (hmin : IsMinimalFactorization V π) (t : X) (a : A) (u : H) :
    minimalEquiv hK V π hfac hmin (kernelFeature hK t a u) = π a (V t u) :=
  minimalIsometry_apply hK V π hfac t a u

/-- `minimalEquiv` intertwines `kernelFactorV hK` with `V`. -/
theorem minimalEquiv_apply_kernelFactorV {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ))
    (hfac : ∀ s t a, K s t a = (V s)† ∘L (π a ∘L V t))
    (hmin : IsMinimalFactorization V π) (t : X) (u : H) :
    minimalEquiv hK V π hfac hmin (kernelFactorV hK t u) = V t u := by
  rw [kernelFactorV_apply, minimalEquiv_apply_kernelFeature, map_one, one_apply_eq_self]

/-- `minimalEquiv` intertwines `kernelRep hK hadm` with `π`. -/
@[simp]
theorem minimalEquiv_apply_kernelRep {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) (hadm : IsAdmissibleKernel K)
    (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ))
    (hfac : ∀ s t a, K s t a = (V s)† ∘L (π a ∘L V t))
    (hmin : IsMinimalFactorization V π) (a : A) (η : KernelRKHS hK) :
    minimalEquiv hK V π hfac hmin (kernelRep hK hadm a η) =
      π a (minimalEquiv hK V π hfac hmin η) := by
  let U := minimalEquiv hK V π hfac hmin
  refine (denseRange_kernelFeatureCombination hK).induction_on η
    (isClosed_eq (U.continuous.comp (kernelRep hK hadm a).continuous)
      ((π a).continuous.comp U.continuous)) fun f ↦ ?_
  induction f using Finsupp.induction with
  | zero => simp
  | single_add p z g hp hg ih =>
    simp only [map_add, map_smul, Finsupp.linearCombination_single] at ih ⊢
    have hp' : U (kernelRep hK hadm a (kernelFeature hK p.1 p.2.1 p.2.2)) =
        π a (U (kernelFeature hK p.1 p.2.1 p.2.2)) := by
      dsimp only [U]
      rw [kernelRep_apply_kernelFeature, minimalEquiv_apply_kernelFeature,
        minimalEquiv_apply_kernelFeature, map_mul, mul_apply_eq_comp]
    change z • U (kernelRep hK hadm a (kernelFeature hK p.1 p.2.1 p.2.2)) + _ =
      z • π a (U (kernelFeature hK p.1 p.2.1 p.2.2)) + _
    rw [hp', ih]

/-- Unitary uniqueness of minimal realizations: every minimal factorization `(ℒ, V, π)` admits a
unique linear isometry equivalence `KernelRKHS hK ≃ₗᵢ[ℂ] ℒ` intertwining `V` and `π`. -/
theorem existsUnique_minimal_equiv {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))}
    (hK : IsGeneralizedPD K) (hadm : IsAdmissibleKernel K)
    (V : X → (H →L[ℂ] ℒ)) (π : A →⋆ₐ[ℂ] (ℒ →L[ℂ] ℒ))
    (hfac : ∀ s t a, K s t a = (V s)† ∘L (π a ∘L V t))
    (hmin : IsMinimalFactorization V π) :
    ∃! U : KernelRKHS hK ≃ₗᵢ[ℂ] ℒ,
      (∀ t u, U (kernelFactorV hK t u) = V t u) ∧
        ∀ a η, U (kernelRep hK hadm a η) = π a (U η) := by
  refine ⟨minimalEquiv hK V π hfac hmin,
    ⟨minimalEquiv_apply_kernelFactorV hK V π hfac hmin,
      minimalEquiv_apply_kernelRep hK hadm V π hfac hmin⟩, ?_⟩
  rintro W ⟨hW_V, hW_rep⟩
  have hiso : W.toLinearIsometry = minimalIsometry hK V π hfac := by
    refine minimalIsometry_unique hK V π hfac W.toLinearIsometry fun t a u ↦ ?_
    change W (kernelFeature hK t a u) = π a (V t u)
    rw [← kernelRep_apply_kernelFactorV hK hadm a t u, hW_rep, hW_V]
  ext η
  exact congrArg (fun T : KernelRKHS hK →ₗᵢ[ℂ] ℒ ↦ T η) hiso

end MinimalRealization

/-- The canonical `KernelSet` factorization `(K.rkhs, K.factorV, K.rep)` is minimal. -/
theorem KernelSet.isMinimalFactorization {X A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (K : KernelSet X A H) :
    IsMinimalFactorization K.factorV K.rep := by
  have hcanon := isMinimalFactorization_canonical K.isGeneralizedPD
    (isAdmissibleKernel_of_cstarAlgebra K.isGeneralizedPD)
  rw [isMinimalFactorization_iff] at hcanon ⊢
  simpa only [KernelSet.factorV_def, KernelSet.rep_def] using hcanon

private lemma existsUnique_minimal_equiv_between_of_admissible
    {X A H : Type*} {ℒ₁ : Type r₁} {ℒ₂ : Type r₂}
    [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup ℒ₁] [InnerProductSpace ℂ ℒ₁] [CompleteSpace ℒ₁]
    [NormedAddCommGroup ℒ₂] [InnerProductSpace ℂ ℒ₂] [CompleteSpace ℒ₂]
    {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K) (hadm : IsAdmissibleKernel K)
    (V₁ : X → (H →L[ℂ] ℒ₁)) (π₁ : A →⋆ₐ[ℂ] (ℒ₁ →L[ℂ] ℒ₁))
    (hfac₁ : ∀ s t a, K s t a = (V₁ s)† ∘L (π₁ a ∘L V₁ t))
    (hmin₁ : IsMinimalFactorization V₁ π₁)
    (V₂ : X → (H →L[ℂ] ℒ₂)) (π₂ : A →⋆ₐ[ℂ] (ℒ₂ →L[ℂ] ℒ₂))
    (hfac₂ : ∀ s t a, K s t a = (V₂ s)† ∘L (π₂ a ∘L V₂ t))
    (hmin₂ : IsMinimalFactorization V₂ π₂) :
    ∃! U : ℒ₁ ≃ₗᵢ[ℂ] ℒ₂,
      (∀ t u, U (V₁ t u) = V₂ t u) ∧ ∀ a η, U (π₁ a η) = π₂ a (U η) := by
  let U₁ := minimalEquiv hK V₁ π₁ hfac₁ hmin₁
  let U₂ := minimalEquiv hK V₂ π₂ hfac₂ hmin₂
  refine ⟨U₁.symm.trans U₂, ⟨fun t u ↦ ?_, fun a η ↦ ?_⟩, fun W ⟨hW_V, hW_rep⟩ ↦ ?_⟩
  · simp only [LinearIsometryEquiv.trans_apply]
    have hV₁ : U₁ (kernelFactorV hK t u) = V₁ t u :=
      minimalEquiv_apply_kernelFactorV hK V₁ π₁ hfac₁ hmin₁ t u
    rw [← hV₁, U₁.symm_apply_apply]
    exact minimalEquiv_apply_kernelFactorV hK V₂ π₂ hfac₂ hmin₂ t u
  · simp only [LinearIsometryEquiv.trans_apply]
    have h1 : U₁.symm (π₁ a η) = kernelRep hK hadm a (U₁.symm η) := by
      apply U₁.injective
      rw [U₁.apply_symm_apply]
      exact (minimalEquiv_apply_kernelRep hK hadm V₁ π₁ hfac₁ hmin₁ a
        (U₁.symm η)).trans (congrArg (π₁ a) (U₁.apply_symm_apply η)) |>.symm
    rw [h1]
    exact minimalEquiv_apply_kernelRep hK hadm V₂ π₂ hfac₂ hmin₂ a (U₁.symm η)
  · have hW₁ : U₁.trans W = U₂ := by
      have huniq := existsUnique_minimal_equiv hK hadm V₂ π₂ hfac₂ hmin₂
      have hW_match : (∀ t u, (U₁.trans W) (kernelFactorV hK t u) = V₂ t u) ∧
          ∀ a η, (U₁.trans W) (kernelRep hK hadm a η) = π₂ a ((U₁.trans W) η) := by
        refine ⟨fun t u ↦ ?_, fun a η ↦ ?_⟩
        · simp only [LinearIsometryEquiv.trans_apply]
          rw [minimalEquiv_apply_kernelFactorV hK V₁ π₁ hfac₁ hmin₁ t u, hW_V]
        · simp only [LinearIsometryEquiv.trans_apply]
          rw [minimalEquiv_apply_kernelRep hK hadm V₁ π₁ hfac₁ hmin₁ a η, hW_rep]
      exact huniq.unique hW_match ⟨minimalEquiv_apply_kernelFactorV _ _ _ _ _,
        minimalEquiv_apply_kernelRep _ _ _ _ _ _⟩
    ext η
    have h2 := congrArg (fun T : KernelRKHS hK ≃ₗᵢ[ℂ] ℒ₂ ↦ T (U₁.symm η)) hW₁
    simpa only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply] using h2

/-- Any two minimal factorizations `(ℒ₁, V₁, π₁)` and `(ℒ₂, V₂, π₂)` of the same kernel `K` are
uniquely unitarily equivalent. -/
theorem existsUnique_minimal_equiv_between {X A H : Type*} {ℒ₁ : Type r₁} {ℒ₂ : Type r₂}
    [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup ℒ₁] [InnerProductSpace ℂ ℒ₁] [CompleteSpace ℒ₁]
    [NormedAddCommGroup ℒ₂] [InnerProductSpace ℂ ℒ₂] [CompleteSpace ℒ₂]
    (K : KernelSet X A H)
    (V₁ : X → (H →L[ℂ] ℒ₁)) (π₁ : A →⋆ₐ[ℂ] (ℒ₁ →L[ℂ] ℒ₁))
    (hfac₁ : ∀ s t a, K s t a = (V₁ s)† ∘L (π₁ a ∘L V₁ t))
    (hmin₁ : IsMinimalFactorization V₁ π₁)
    (V₂ : X → (H →L[ℂ] ℒ₂)) (π₂ : A →⋆ₐ[ℂ] (ℒ₂ →L[ℂ] ℒ₂))
    (hfac₂ : ∀ s t a, K s t a = (V₂ s)† ∘L (π₂ a ∘L V₂ t))
    (hmin₂ : IsMinimalFactorization V₂ π₂) :
    ∃! U : ℒ₁ ≃ₗᵢ[ℂ] ℒ₂,
      (∀ t u, U (V₁ t u) = V₂ t u) ∧ ∀ a η, U (π₁ a η) = π₂ a (U η) :=
  existsUnique_minimal_equiv_between_of_admissible K.isGeneralizedPD
    (isAdmissibleKernel_of_cstarAlgebra K.isGeneralizedPD)
    V₁ π₁ (fun s t a ↦ by rw [KernelSet.toLinearKernel_def]; exact hfac₁ s t a) hmin₁
    V₂ π₂ (fun s t a ↦ by rw [KernelSet.toLinearKernel_def]; exact hfac₂ s t a) hmin₂

end FactorizationTheorem

/-! ### Group algebra kernels and unitary representation factorizations -/

section GroupAlgebra

open scoped GroupStarAlgebra

universe u r r₁ r₂

section GroupDefs

variable {X G H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Linear extension of a group-indexed operator kernel $K : X \times X \times G \to L(H)$ to the
complex group $\ast$-algebra $\mathbb{C}[G]$. -/
def groupLinearKernel (K : X → X → G → (H →L[ℂ] H)) (s t : X) :
    MonoidAlgebra ℂ G →ₗ[ℂ] (H →L[ℂ] H) :=
  (Finsupp.linearCombination ℂ (K s t)).comp
    (MonoidAlgebra.coeffLinearEquiv ℂ : MonoidAlgebra ℂ G ≃ₗ[ℂ] (G →₀ ℂ)).toLinearMap

/-- Pointwise evaluation formula for `groupLinearKernel`. -/
theorem groupLinearKernel_apply (K : X → X → G → (H →L[ℂ] H)) (s t : X)
    (a : MonoidAlgebra ℂ G) :
    groupLinearKernel K s t a = Finsupp.linearCombination ℂ (K s t) a.coeff := by
  rfl

/-- Evaluation of `groupLinearKernel` on a basis monomial `MonoidAlgebra.single g c`. -/
@[simp]
theorem groupLinearKernel_apply_single (K : X → X → G → (H →L[ℂ] H)) (s t : X) (g : G) (c : ℂ) :
    groupLinearKernel K s t (MonoidAlgebra.single g c) = c • K s t g := by
  rw [groupLinearKernel_apply, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]

private lemma monoidAlgebra_eq_sum_single (a : MonoidAlgebra ℂ G) {T : Finset G}
    (hT : a.coeff.support ⊆ T) :
    a = ∑ g ∈ T, MonoidAlgebra.single g (a.coeff g) := by
  classical
  apply MonoidAlgebra.coeff_injective
  have hmap : (∑ g ∈ T, MonoidAlgebra.single g (a.coeff g)).coeff =
      ∑ g ∈ T, (MonoidAlgebra.single g (a.coeff g)).coeff :=
    map_sum (MonoidAlgebra.coeffAddEquiv : MonoidAlgebra ℂ G ≃+ (G →₀ ℂ)) _ T
  rw [hmap]
  simp_rw [MonoidAlgebra.coeff_single]
  have hsum : a.coeff = ∑ g ∈ a.coeff.support, Finsupp.single g (a.coeff g) :=
    (Finsupp.sum_single a.coeff).symm
  exact hsum.trans (Finset.sum_subset hT fun g _ hg ↦ by simp [Finsupp.notMem_support_iff.mp hg])

variable [Group G]

/-- Generalized positive definiteness for an operator-valued kernel indexed by a group $G$:
$\sum_{i,j=1}^N \langle u_i, K(s_i, s_j)(g_i^{-1} g_j) u_j \rangle_H \ge 0$ for all finite
tuples $(s_i)$, $(g_i)$, and $(u_i)$. -/
def IsGroupGeneralizedPD (K : X → X → G → (H →L[ℂ] H)) : Prop :=
  ∀ (N : ℕ) (s : Fin N → X) (g : Fin N → G) (u : Fin N → H),
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, ⟪u i, K (s i) (s j) ((g i)⁻¹ * g j) (u j)⟫_ℂ

/-- Definitional equality for `IsGroupGeneralizedPD`. -/
theorem isGroupGeneralizedPD_def (K : X → X → G → (H →L[ℂ] H)) :
    IsGroupGeneralizedPD K =
      (∀ (N : ℕ) (s : Fin N → X) (g : Fin N → G) (u : Fin N → H),
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, ⟪u i, K (s i) (s j) ((g i)⁻¹ * g j) (u j)⟫_ℂ) := by
  rfl

/-- Characterization of `IsGroupGeneralizedPD`. -/
@[simp]
theorem isGroupGeneralizedPD_iff (K : X → X → G → (H →L[ℂ] H)) :
    IsGroupGeneralizedPD K ↔
      ∀ (N : ℕ) (s : Fin N → X) (g : Fin N → G) (u : Fin N → H),
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, ⟪u i, K (s i) (s j) ((g i)⁻¹ * g j) (u j)⟫_ℂ :=
  Iff.rfl

/-- Generalized positive definiteness of the linearized kernel on $\mathbb{C}[G]$ is equivalent
to group generalized positive definiteness of $K$ on $G$. -/
theorem isGeneralizedPD_groupLinearKernel_iff {K : X → X → G → (H →L[ℂ] H)} :
    IsGeneralizedPD (groupLinearKernel K) ↔ IsGroupGeneralizedPD K := by
  rw [isGeneralizedPD_iff, isGroupGeneralizedPD_iff]
  constructor
  · intro hK N s g u
    have h := hK N s (fun i ↦ MonoidAlgebra.single (g i) 1) u
    have hterm (i j : Fin N) :
        groupLinearKernel K (s i) (s j)
            (star (MonoidAlgebra.single (g i) (1 : ℂ)) * MonoidAlgebra.single (g j) 1) =
          K (s i) (s j) ((g i)⁻¹ * g j) := by
      rw [MonoidAlgebra.star_single_of_group, star_one, MonoidAlgebra.single_mul_single, one_mul,
        groupLinearKernel_apply_single, one_smul]
    simpa only [hterm] using h
  · intro hK N s a u
    classical
    let T : Finset G := Finset.univ.biUnion fun i : Fin N ↦ (a i).coeff.support
    have hsub (i : Fin N) : (a i).coeff.support ⊆ T :=
      Finset.subset_biUnion_of_mem (fun k : Fin N ↦ (a k).coeff.support) (Finset.mem_univ i)
    have hpair (i j : Fin N) :
        ⟪u i, groupLinearKernel K (s i) (s j) (star (a i) * a j) (u j)⟫_ℂ =
          ∑ g ∈ T, ∑ h ∈ T,
            ⟪(a i).coeff g • u i, K (s i) (s j) (g⁻¹ * h) ((a j).coeff h • u j)⟫_ℂ := by
      have ha_i : a i = ∑ g ∈ T, MonoidAlgebra.single g ((a i).coeff g) :=
        monoidAlgebra_eq_sum_single (a i) (hsub i)
      have ha_j : a j = ∑ h ∈ T, MonoidAlgebra.single h ((a j).coeff h) :=
        monoidAlgebra_eq_sum_single (a j) (hsub j)
      conv_lhs => rw [ha_i, ha_j]
      rw [star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, MonoidAlgebra.star_single_of_group,
        MonoidAlgebra.single_mul_single, map_sum, FunLike.coe_sum,
        Finset.sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
      rw [groupLinearKernel_apply_single, smul_apply, inner_smul_right,
        ContinuousLinearMap.map_smul, inner_smul_left, inner_smul_right,
        Complex.star_def, starRingEnd_apply]
      ring
    have hsum : (∑ i : Fin N, ∑ j : Fin N,
          ⟪u i, groupLinearKernel K (s i) (s j) (star (a i) * a j) (u j)⟫_ℂ) =
        ∑ p ∈ (Finset.univ : Finset (Fin N)) ×ˢ T,
          ∑ q ∈ (Finset.univ : Finset (Fin N)) ×ˢ T,
            ⟪(a p.1).coeff p.2 • u p.1,
              K (s p.1) (s q.1) (p.2⁻¹ * q.2) ((a q.1).coeff q.2 • u q.1)⟫_ℂ := by
      simp_rw [hpair, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    let P := (Finset.univ : Finset (Fin N)) ×ˢ T
    let e := P.equivFin.symm
    have hreindex : (∑ p ∈ P, ∑ q ∈ P,
          ⟪(a p.1).coeff p.2 • u p.1,
            K (s p.1) (s q.1) (p.2⁻¹ * q.2) ((a q.1).coeff q.2 • u q.1)⟫_ℂ) =
        ∑ k : Fin P.card, ∑ l : Fin P.card,
          ⟪(a (e k).1.1).coeff (e k).1.2 • u (e k).1.1,
            K (s (e k).1.1) (s (e l).1.1) ((e k).1.2⁻¹ * (e l).1.2)
              ((a (e l).1.1).coeff (e l).1.2 • u (e l).1.1)⟫_ℂ := by
      rw [← Finset.sum_coe_sort P]
      refine (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [← Finset.sum_coe_sort P]
      exact (Equiv.sum_comp e _).symm
    rw [hsum, hreindex]
    exact hK P.card (fun k ↦ s (e k).1.1) (fun k ↦ (e k).1.2)
      (fun k ↦ (a (e k).1.1).coeff (e k).1.2 • u (e k).1.1)

private lemma kernelFeature_sum_mid {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K)
    {ι : Type*} (S : Finset ι) (t : X) (b : ι → A) (v : H) :
    kernelFeature hK t (∑ k ∈ S, b k) v = ∑ k ∈ S, kernelFeature hK t (b k) v := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine eq_of_inner_kernelFeature_eq hK fun s a u ↦ ?_
    simp
  | insert x S hx ih =>
    rw [Finset.sum_insert hx, kernelFeature_add_mid, ih, Finset.sum_insert hx]

private lemma norm_sum_kernelFeature_sq {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {K : X → X → (A →ₗ[ℂ] (H →L[ℂ] H))} (hK : IsGeneralizedPD K)
    (N : ℕ) (s : Fin N → X) (b : Fin N → A) (u : Fin N → H) :
    ‖∑ i : Fin N, kernelFeature hK (s i) (b i) (u i)‖ ^ 2 =
      (∑ i : Fin N, ∑ j : Fin N,
        ⟪u i, K (s i) (s j) (star (b i) * b j) (u j)⟫_ℂ).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
  refine congrArg Complex.re (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ inner_kernelFeature hK (s i) (s j) (b i) (b j) (u i) (u j)

/-- Every group generalized positive definite kernel is automatically Hilbert-admissible on
$\mathbb{C}[G]$: left multiplication by each group element is isometric on `KernelRKHS`, so
multiplication by $a \in \mathbb{C}[G]$ is bounded by the $\ell^1$-norm $\sum_g \|a(g)\|$. -/
theorem isAdmissibleKernel_groupLinearKernel {K : X → X → G → (H →L[ℂ] H)}
    (hK : IsGroupGeneralizedPD K) :
    IsAdmissibleKernel (groupLinearKernel K) := by
  have hKL : IsGeneralizedPD (groupLinearKernel K) :=
    isGeneralizedPD_groupLinearKernel_iff.mpr hK
  rw [isAdmissibleKernel_iff]
  intro a
  refine ⟨∑ g ∈ a.coeff.support, ‖a.coeff g‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
    fun N s b u ↦ ?_⟩
  let base : KernelRKHS hKL := ∑ i : Fin N, kernelFeature hKL (s i) (b i) (u i)
  let act : KernelRKHS hKL := ∑ i : Fin N, kernelFeature hKL (s i) (a * b i) (u i)
  have hact_eq : act = ∑ g ∈ a.coeff.support,
      a.coeff g • ∑ i : Fin N,
        kernelFeature hKL (s i) (MonoidAlgebra.single g 1 * b i) (u i) := by
    have ha : a = ∑ g ∈ a.coeff.support, MonoidAlgebra.single g (a.coeff g) :=
      monoidAlgebra_eq_sum_single a subset_rfl
    have hterm (i : Fin N) :
        kernelFeature hKL (s i) (a * b i) (u i) =
          ∑ g ∈ a.coeff.support,
            a.coeff g • kernelFeature hKL (s i) (MonoidAlgebra.single g 1 * b i) (u i) := by
      conv_lhs => rw [ha]
      rw [Finset.sum_mul, kernelFeature_sum_mid]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hs : MonoidAlgebra.single g (a.coeff g) =
          a.coeff g • MonoidAlgebra.single g (1 : ℂ) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hs, smul_mul_assoc, kernelFeature_smul_mid]
    calc act = ∑ i : Fin N, ∑ g ∈ a.coeff.support,
            a.coeff g • kernelFeature hKL (s i) (MonoidAlgebra.single g 1 * b i) (u i) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = ∑ g ∈ a.coeff.support, ∑ i : Fin N,
            a.coeff g • kernelFeature hKL (s i) (MonoidAlgebra.single g 1 * b i) (u i) :=
          Finset.sum_comm
      _ = ∑ g ∈ a.coeff.support,
            a.coeff g • ∑ i : Fin N,
              kernelFeature hKL (s i) (MonoidAlgebra.single g 1 * b i) (u i) :=
          Finset.sum_congr rfl fun g _ ↦ (Finset.smul_sum).symm
  have hiso (g : G) :
      ‖∑ i : Fin N, kernelFeature hKL (s i) (MonoidAlgebra.single g 1 * b i) (u i)‖ = ‖base‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sum_kernelFeature_sq, norm_sum_kernelFeature_sq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : star (MonoidAlgebra.single g (1 : ℂ) * b i) *
          (MonoidAlgebra.single g 1 * b j) = star (b i) * b j := by
      rw [star_mul, MonoidAlgebra.star_single_of_group, star_one, mul_assoc,
        ← mul_assoc (MonoidAlgebra.single g⁻¹ 1), MonoidAlgebra.single_mul_single,
        inv_mul_cancel, one_mul, ← MonoidAlgebra.one_def, one_mul]
    rw [hmul]
  have hnorm_le : ‖act‖ ≤ (∑ g ∈ a.coeff.support, ‖a.coeff g‖) * ‖base‖ := by
    rw [hact_eq]
    calc ‖∑ g ∈ a.coeff.support,
            a.coeff g • ∑ i : Fin N,
              kernelFeature hKL (s i) (MonoidAlgebra.single g 1 * b i) (u i)‖
        ≤ ∑ g ∈ a.coeff.support,
            ‖a.coeff g • ∑ i : Fin N,
              kernelFeature hKL (s i) (MonoidAlgebra.single g 1 * b i) (u i)‖ :=
          norm_sum_le _ _
      _ = ∑ g ∈ a.coeff.support, ‖a.coeff g‖ * ‖base‖ := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [norm_smul, hiso g]
      _ = (∑ g ∈ a.coeff.support, ‖a.coeff g‖) * ‖base‖ := (Finset.sum_mul _ _ _).symm
  have hsq : ‖act‖ ^ 2 ≤ (∑ g ∈ a.coeff.support, ‖a.coeff g‖) ^ 2 * ‖base‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  simpa only [act, base, norm_sum_kernelFeature_sq] using hsq

/-- Canonical unitary representation of $G$ on `KernelRKHS` associated with a group generalized
positive definite kernel `K`, obtained via `MonoidAlgebra.liftUnitary`. -/
def groupKernelRep {K : X → X → G → (H →L[ℂ] H)} (hK : IsGroupGeneralizedPD K) :
    G →* unitary
      (KernelRKHS (isGeneralizedPD_groupLinearKernel_iff.mpr hK) →L[ℂ]
        KernelRKHS (isGeneralizedPD_groupLinearKernel_iff.mpr hK)) :=
  (MonoidAlgebra.liftUnitary ℂ).symm
    (kernelRep (isGeneralizedPD_groupLinearKernel_iff.mpr hK)
      (isAdmissibleKernel_groupLinearKernel hK))

/-- Underlying bounded operator of `groupKernelRep hK g`. -/
@[simp]
theorem groupKernelRep_coe {K : X → X → G → (H →L[ℂ] H)} (hK : IsGroupGeneralizedPD K) (g : G) :
    (groupKernelRep hK g :
        KernelRKHS (isGeneralizedPD_groupLinearKernel_iff.mpr hK) →L[ℂ]
          KernelRKHS (isGeneralizedPD_groupLinearKernel_iff.mpr hK)) =
      kernelRep (isGeneralizedPD_groupLinearKernel_iff.mpr hK)
        (isAdmissibleKernel_groupLinearKernel hK) (MonoidAlgebra.single g 1) :=
  MonoidAlgebra.coe_liftUnitary_symm_apply ℂ _ g

/-- Canonical unitary factorization identity $V(s)^* U(g) V(t) = K(s,t)(g)$. -/
theorem kernelFactorV_adjoint_comp_groupKernelRep_comp_kernelFactorV [CompleteSpace H]
    {K : X → X → G → (H →L[ℂ] H)} (hK : IsGroupGeneralizedPD K) (s t : X) (g : G) :
    (kernelFactorV (isGeneralizedPD_groupLinearKernel_iff.mpr hK) s)† ∘L
        ((groupKernelRep hK g : _ →L[ℂ] _) ∘L
          kernelFactorV (isGeneralizedPD_groupLinearKernel_iff.mpr hK) t) =
      K s t g := by
  rw [groupKernelRep_coe, kernelFactorV_adjoint_comp_kernelRep_comp_kernelFactorV,
    groupLinearKernel_apply_single, one_smul]

private lemma groupLinearKernel_eq_factorization {ℒ : Type r} [CompleteSpace H]
    [NormedAddCommGroup ℒ] [InnerProductSpace ℂ ℒ] [CompleteSpace ℒ]
    {K : X → X → G → (H →L[ℂ] H)}
    {V : X → (H →L[ℂ] ℒ)} {U : G →* unitary (ℒ →L[ℂ] ℒ)}
    (hfac : ∀ s t g, K s t g = (V s)† ∘L ((U g : ℒ →L[ℂ] ℒ) ∘L V t))
    (s t : X) (a : MonoidAlgebra ℂ G) :
    groupLinearKernel K s t a = (V s)† ∘L (MonoidAlgebra.liftUnitary ℂ U a ∘L V t) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hx, hy]
  | single g c =>
    rw [groupLinearKernel_apply_single, MonoidAlgebra.liftUnitary_apply_single,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hfac s t g]

end GroupDefs

/-- Unitary factorization equivalence for group-indexed operator kernels: $K$ is group
generalized positive definite if and only if $K(s,t)(g) = V(s)^* U(g) V(t)$ for a Hilbert
space $\mathscr{L}$, bounded operators $V(t) : H \to \mathscr{L}$, and a unitary representation
$U : G \to^* \mathrm{unitary}(L(\mathscr{L}))$. -/
theorem group_factorization_iff_isGroupGeneralizedPD {X G H : Type u} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : X → X → G → (H →L[ℂ] H)) :
    IsGroupGeneralizedPD K ↔
      ∃ (ℒ : Type u) (_ : NormedAddCommGroup ℒ) (_ : InnerProductSpace ℂ ℒ)
        (_ : CompleteSpace ℒ) (V : X → (H →L[ℂ] ℒ)) (U : G →* unitary (ℒ →L[ℂ] ℒ)),
        ∀ s t g, K s t g = (V s)† ∘L ((U g : ℒ →L[ℂ] ℒ) ∘L V t) := by
  constructor
  · intro hK
    have hKL := isGeneralizedPD_groupLinearKernel_iff.mpr hK
    refine ⟨KernelRKHS hKL, inferInstance, inferInstance, inferInstance,
      kernelFactorV hKL, groupKernelRep hK, fun s t g ↦ ?_⟩
    exact (kernelFactorV_adjoint_comp_groupKernelRep_comp_kernelFactorV hK s t g).symm
  · rintro ⟨ℒ, _, _, _, V, U, hfac⟩
    have hKL : IsGeneralizedPD (groupLinearKernel K) :=
      isGeneralizedPD_of_factorization V (MonoidAlgebra.liftUnitary ℂ U).toNonUnitalStarAlgHom
        (groupLinearKernel_eq_factorization hfac)
    exact isGeneralizedPD_groupLinearKernel_iff.mp hKL

section GroupMinimality

variable {X G H : Type*} {ℒ : Type r} [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup ℒ] [InnerProductSpace ℂ ℒ] [CompleteSpace ℒ]

/-- Minimality of a unitary group factorization `(ℒ, V, U)`: the span of `{U(g) V(t) u}` is
dense in `ℒ`. -/
def IsMinimalGroupFactorization (V : X → (H →L[ℂ] ℒ)) (U : G →* unitary (ℒ →L[ℂ] ℒ)) : Prop :=
  (Submodule.span ℂ
    {η : ℒ | ∃ (g : G) (t : X) (u : H), (U g : ℒ →L[ℂ] ℒ) (V t u) = η}).topologicalClosure = ⊤

/-- Definitional characterization of `IsMinimalGroupFactorization`. -/
@[simp]
theorem isMinimalGroupFactorization_iff (V : X → (H →L[ℂ] ℒ))
    (U : G →* unitary (ℒ →L[ℂ] ℒ)) :
    IsMinimalGroupFactorization V U ↔
      (Submodule.span ℂ
        {η : ℒ | ∃ (g : G) (t : X) (u : H), (U g : ℒ →L[ℂ] ℒ) (V t u) = η}).topologicalClosure =
          ⊤ :=
  Iff.rfl

/-- Minimality of a unitary group factorization coincides with minimality of the corresponding
$\mathbb{C}[G]$ $\ast$-representation factorization. -/
theorem isMinimalGroupFactorization_iff_isMinimalFactorization (V : X → (H →L[ℂ] ℒ))
    (U : G →* unitary (ℒ →L[ℂ] ℒ)) :
    IsMinimalGroupFactorization V U ↔
      IsMinimalFactorization V (MonoidAlgebra.liftUnitary ℂ U) := by
  rw [isMinimalGroupFactorization_iff, isMinimalFactorization_iff]
  have hspan :
      Submodule.span ℂ
          {η : ℒ | ∃ (g : G) (t : X) (u : H), (U g : ℒ →L[ℂ] ℒ) (V t u) = η} =
        Submodule.span ℂ
          {η : ℒ | ∃ (a : MonoidAlgebra ℂ G) (t : X) (u : H),
            MonoidAlgebra.liftUnitary ℂ U a (V t u) = η} := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨g, t, u, rfl⟩
      refine Submodule.subset_span ⟨MonoidAlgebra.single g 1, t, u, ?_⟩
      simp
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, t, u, rfl⟩
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, add_apply]
        exact Submodule.add_mem _ hx hy
      | single g c =>
        rw [MonoidAlgebra.liftUnitary_apply_single, smul_apply]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨g, t, u, rfl⟩)
  rw [hspan]

/-- The canonical group factorization `(KernelRKHS, kernelFactorV, groupKernelRep)` is minimal. -/
theorem isMinimalGroupFactorization_canonical {K : X → X → G → (H →L[ℂ] H)}
    (hK : IsGroupGeneralizedPD K) :
    IsMinimalGroupFactorization
      (kernelFactorV (isGeneralizedPD_groupLinearKernel_iff.mpr hK)) (groupKernelRep hK) := by
  rw [isMinimalGroupFactorization_iff_isMinimalFactorization, groupKernelRep,
    Equiv.apply_symm_apply]
  exact isMinimalFactorization_canonical _ (isAdmissibleKernel_groupLinearKernel hK)

private lemma intertwines_liftUnitary_iff {ℒ₁ : Type r₁} {ℒ₂ : Type r₂}
    [NormedAddCommGroup ℒ₁] [InnerProductSpace ℂ ℒ₁] [CompleteSpace ℒ₁]
    [NormedAddCommGroup ℒ₂] [InnerProductSpace ℂ ℒ₂] [CompleteSpace ℒ₂]
    (U₁ : G →* unitary (ℒ₁ →L[ℂ] ℒ₁)) (U₂ : G →* unitary (ℒ₂ →L[ℂ] ℒ₂))
    (W : ℒ₁ ≃ₗᵢ[ℂ] ℒ₂) :
    (∀ a η, W (MonoidAlgebra.liftUnitary ℂ U₁ a η) =
        MonoidAlgebra.liftUnitary ℂ U₂ a (W η)) ↔
      ∀ g η, W ((U₁ g : ℒ₁ →L[ℂ] ℒ₁) η) = (U₂ g : ℒ₂ →L[ℂ] ℒ₂) (W η) := by
  constructor
  · intro h g η
    have h1 := h (MonoidAlgebra.single g 1) η
    simpa only [MonoidAlgebra.liftUnitary_apply_single, one_smul] using h1
  · intro h a η
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, add_apply, hx, hy]
    | single g c =>
      simp only [MonoidAlgebra.liftUnitary_apply_single, smul_apply, map_smul, h g η]

/-- Unitary uniqueness of minimal group realizations against the canonical RKHS realization. -/
theorem existsUnique_minimal_group_equiv [CompleteSpace H]
    {K : X → X → G → (H →L[ℂ] H)} (hK : IsGroupGeneralizedPD K)
    (V : X → (H →L[ℂ] ℒ)) (U : G →* unitary (ℒ →L[ℂ] ℒ))
    (hfac : ∀ s t g, K s t g = (V s)† ∘L ((U g : ℒ →L[ℂ] ℒ) ∘L V t))
    (hmin : IsMinimalGroupFactorization V U) :
    ∃! W : KernelRKHS (isGeneralizedPD_groupLinearKernel_iff.mpr hK) ≃ₗᵢ[ℂ] ℒ,
      (∀ t u, W (kernelFactorV (isGeneralizedPD_groupLinearKernel_iff.mpr hK) t u) = V t u) ∧
        ∀ g η, W ((groupKernelRep hK g : _ →L[ℂ] _) η) = (U g : ℒ →L[ℂ] ℒ) (W η) := by
  have hKL := isGeneralizedPD_groupLinearKernel_iff.mpr hK
  have hadm := isAdmissibleKernel_groupLinearKernel hK
  have huniq := existsUnique_minimal_equiv hKL hadm V (MonoidAlgebra.liftUnitary ℂ U)
    (groupLinearKernel_eq_factorization hfac)
    ((isMinimalGroupFactorization_iff_isMinimalFactorization V U).mp hmin)
  have hrep : MonoidAlgebra.liftUnitary ℂ (groupKernelRep hK) = kernelRep hKL hadm :=
    Equiv.apply_symm_apply (MonoidAlgebra.liftUnitary ℂ) _
  convert huniq using 1
  ext W
  rw [← hrep]
  exact and_congr_right fun _ ↦ (intertwines_liftUnitary_iff (groupKernelRep hK) U W).symm

/-- Any two minimal unitary realizations `(ℒ₁, V₁, U₁)` and `(ℒ₂, V₂, U₂)` of the same group
kernel `K` are uniquely unitarily equivalent. -/
theorem existsUnique_minimal_group_equiv_between {ℒ₁ : Type r₁} {ℒ₂ : Type r₂} [CompleteSpace H]
    [NormedAddCommGroup ℒ₁] [InnerProductSpace ℂ ℒ₁] [CompleteSpace ℒ₁]
    [NormedAddCommGroup ℒ₂] [InnerProductSpace ℂ ℒ₂] [CompleteSpace ℒ₂]
    {K : X → X → G → (H →L[ℂ] H)} (hK : IsGroupGeneralizedPD K)
    (V₁ : X → (H →L[ℂ] ℒ₁)) (U₁ : G →* unitary (ℒ₁ →L[ℂ] ℒ₁))
    (hfac₁ : ∀ s t g, K s t g = (V₁ s)† ∘L ((U₁ g : ℒ₁ →L[ℂ] ℒ₁) ∘L V₁ t))
    (hmin₁ : IsMinimalGroupFactorization V₁ U₁)
    (V₂ : X → (H →L[ℂ] ℒ₂)) (U₂ : G →* unitary (ℒ₂ →L[ℂ] ℒ₂))
    (hfac₂ : ∀ s t g, K s t g = (V₂ s)† ∘L ((U₂ g : ℒ₂ →L[ℂ] ℒ₂) ∘L V₂ t))
    (hmin₂ : IsMinimalGroupFactorization V₂ U₂) :
    ∃! W : ℒ₁ ≃ₗᵢ[ℂ] ℒ₂,
      (∀ t u, W (V₁ t u) = V₂ t u) ∧
        ∀ g η, W ((U₁ g : ℒ₁ →L[ℂ] ℒ₁) η) = (U₂ g : ℒ₂ →L[ℂ] ℒ₂) (W η) := by
  have huniq := existsUnique_minimal_equiv_between_of_admissible
    (isGeneralizedPD_groupLinearKernel_iff.mpr hK) (isAdmissibleKernel_groupLinearKernel hK)
    V₁ (MonoidAlgebra.liftUnitary ℂ U₁) (groupLinearKernel_eq_factorization hfac₁)
    ((isMinimalGroupFactorization_iff_isMinimalFactorization V₁ U₁).mp hmin₁)
    V₂ (MonoidAlgebra.liftUnitary ℂ U₂) (groupLinearKernel_eq_factorization hfac₂)
    ((isMinimalGroupFactorization_iff_isMinimalFactorization V₂ U₂).mp hmin₂)
  convert huniq using 1
  ext W
  exact and_congr_right fun _ ↦ (intertwines_liftUnitary_iff U₁ U₂ W).symm

end GroupMinimality

end GroupAlgebra

/-! ### Non-vacuity and noncommutative / nonabelian witnesses -/

section Witnesses

open scoped GroupStarAlgebra

/-- Concrete noncommutative kernel over $B(\mathbb{C}^2)$ on `Fin 2` factored through the
identity representation. -/
def matrixKernelExample :
    KernelSet (Fin 2) (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2)) :=
  KernelSet.ofFactorization (fun _ : Fin 2 ↦ ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)))
    (StarAlgHom.id ℂ _)

/-- Positive witness over the noncommutative unital $C^*$-algebra $B(\mathbb{C}^2)$: a
nondegenerate generalized positive definite kernel in `KernelSet` with `K ≠ 0` and nontrivial
minimal RKHS. -/
theorem exists_nontrivial_kernelSet_witness :
    ∃ (K : KernelSet (Fin 2)
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (EuclideanSpace ℂ (Fin 2))),
      K ≠ 0 ∧ Nontrivial K.rkhs := by
  refine ⟨matrixKernelExample, fun h0 ↦ ?_, ?_⟩
  · have happ := congrArg
      (fun M : KernelSet (Fin 2)
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          (EuclideanSpace ℂ (Fin 2)) ↦
        M 0 0 1) h0
    simp only [matrixKernelExample, KernelSet.zero_apply, KernelSet.ofFactorization_apply,
      StarAlgHom.coe_id, id_eq, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.comp_id] at happ
    exact one_ne_zero happ
  · let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    refine ⟨⟨matrixKernelExample.feature 0 1 e0, 0, fun hzero ↦ ?_⟩⟩
    have hnorm : ‖matrixKernelExample.feature 0 1 e0‖ ^ 2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), KernelSet.inner_feature]
      simp [matrixKernelExample, ContinuousLinearMap.adjoint_id, e0]
    rw [hzero, norm_zero, sq, mul_zero] at hnorm
    exact zero_ne_one hnorm

/-- Negative witness: negating `matrixKernelExample` violates `IsGeneralizedPD`. -/
theorem not_isGeneralizedPD_neg_matrixKernelExample :
    ¬ IsGeneralizedPD (-matrixKernelExample.toLinearKernel) := by
  intro hneg
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have h1 := (isGeneralizedPD_iff _).mp hneg 1 (fun _ ↦ (0 : Fin 2))
    (fun _ ↦ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) (fun _ ↦ e0)
  have hval : (∑ i : Fin 1, ∑ j : Fin 1,
        ⟪e0, (-matrixKernelExample.toLinearKernel) 0 0 (star 1 * 1) e0⟫_ℂ) = (-1 : ℂ) := by
    simp [KernelSet.toLinearKernel_def, matrixKernelExample, ContinuousLinearMap.adjoint_id, e0]
  rw [hval] at h1
  have hre : (0 : ℝ) ≤ -1 := h1.1
  linarith

private def permIso (σ : Equiv.Perm (Fin 3)) :
    EuclideanSpace ℂ (Fin 3) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3) where
  toLinearMap :=
    { toFun v := (EuclideanSpace.equiv (Fin 3) ℂ).symm fun i ↦ v (σ⁻¹ i)
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp σ⁻¹ (fun i ↦ ‖v i‖ ^ 2)

private lemma permIso_apply (σ : Equiv.Perm (Fin 3)) (v : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    permIso σ v i = v (σ⁻¹ i) := by
  rfl

private lemma permIso_mul (σ τ : Equiv.Perm (Fin 3)) :
    (permIso (σ * τ)).toContinuousLinearMap =
      (permIso σ).toContinuousLinearMap * (permIso τ).toContinuousLinearMap := by
  ext v i
  simp [permIso_apply, mul_apply_eq_comp, Equiv.Perm.mul_def]

private lemma permIso_one :
    (permIso (1 : Equiv.Perm (Fin 3))).toContinuousLinearMap = 1 := by
  ext v i
  simp [permIso_apply, Equiv.Perm.one_def]

private lemma permIso_adjoint (σ : Equiv.Perm (Fin 3)) :
    ((permIso σ).toContinuousLinearMap)† = (permIso σ⁻¹).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    LinearIsometry.coe_toContinuousLinearMap, permIso_apply, inv_inv]
  have h := (Equiv.sum_comp σ (fun i ↦ v i * star (u (σ⁻¹ i)))).symm
  simpa only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] using h

/-- Unitary permutation representation of the nonabelian symmetric group $S_3$ on
$\mathbb{C}^3$. -/
def permUnitaryRep :
    Equiv.Perm (Fin 3) →*
      unitary (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) where
  toFun σ :=
    ⟨(permIso σ).toContinuousLinearMap, by
      rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, permIso_adjoint,
        ← permIso_mul, ← permIso_mul, inv_mul_cancel, mul_inv_cancel, permIso_one]
      exact ⟨rfl, rfl⟩⟩
  map_one' := Subtype.ext permIso_one
  map_mul' σ τ := Subtype.ext (permIso_mul σ τ)

/-- Pointwise coordinate formula for `permUnitaryRep`. -/
@[simp]
theorem permUnitaryRep_apply (σ : Equiv.Perm (Fin 3)) (v : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    (permUnitaryRep σ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) v i =
      v (σ⁻¹ i) := by
  rfl

/-- Concrete group-indexed operator kernel over the nonabelian group $S_3$ on `Fin 2`. -/
def permGroupKernelExample :
    Fin 2 → Fin 2 → Equiv.Perm (Fin 3) →
      (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) :=
  fun _ _ σ ↦ (permUnitaryRep σ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))

/-- `permGroupKernelExample` is group generalized positive definite. -/
theorem isGroupGeneralizedPD_permGroupKernelExample :
    IsGroupGeneralizedPD permGroupKernelExample :=
  (group_factorization_iff_isGroupGeneralizedPD permGroupKernelExample).mpr
    ⟨EuclideanSpace ℂ (Fin 3), inferInstance, inferInstance, inferInstance,
      fun _ ↦ ContinuousLinearMap.id ℂ _, permUnitaryRep, fun _ _ _ ↦ by
        simp [permGroupKernelExample, ContinuousLinearMap.adjoint_id]⟩

/-- Positive witness over the nonabelian symmetric group $S_3$: `permGroupKernelExample` is
group generalized positive definite, genuinely noncommutative on $S_3$, and has nontrivial
minimal RKHS. -/
theorem exists_nontrivial_nonabelian_groupKernel_witness :
    ∃ (K : Fin 2 → Fin 2 → Equiv.Perm (Fin 3) →
        (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)))
      (hK : IsGroupGeneralizedPD K),
      (∃ σ τ : Equiv.Perm (Fin 3), K 0 0 (σ * τ) ≠ K 0 0 (τ * σ)) ∧
        Nontrivial (KernelRKHS (isGeneralizedPD_groupLinearKernel_iff.mpr hK)) := by
  refine ⟨permGroupKernelExample, isGroupGeneralizedPD_permGroupKernelExample, ?_, ?_⟩
  · refine ⟨Equiv.swap 0 1, Equiv.swap 1 2, fun heq ↦ ?_⟩
    let e0 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
    have hval := congrArg (fun T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) ↦
      T e0 2) heq
    have h1 : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹) 2 = 1 := by
      decide
    have h2 : ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3))⁻¹) 2 = 0 := by
      decide
    simp only [permGroupKernelExample, permUnitaryRep_apply, h1, h2] at hval
    have he1 : e0 1 = 0 := by simp [e0, EuclideanSpace.single]
    have he0 : e0 0 = 1 := by simp [e0, EuclideanSpace.single]
    rw [he1, he0] at hval
    exact zero_ne_one hval
  · let e0 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
    let hKL := isGeneralizedPD_groupLinearKernel_iff.mpr
      isGroupGeneralizedPD_permGroupKernelExample
    refine ⟨⟨kernelFeature hKL 0 1 e0, 0, fun hzero ↦ ?_⟩⟩
    have hnorm : ‖kernelFeature hKL 0 1 e0‖ ^ 2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_kernelFeature, star_one, one_mul,
        MonoidAlgebra.one_def, groupLinearKernel_apply_single, one_smul]
      simp [permGroupKernelExample, e0]
    rw [hzero, norm_zero, sq, mul_zero] at hnorm
    exact zero_ne_one hnorm

/-- Negative witness: negating `permGroupKernelExample` violates `IsGroupGeneralizedPD`. -/
theorem not_isGroupGeneralizedPD_neg_permGroupKernelExample :
    ¬ IsGroupGeneralizedPD (fun s t g ↦ -permGroupKernelExample s t g) := by
  intro hneg
  let e0 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  have h1 := (isGroupGeneralizedPD_iff _).mp hneg 1 (fun _ ↦ (0 : Fin 2))
    (fun _ ↦ (1 : Equiv.Perm (Fin 3))) (fun _ ↦ e0)
  have hval : (∑ i : Fin 1, ∑ j : Fin 1,
        ⟪e0, (-permGroupKernelExample 0 0 (1⁻¹ * 1)) e0⟫_ℂ) = (-1 : ℂ) := by
    simp [permGroupKernelExample, e0]
  rw [hval] at h1
  have hre : (0 : ℝ) ≤ -1 := h1.1
  linarith

end Witnesses

end Papers.arxiv_2505_21037

end
