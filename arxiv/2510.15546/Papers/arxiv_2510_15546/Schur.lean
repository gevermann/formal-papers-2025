module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Bounded Symmetric Extensions, Nonnegative Form Operators, and the Discrete Schur Test

Operator-theoretic infrastructure for bounded realizations and essential self-adjointness of
discrete Hodge Laplacians on weighted simplicial complexes:
1. **Bounded symmetric operators on dense cores**: `extendBoundedSymmetric`, uniqueness, norm
   bound, self-adjointness, `A.closure = (T : H →ₗ[ℂ] H).toPMap ⊤`, and essential self-adjointness.
2. **Bounded nonnegative Hermitian forms**: `norm_sesq_le_sqrt_mul_sqrt`, `norm_sesq_le_of_bdd`,
   and unique positive Riesz operator `operatorOfBoundedNonnegForm` on a dense submodule `D ≤ H`.
3. **Discrete Schur test on $\ell^2(\iota)$**: `schurDegree`, `schurDegreeSup`, bounded self-adjoint
   `schurOp` for signed real symmetric kernels, and `‖schurOp‖ ≤ schurDegreeSup w`.
4. **Bounded real diagonal multiplication $\mathcal{Q}(V)$ on $\ell^2(\iota)$**: `diagMulOp`,
   self-adjointness, positivity, `‖diagMulOp V hV‖ = sSup |V|`, and `diagMulOp_const`.
5. **Concrete signed witness on `Fin 2`** with off-diagonal entry `-1`.

## Main declarations

* `Papers.arxiv_2510_15546`: `extendBoundedSymmetric`, `extendBoundedSymmetric_apply`,
  `extendBoundedSymmetric_unique`, `isSelfAdjoint_extendBoundedSymmetric`,
  `opNorm_extendBoundedSymmetric_le`, `closure_eq_extendBoundedSymmetric`,
  `isEssentiallySelfAdjoint_of_bounded_on_dense`,
  `hasUniqueSelfAdjointExtension_of_bounded_on_dense`, `norm_sesq_le_sqrt_mul_sqrt`,
  `norm_sesq_le_of_bdd`, `operatorOfBoundedNonnegForm`, `inner_operatorOfBoundedNonnegForm`,
  `isSelfAdjoint_operatorOfBoundedNonnegForm`, `isPositive_operatorOfBoundedNonnegForm`,
  `nonneg_operatorOfBoundedNonnegForm`, `opNorm_operatorOfBoundedNonnegForm_le`,
  `operatorOfBoundedNonnegForm_unique`, `schurDegree`, `schurDegreeSup`,
  `summable_schurKernel_mul`, `schurOp`, `schurOp_apply`, `isSelfAdjoint_schurOp`,
  `opNorm_schurOp_le`, `opNorm_schurOp_le_of_forall`, `diagMulOp`, `diagMulOp_apply`,
  `isSelfAdjoint_diagMulOp`, `isPositive_diagMulOp_of_nonneg`, `opNorm_diagMulOp_le`,
  `opNorm_diagMulOp_eq`, `opNorm_diagMulOp_le_of_forall`, `diagMulOp_const`,
  `opNorm_diagMulOp_const`, `signedFin2Kernel`, `signedFin2Potential`,
  `opNorm_schurOp_signedFin2Kernel`, `opNorm_schurOp_add_diagMulOp_signedFin2_le`.

## Source correspondence

Corresponds to `0712_v26.tex`:
* `\label{rem:HT}`: `extendBoundedSymmetric`, `isSelfAdjoint_extendBoundedSymmetric`,
  `closure_eq_extendBoundedSymmetric`, `isEssentiallySelfAdjoint_of_bounded_on_dense`.
* `\label{lem:form-bounds}`: `norm_sesq_le_sqrt_mul_sqrt`, `norm_sesq_le_of_bdd`,
  `operatorOfBoundedNonnegForm`, `opNorm_operatorOfBoundedNonnegForm_le`.
* `\label{prop:schur}`: `schurDegree`, `schurDegreeSup`, `schurOp`, `isSelfAdjoint_schurOp`,
  `opNorm_schurOp_le`, `opNorm_schurOp_le_of_forall`.
* `\label{thm:kn-esa}`: `diagMulOp`, `isSelfAdjoint_diagMulOp`, `opNorm_diagMulOp_eq`,
  `diagMulOp_const`.

## Formalization Notes

None.
-/

public section
noncomputable section
open Filter Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal

namespace Papers.arxiv_2510_15546

/-! ### 1. Essential Self-Adjointness via Boundedness on a Dense Core -/

section ExtendBoundedSymmetric
private lemma isClosed_toPMap_top {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) : ((T : H →ₗ[ℂ] H).toPMap ⊤).IsClosed := by
  have heq : (((T : H →ₗ[ℂ] H).toPMap ⊤).graph : Set (H × H)) =
      (fun p : H × H ↦ p.2 - T p.1) ⁻¹' {0} := by
    ext ⟨x, y⟩; simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, LinearMap.toPMap_domain,
      Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero]
    exact ⟨by rintro ⟨⟨_, _⟩, rfl, rfl⟩; rfl, fun hy ↦ ⟨⟨x, trivial⟩, rfl, hy.symm⟩⟩
  rw [LinearPMap.IsClosed, heq]
  exact isClosed_singleton.preimage (continuous_snd.sub (T.continuous.comp continuous_fst))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Continuous linear extension to `H` of a bounded partial linear map `A : H →ₗ.[ℂ] H`. -/
def extendBoundedSymmetric (A : H →ₗ.[ℂ] H)
    (hbdd : ∃ C : ℝ, ∀ x : A.domain, ‖A x‖ ≤ C * ‖(x : H)‖) : H →L[ℂ] H :=
  (A.toFun.mkContinuous hbdd.choose hbdd.choose_spec).extend (Submodule.subtypeL A.domain)

theorem extendBoundedSymmetric_def (A : H →ₗ.[ℂ] H)
    (hbdd : ∃ C : ℝ, ∀ x : A.domain, ‖A x‖ ≤ C * ‖(x : H)‖) :
    extendBoundedSymmetric A hbdd =
      (A.toFun.mkContinuous hbdd.choose hbdd.choose_spec).extend (Submodule.subtypeL A.domain) := by
  rfl

section DenseBdd
variable {A : H →ₗ.[ℂ] H} (hdense : Dense (A.domain : Set H))
include hdense

@[simp] theorem extendBoundedSymmetric_apply (hbdd : ∃ C : ℝ, ∀ x : A.domain, ‖A x‖ ≤ C * ‖(x : H)‖)
    (x : A.domain) : extendBoundedSymmetric A hbdd (x : H) = A x :=
  ContinuousLinearMap.extend_eq (A.toFun.mkContinuous hbdd.choose hbdd.choose_spec)
    hdense.denseRange_val isUniformEmbedding_subtype_val.isUniformInducing x

/-- Viewed on `⊤`, `extendBoundedSymmetric A hbdd` extends `A` as a partial linear map. -/
theorem le_toPMap_extendBoundedSymmetric (hbdd : ∃ C : ℝ, ∀ x : A.domain, ‖A x‖ ≤ C * ‖(x : H)‖) :
    A ≤ (extendBoundedSymmetric A hbdd : H →ₗ[ℂ] H).toPMap ⊤ :=
  ⟨fun _ _ ↦ trivial, fun x y hxy ↦ by
    change A x = extendBoundedSymmetric A hbdd (y : H)
    rw [← hxy, extendBoundedSymmetric_apply hdense hbdd x]⟩

/-- Uniqueness of the continuous linear extension of a densely defined bounded operator. -/
theorem extendBoundedSymmetric_unique (hbdd : ∃ C : ℝ, ∀ x : A.domain, ‖A x‖ ≤ C * ‖(x : H)‖)
    {S : H →L[ℂ] H} (hS : ∀ x : A.domain, S (x : H) = A x) : S = extendBoundedSymmetric A hbdd :=
  (ContinuousLinearMap.extend_unique _ hdense.denseRange_val
    isUniformEmbedding_subtype_val.isUniformInducing S (by ext x; exact hS x)).symm

/-- If `A` is densely defined, symmetric, and bounded on `A.domain`, then
`extendBoundedSymmetric A hbdd` is self-adjoint on `H`. -/
theorem isSelfAdjoint_extendBoundedSymmetric (hsym : A.IsFormalAdjoint A)
    (hbdd : ∃ C : ℝ, ∀ x : A.domain, ‖A x‖ ≤ C * ‖(x : H)‖) :
    IsSelfAdjoint (extendBoundedSymmetric A hbdd) := by
  set T := extendBoundedSymmetric A hbdd
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
  refine closure_minimal (fun u hu ↦ ?_)
    (isClosed_eq (T.continuous.inner continuous_const) (continuous_id.inner continuous_const))
    (hdense x)
  refine closure_minimal (fun v hv ↦ ?_)
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner T.continuous))
    (hdense y)
  change ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ
  rw [extendBoundedSymmetric_apply hdense hbdd ⟨u, hu⟩,
    extendBoundedSymmetric_apply hdense hbdd ⟨v, hv⟩]; exact hsym ⟨u, hu⟩ ⟨v, hv⟩

/-- Any nonnegative bound `‖A x‖ ≤ C * ‖x‖` on `A.domain` passes to the operator norm. -/
theorem opNorm_extendBoundedSymmetric_le (hbdd : ∃ C : ℝ, ∀ x : A.domain, ‖A x‖ ≤ C * ‖(x : H)‖)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x : A.domain, ‖A x‖ ≤ C * ‖(x : H)‖) :
    ‖extendBoundedSymmetric A hbdd‖ ≤ C := by
  set T := extendBoundedSymmetric A hbdd
  refine T.opNorm_le_bound hC fun x ↦ closure_minimal (fun u hu ↦ ?_)
    (isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)) (hdense x)
  change ‖T u‖ ≤ C * ‖u‖; rw [extendBoundedSymmetric_apply hdense hbdd ⟨u, hu⟩]
  exact hbound ⟨u, hu⟩

/-- For a densely defined bounded partial linear map `A`, `A.closure` equals
`extendBoundedSymmetric A hbdd` viewed as a partial linear map on `⊤`. -/
theorem closure_eq_extendBoundedSymmetric (hbdd : ∃ C : ℝ, ∀ x : A.domain, ‖A x‖ ≤ C * ‖(x : H)‖) :
    A.closure = (extendBoundedSymmetric A hbdd : H →ₗ[ℂ] H).toPMap ⊤ := by
  set T := extendBoundedSymmetric A hbdd
  set B : H →ₗ.[ℂ] H := (T : H →ₗ[ℂ] H).toPMap ⊤
  have hB_closed : B.IsClosed := isClosed_toPMap_top T
  have hAB : A ≤ B := le_toPMap_extendBoundedSymmetric hdense hbdd
  have hAc : A.IsClosable := hB_closed.isClosable.leIsClosable hAB
  have hle : A.closure ≤ B := by
    simpa only [hB_closed.closure_eq] using hB_closed.isClosable.closure_mono hAB
  refine LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 fun x _ ↦ ?_)
  have himg : (fun z : H ↦ (z, T z)) '' (A.domain : Set H) ⊆ (A.graph : Set (H × H)) := by
    rintro _ ⟨u, hu, rfl⟩
    exact A.mem_graph_iff.mpr
      ⟨⟨u, hu⟩, rfl, (extendBoundedSymmetric_apply hdense hbdd ⟨u, hu⟩).symm⟩
  have hx_im : (x, T x) ∈ (fun z : H ↦ (z, T z)) '' _root_.closure (A.domain : Set H) := by
    rw [hdense.closure_eq]; exact ⟨x, Set.mem_univ x, rfl⟩
  have hx_gr : (x, T x) ∈ A.closure.graph := by
    rw [← hAc.graph_closure_eq_closure_graph, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact closure_mono himg
      (image_closure_subset_closure_image (continuous_id.prodMk T.continuous) hx_im)
  obtain ⟨w, hw, _⟩ := A.closure.mem_graph_iff.mp hx_gr
  have hwx : (w : H) = x := hw; exact hwx ▸ w.2

/-- A densely defined symmetric operator bounded on its domain is essentially self-adjoint. -/
theorem isEssentiallySelfAdjoint_of_bounded_on_dense (hsym : A.IsFormalAdjoint A)
    (hbdd : ∃ C : ℝ, ∀ x : A.domain, ‖A x‖ ≤ C * ‖(x : H)‖) : A.IsEssentiallySelfAdjoint :=
  ⟨hdense, hsym.isClosable hdense, closure_eq_extendBoundedSymmetric hdense hbdd ▸
    LinearPMap.isSelfAdjoint_toPMap_top (isSelfAdjoint_extendBoundedSymmetric hdense hsym hbdd)⟩

/-- A densely defined symmetric operator bounded on its domain has a unique self-adjoint
extension. -/
theorem hasUniqueSelfAdjointExtension_of_bounded_on_dense (hsym : A.IsFormalAdjoint A)
    (hbdd : ∃ C : ℝ, ∀ x : A.domain, ‖A x‖ ≤ C * ‖(x : H)‖) :
    A.HasUniqueSelfAdjointExtension :=
  (isEssentiallySelfAdjoint_of_bounded_on_dense hdense hsym hbdd).hasUniqueSelfAdjointExtension
end DenseBdd
end ExtendBoundedSymmetric

/-! ### 2. Bounded Nonnegative Hermitian Form Riesz Representation -/

section BoundedNonnegForm
private lemma re_sesq_sq_le_mul {M : Type*} [AddCommGroup M] [Module ℂ M]
    {t : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ} (ht_herm : ∀ u v : M, star (t u v) = t v u)
    (ht_nonneg : ∀ u : M, 0 ≤ (t u u).re) (u v : M) :
    ((t u v).re) ^ 2 ≤ (t u u).re * (t v v).re := by
  have hd : discrim (t v v).re (2 * (t u v).re) (t u u).re ≤ 0 := discrim_le_zero fun r ↦ by
    have h0 := ht_nonneg (u + (r : ℂ) • v)
    have hexp : t (u + (r : ℂ) • v) (u + (r : ℂ) • v) =
        t u u + (r : ℂ) * (t u v + t v u) + ((r : ℂ) * (r : ℂ)) * t v v := by
      simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply,
        RingHom.id_apply, Complex.conj_ofReal, smul_eq_mul]; ring
    have hre : (t u v + t v u).re = 2 * (t u v).re := by
      rw [← ht_herm u v, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
    rw [hexp, Complex.add_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hre, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at h0; linarith
  rw [discrim] at hd; linarith

/-- **Generalized Cauchy–Schwarz inequality** for a Hermitian nonnegative sesquilinear form `t`
on a complex module `M`: `‖t u v‖ ≤ √(t u u).re * √(t v v).re`. -/
theorem norm_sesq_le_sqrt_mul_sqrt {M : Type*} [AddCommGroup M] [Module ℂ M]
    {t : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ} (ht_herm : ∀ u v : M, star (t u v) = t v u)
    (ht_nonneg : ∀ u : M, 0 ≤ (t u u).re) (u v : M) :
    ‖t u v‖ ≤ Real.sqrt (t u u).re * Real.sqrt (t v v).re := by
  have hsq : ‖t u v‖ ^ 2 ≤ (t u u).re * (t v v).re := by
    by_cases hz : t u v = 0
    · rw [hz, norm_zero, sq, zero_mul]; exact mul_nonneg (ht_nonneg u) (ht_nonneg v)
    · have hpos : 0 < ‖t u v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
      have h1 := re_sesq_sq_le_mul ht_herm ht_nonneg ((t u v) • u) v
      have hz_uv : (t ((t u v) • u) v).re = ‖t u v‖ ^ 2 := by
        simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
        rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hz_uu : (t ((t u v) • u) ((t u v) • u)).re = ‖t u v‖ ^ 2 * (t u u).re := by
        have h2 : t ((t u v) • u) ((t u v) • u) = (starRingEnd ℂ (t u v) * t u v) * t u u := by
          rw [(t ((t u v) • u)).map_smul, t.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
            smul_eq_mul]; ring
        rw [h2, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      rw [hz_uv, hz_uu] at h1; nlinarith
  rw [← Real.sqrt_mul (ht_nonneg u)]; exact Real.le_sqrt_of_sq_le hsq

/-- Norm bound `‖t u v‖ ≤ C * ‖u‖ * ‖v‖` for a Hermitian nonnegative sesquilinear form on `D ≤ H`
satisfying `(t u u).re ≤ C * ‖u‖ ^ 2` with `0 ≤ C`. -/
theorem norm_sesq_le_of_bdd {H : Type*} [SeminormedAddCommGroup H] [Module ℂ H]
    {D : Submodule ℂ H} {t : D →ₗ⋆[ℂ] D →ₗ[ℂ] ℂ}
    (ht_herm : ∀ u v : D, star (t u v) = t v u) (ht_nonneg : ∀ u : D, 0 ≤ (t u u).re)
    {C : ℝ} (hC : 0 ≤ C) (ht_bdd : ∀ u : D, (t u u).re ≤ C * ‖(u : H)‖ ^ 2) (u v : D) :
    ‖t u v‖ ≤ C * ‖(u : H)‖ * ‖(v : H)‖ := by
  calc ‖t u v‖ ≤ Real.sqrt (C * ‖(u : H)‖ ^ 2) * Real.sqrt (C * ‖(v : H)‖ ^ 2) :=
        (norm_sesq_le_sqrt_mul_sqrt ht_herm ht_nonneg u v).trans
          (mul_le_mul (Real.sqrt_le_sqrt (ht_bdd u)) (Real.sqrt_le_sqrt (ht_bdd v))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = (Real.sqrt C * Real.sqrt C) * ‖(u : H)‖ * ‖(v : H)‖ := by
        rw [Real.sqrt_mul hC, Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_sq (norm_nonneg _)]; ring
    _ = C * ‖(u : H)‖ * ‖(v : H)‖ := by rw [Real.mul_self_sqrt hC]

section HilbertForm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Submodule ℂ H} (hD : Dense (D : Set H)) (t : D →ₗ⋆[ℂ] D →ₗ[ℂ] ℂ)
  (ht_herm : ∀ u v : D, star (t u v) = t v u) (ht_nonneg : ∀ u : D, 0 ≤ (t u u).re)
  {C : ℝ} (hC : 0 ≤ C) (ht_bdd : ∀ u : D, (t u u).re ≤ C * ‖(u : H)‖ ^ 2)
include t ht_herm ht_nonneg hC ht_bdd

private def formRieszVec (u : D) : H :=
  (InnerProductSpace.toDual ℂ H).symm (((t u).mkContinuous (C * ‖(u : H)‖)
    (fun v ↦ norm_sesq_le_of_bdd ht_herm ht_nonneg hC ht_bdd u v)).extend (Submodule.subtypeL D))

include hD
private lemma inner_formRieszVec_right (u v : D) :
    ⟪(v : H), formRieszVec t ht_herm ht_nonneg hC ht_bdd u⟫_ℂ = t v u := by
  have hL : ⟪formRieszVec t ht_herm ht_nonneg hC ht_bdd u, (v : H)⟫_ℂ = t u v := by
    rw [formRieszVec, InnerProductSpace.toDual_symm_apply]
    exact ContinuousLinearMap.extend_eq _ hD.denseRange_val
      isUniformEmbedding_subtype_val.isUniformInducing v
  rw [← inner_conj_symm, hL, ← Complex.star_def, ht_herm u v]

private lemma norm_formRieszVec_le (u : D) :
    ‖formRieszVec t ht_herm ht_nonneg hC ht_bdd u‖ ≤ C * ‖(u : H)‖ := by
  rw [formRieszVec, LinearIsometryEquiv.norm_map]
  set ℓ := (((t u).mkContinuous (C * ‖(u : H)‖)
    (fun v ↦ norm_sesq_le_of_bdd ht_herm ht_nonneg hC ht_bdd u v)).extend (Submodule.subtypeL D))
  refine ℓ.opNorm_le_bound (mul_nonneg hC (norm_nonneg _)) fun x ↦ closure_minimal (fun v hv ↦ ?_)
    (isClosed_le ℓ.continuous.norm (continuous_const.mul continuous_norm)) (hD x)
  have hval : ℓ v = t u ⟨v, hv⟩ := ContinuousLinearMap.extend_eq _ hD.denseRange_val
    isUniformEmbedding_subtype_val.isUniformInducing (⟨v, hv⟩ : D)
  change ‖ℓ v‖ ≤ (C * ‖(u : H)‖) * ‖v‖; rw [hval]
  exact norm_sesq_le_of_bdd ht_herm ht_nonneg hC ht_bdd u ⟨v, hv⟩

private def formDomainPMap : H →ₗ.[ℂ] H where
  domain := D
  toFun :=
    { toFun := formRieszVec t ht_herm ht_nonneg hC ht_bdd
      map_add' := fun _ _ ↦ hD.eq_of_inner_right ℂ fun v hv ↦ by
        simp_rw [inner_add_right, inner_formRieszVec_right hD t ht_herm ht_nonneg hC ht_bdd _
          ⟨v, hv⟩, map_add]
      map_smul' := fun _ _ ↦ hD.eq_of_inner_right ℂ fun v hv ↦ by
        simp_rw [RingHom.id_apply, inner_smul_right,
          inner_formRieszVec_right hD t ht_herm ht_nonneg hC ht_bdd _ ⟨v, hv⟩, map_smul,
          smul_eq_mul] }

/-- **Bounded positive operator representing a bounded nonnegative Hermitian form** on a dense
submodule `D ≤ H` satisfying `(t u u).re ≤ C * ‖u‖ ^ 2` with `0 ≤ C`. -/
def operatorOfBoundedNonnegForm : H →L[ℂ] H :=
  extendBoundedSymmetric (formDomainPMap hD t ht_herm ht_nonneg hC ht_bdd)
    ⟨C, norm_formRieszVec_le hD t ht_herm ht_nonneg hC ht_bdd⟩

@[simp] theorem inner_operatorOfBoundedNonnegForm (u v : D) :
    ⟪(v : H), operatorOfBoundedNonnegForm hD t ht_herm ht_nonneg hC ht_bdd (u : H)⟫_ℂ = t v u := by
  rw [operatorOfBoundedNonnegForm]
  have happ := extendBoundedSymmetric_apply (A := formDomainPMap hD t ht_herm ht_nonneg hC ht_bdd)
    hD ⟨C, norm_formRieszVec_le hD t ht_herm ht_nonneg hC ht_bdd⟩ u
  change ⟪(v : H), extendBoundedSymmetric (formDomainPMap hD t ht_herm ht_nonneg hC ht_bdd)
    ⟨C, norm_formRieszVec_le hD t ht_herm ht_nonneg hC ht_bdd⟩ (u : H)⟫_ℂ = t v u
  rw [happ]; exact inner_formRieszVec_right hD t ht_herm ht_nonneg hC ht_bdd u v

theorem inner_operatorOfBoundedNonnegForm_left (u v : D) :
    ⟪operatorOfBoundedNonnegForm hD t ht_herm ht_nonneg hC ht_bdd (u : H), (v : H)⟫_ℂ = t u v := by
  rw [← inner_conj_symm, inner_operatorOfBoundedNonnegForm hD t ht_herm ht_nonneg hC ht_bdd u v,
    ← Complex.star_def, ht_herm v u]

/-- The Riesz operator `operatorOfBoundedNonnegForm` is self-adjoint on `H`. -/
theorem isSelfAdjoint_operatorOfBoundedNonnegForm :
    IsSelfAdjoint (operatorOfBoundedNonnegForm hD t ht_herm ht_nonneg hC ht_bdd) := by
  refine isSelfAdjoint_extendBoundedSymmetric hD (fun u v ↦ ?_) _
  change ⟪formRieszVec t ht_herm ht_nonneg hC ht_bdd u, (v : H)⟫_ℂ =
    ⟪(u : H), formRieszVec t ht_herm ht_nonneg hC ht_bdd v⟫_ℂ
  rw [← inner_conj_symm, inner_formRieszVec_right hD t ht_herm ht_nonneg hC ht_bdd u v,
    inner_formRieszVec_right hD t ht_herm ht_nonneg hC ht_bdd v u, ← Complex.star_def, ht_herm v u]

/-- The Riesz operator `operatorOfBoundedNonnegForm` is positive (`T.IsPositive`). -/
theorem isPositive_operatorOfBoundedNonnegForm :
    (operatorOfBoundedNonnegForm hD t ht_herm ht_nonneg hC ht_bdd).IsPositive := by
  set T := operatorOfBoundedNonnegForm hD t ht_herm ht_nonneg hC ht_bdd
  refine ContinuousLinearMap.isPositive_def'.mpr
    ⟨isSelfAdjoint_operatorOfBoundedNonnegForm hD t ht_herm ht_nonneg hC ht_bdd, fun x ↦
      closure_minimal (fun u hu ↦ ?_)
        (isClosed_Ici.preimage (RCLike.continuous_re.comp (T.continuous.inner continuous_id)))
        (hD x)⟩
  change 0 ≤ (⟪T (⟨u, hu⟩ : D), (⟨u, hu⟩ : D)⟫_ℂ).re
  rw [inner_operatorOfBoundedNonnegForm_left hD t ht_herm ht_nonneg hC ht_bdd ⟨u, hu⟩ ⟨u, hu⟩]
  exact ht_nonneg ⟨u, hu⟩

/-- Loewner order nonnegativity `0 ≤ T` for `operatorOfBoundedNonnegForm`. -/
theorem nonneg_operatorOfBoundedNonnegForm :
    0 ≤ operatorOfBoundedNonnegForm hD t ht_herm ht_nonneg hC ht_bdd :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (isPositive_operatorOfBoundedNonnegForm hD t ht_herm ht_nonneg hC ht_bdd)

/-- Operator-norm bound `‖operatorOfBoundedNonnegForm ...‖ ≤ C`. -/
theorem opNorm_operatorOfBoundedNonnegForm_le :
    ‖operatorOfBoundedNonnegForm hD t ht_herm ht_nonneg hC ht_bdd‖ ≤ C :=
  opNorm_extendBoundedSymmetric_le hD _ hC (norm_formRieszVec_le hD t ht_herm ht_nonneg hC ht_bdd)

/-- Uniqueness of the bounded operator representing `t` on the dense submodule `D`. -/
theorem operatorOfBoundedNonnegForm_unique {S : H →L[ℂ] H}
    (hS : ∀ u v : D, ⟪(v : H), S (u : H)⟫_ℂ = t v u) :
    S = operatorOfBoundedNonnegForm hD t ht_herm ht_nonneg hC ht_bdd :=
  extendBoundedSymmetric_unique hD _ fun u ↦ hD.eq_of_inner_right ℂ fun v hv ↦
    (hS u ⟨v, hv⟩).trans
      (inner_formRieszVec_right hD t ht_herm ht_nonneg hC ht_bdd u ⟨v, hv⟩).symm
end HilbertForm
end BoundedNonnegForm

/-! ### 3. Discrete Schur Test for Signed Real Symmetric Kernels on $\ell^2(\iota)$ -/

section DiscreteSchur
variable {ι : Type*}

/-- Absolute row-sum degree $D(x) = \sum_y |w(x, y)|$ of a real kernel $w$. -/
def schurDegree (w : ι → ι → ℝ) (x : ι) : ℝ := ∑' y, |w x y|
theorem schurDegree_def (w : ι → ι → ℝ) (x : ι) : schurDegree w x = ∑' y, |w x y| := by rfl

/-- Every absolute row-sum degree `schurDegree w x` is nonnegative. -/
theorem schurDegree_nonneg (w : ι → ι → ℝ) (x : ι) : 0 ≤ schurDegree w x :=
  tsum_nonneg fun _ ↦ abs_nonneg _

/-- Uniform supremum $\|D\|_\infty = \sup_x D(x)$ of `schurDegree w` (`0` if `ι` is empty). -/
def schurDegreeSup (w : ι → ι → ℝ) : ℝ := sSup (Set.range (schurDegree w))
theorem schurDegreeSup_def (w : ι → ι → ℝ) :
    schurDegreeSup w = sSup (Set.range (schurDegree w)) := by rfl

/-- Pointwise bound `schurDegree w x ≤ schurDegreeSup w` when `schurDegree w` is bounded above. -/
theorem le_schurDegreeSup {w : ι → ι → ℝ} (hw_bdd : BddAbove (Set.range (schurDegree w)))
    (x : ι) : schurDegree w x ≤ schurDegreeSup w := le_csSup hw_bdd (Set.mem_range_self x)

private lemma sup_range_nonneg {g : ι → ℝ} (hg_nn : ∀ x, 0 ≤ g x) (hg : BddAbove (Set.range g)) :
    0 ≤ sSup (Set.range g) := by
  rcases isEmpty_or_nonempty ι with hE | ⟨⟨x₀⟩⟩
  · rw [Set.range_eq_empty, Real.sSup_empty]
  · exact (hg_nn x₀).trans (le_csSup hg (Set.mem_range_self x₀))

private lemma sup_range_le {g : ι → ℝ} {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ x, g x ≤ M) :
    sSup (Set.range g) ≤ M := by
  rcases isEmpty_or_nonempty ι with hE | hne
  · rwa [Set.range_eq_empty, Real.sSup_empty]
  · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hM x)

/-- Nonnegativity `0 ≤ schurDegreeSup w` over any (possibly empty) index type `ι`. -/
theorem schurDegreeSup_nonneg {w : ι → ι → ℝ} (hw_bdd : BddAbove (Set.range (schurDegree w))) :
    0 ≤ schurDegreeSup w := sup_range_nonneg (schurDegree_nonneg w) hw_bdd

/-- Upper bound `schurDegreeSup w ≤ M` from `0 ≤ M` and `∀ x, schurDegree w x ≤ M`. -/
theorem schurDegreeSup_le_of_forall {w : ι → ι → ℝ} {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ x, schurDegree w x ≤ M) : schurDegreeSup w ≤ M := sup_range_le hM₀ hM

private lemma summable_norm_sq_lp (f : lp (fun _ : ι ↦ ℂ) 2) :
    Summable (fun y : ι ↦ ‖f y‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

private lemma tsum_norm_sq_lp (f : lp (fun _ : ι ↦ ℂ) 2) : (∑' y : ι, ‖f y‖ ^ 2) = ‖f‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f).symm

private lemma norm_lp2_le_of_tsum {v : ι → ℂ} (hv : Memℓp v 2) {C : ℝ} (hC : 0 ≤ C)
    (h : ∑' x, ‖v x‖ ^ 2 ≤ C ^ 2) : ‖(⟨v, hv⟩ : lp (fun _ : ι ↦ ℂ) 2)‖ ≤ C :=
  (sq_le_sq₀ (norm_nonneg _) hC).mp ((tsum_norm_sq_lp ⟨v, hv⟩).symm.trans_le h)

private lemma memℓp_two_of_summable {v : ι → ℂ} (h : Summable (fun x ↦ ‖v x‖ ^ 2)) : Memℓp v 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma lp2_norm_single_eq [DecidableEq ι] (x : ι) (c : ℂ) :
    ‖lp.single (E := fun _ : ι ↦ ℂ) 2 x c‖ = ‖c‖ :=
  lp.norm_single (E := fun _ : ι ↦ ℂ) (by norm_num : (0 : ℝ≥0∞) < 2) x c

private lemma isSelfAdjoint_lp2_of_single (T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)
    (hsingle : ∀ [DecidableEq ι] (i j : ι) (a b : ℂ),
      ⟪T (lp.single 2 i a), lp.single 2 j b⟫_ℂ = ⟪lp.single 2 i a, T (lp.single 2 j b)⟫_ℂ) :
    IsSelfAdjoint T := by
  classical
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun f g ↦ ?_
  have hfin : ∀ s t : Finset ι,
      ⟪T (∑ i ∈ s, lp.single 2 i (f i)), ∑ j ∈ t, lp.single 2 j (g j)⟫_ℂ =
        ⟪∑ i ∈ s, lp.single 2 i (f i), T (∑ j ∈ t, lp.single 2 j (g j))⟫_ℂ := fun s t ↦ by
    rw [map_sum, map_sum, sum_inner, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ hsingle i j (f i) (g j)
  have hf := lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) f
  have hg := lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) g
  refine tendsto_nhds_unique (tendsto_const_nhds.inner hg)
    ((tendsto_const_nhds.inner ((T.continuous.tendsto g).comp hg)).congr fun t ↦ ?_)
  exact (tendsto_nhds_unique (((T.continuous.tendsto f).comp hf).inner tendsto_const_nhds)
    ((hf.inner tendsto_const_nhds).congr fun s ↦ (hfin s t).symm)).symm

private lemma summable_abs_mul_norm_sq {w : ι → ι → ℝ}
    (hw_sum : ∀ x, Summable (fun y ↦ |w x y|)) (f : lp (fun _ : ι ↦ ℂ) 2) (x : ι) :
    Summable (fun y ↦ |w x y| * ‖f y‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun y ↦ mul_le_mul_of_nonneg_right
      ((hw_sum x).le_tsum y (fun _ _ ↦ abs_nonneg _)) (sq_nonneg _))
    ((summable_norm_sq_lp f).mul_left (schurDegree w x))

private lemma summable_and_tsum_abs_mul_norm_le {w : ι → ι → ℝ}
    (hw_sum : ∀ x, Summable (fun y ↦ |w x y|)) (f : lp (fun _ : ι ↦ ℂ) 2) (x : ι) :
    Summable (fun y ↦ |w x y| * ‖f y‖) ∧
      (∑' y, |w x y| * ‖f y‖) ^ 2 ≤ schurDegree w x * ∑' y, |w x y| * ‖f y‖ ^ 2 := by
  set B := Real.sqrt (schurDegree w x * ∑' y, |w x y| * ‖f y‖ ^ 2)
  have hfin : ∀ s : Finset ι, ∑ y ∈ s, |w x y| * ‖f y‖ ≤ B := fun s ↦ by
    have hcs : (∑ y ∈ s, |w x y| * ‖f y‖) ^ 2 ≤
        (∑ y ∈ s, |w x y|) * (∑ y ∈ s, |w x y| * ‖f y‖ ^ 2) := by
      calc (∑ y ∈ s, |w x y| * ‖f y‖) ^ 2
          = (∑ y ∈ s, Real.sqrt |w x y| * (Real.sqrt |w x y| * ‖f y‖)) ^ 2 := by
              congr 1; exact Finset.sum_congr rfl fun y _ ↦ by
                rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
        _ ≤ (∑ y ∈ s, Real.sqrt |w x y| ^ 2) *
              (∑ y ∈ s, (Real.sqrt |w x y| * ‖f y‖) ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq s _ _
        _ = (∑ y ∈ s, |w x y|) * (∑ y ∈ s, |w x y| * ‖f y‖ ^ 2) := by
              congr 1 <;> refine Finset.sum_congr rfl fun y _ ↦ ?_
              · exact Real.sq_sqrt (abs_nonneg _)
              · rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
    exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul
      ((hw_sum x).sum_le_tsum s (fun _ _ ↦ abs_nonneg _))
      ((summable_abs_mul_norm_sq hw_sum f x).sum_le_tsum s (fun _ _ ↦ by positivity))
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (schurDegree_nonneg w x)))
  exact ⟨summable_of_sum_le (fun _ ↦ by positivity) hfin,
    (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ by positivity)
      (Real.tsum_le_of_sum_le (fun _ ↦ by positivity) hfin) 2).trans_eq
      (Real.sq_sqrt (mul_nonneg (schurDegree_nonneg w x) (tsum_nonneg fun _ ↦ by positivity)))⟩

/-- Rowwise absolute summability yields summability of `y ↦ (w x y : ℂ) * f y` for `f ∈ ℓ²(ι)`. -/
theorem summable_schurKernel_mul {w : ι → ι → ℝ} (hw_sum : ∀ x, Summable (fun y ↦ |w x y|))
    (f : lp (fun _ : ι ↦ ℂ) 2) (x : ι) : Summable (fun y ↦ (w x y : ℂ) * f y) := by
  refine Summable.of_norm ?_
  have heq : (fun y ↦ ‖(w x y : ℂ) * f y‖) = fun y ↦ |w x y| * ‖f y‖ := by
    ext y; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [heq]; exact (summable_and_tsum_abs_mul_norm_le hw_sum f x).1

section SchurOp
variable (w : ι → ι → ℝ) (hw_symm : ∀ x y, w x y = w y x)
  (hw_sum : ∀ x, Summable (fun y ↦ |w x y|)) (hw_bdd : BddAbove (Set.range (schurDegree w)))
include w hw_symm hw_sum hw_bdd

private lemma schurKernel_memℓp_and_tsum_le (f : lp (fun _ : ι ↦ ℂ) 2) :
    Memℓp (fun x ↦ ∑' y, (w x y : ℂ) * f y) 2 ∧
      (∑' x, ‖∑' y, (w x y : ℂ) * f y‖ ^ 2) ≤ (schurDegreeSup w * ‖f‖) ^ 2 := by
  set D := schurDegreeSup w; have hD₀ : 0 ≤ D := schurDegreeSup_nonneg hw_bdd
  have hpt : ∀ x : ι, ‖∑' y, (w x y : ℂ) * f y‖ ^ 2 ≤ D * ∑' y, |w x y| * ‖f y‖ ^ 2 := fun x ↦ by
    obtain ⟨hsum_abs, hsq⟩ := summable_and_tsum_abs_mul_norm_le hw_sum f x
    have hnorm : ‖∑' y, (w x y : ℂ) * f y‖ ≤ ∑' y, |w x y| * ‖f y‖ :=
      (norm_tsum_le_tsum_norm (by simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
        hsum_abs)).trans_eq
        (tsum_congr fun y ↦ by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (hsq.trans
      (mul_le_mul_of_nonneg_right (le_schurDegreeSup hw_bdd x)
        (tsum_nonneg fun _ ↦ by positivity)))
  have hfin : ∀ s : Finset ι, ∑ x ∈ s, ‖∑' y, (w x y : ℂ) * f y‖ ^ 2 ≤ (D * ‖f‖) ^ 2 := fun s ↦ by
    have h1 : ∑ x ∈ s, ‖∑' y, (w x y : ℂ) * f y‖ ^ 2 ≤
        D * ∑' y, ∑ x ∈ s, |w x y| * ‖f y‖ ^ 2 := by
      rw [Summable.tsum_finsetSum fun x _ ↦ summable_abs_mul_norm_sq hw_sum f x, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ ↦ hpt x
    have hinner : ∀ y : ι, ∑ x ∈ s, |w x y| * ‖f y‖ ^ 2 ≤ D * ‖f y‖ ^ 2 := fun y ↦ by
      have hsym : ∑ x ∈ s, |w x y| * ‖f y‖ ^ 2 = (∑ x ∈ s, |w y x|) * ‖f y‖ ^ 2 := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by rw [hw_symm x y]
      rw [hsym]; exact mul_le_mul_of_nonneg_right
        (((hw_sum y).sum_le_tsum s (fun _ _ ↦ abs_nonneg _)).trans (le_schurDegreeSup hw_bdd y))
        (sq_nonneg _)
    have h2 : ∑' y, (∑ x ∈ s, |w x y| * ‖f y‖ ^ 2) ≤ D * ‖f‖ ^ 2 :=
      ((summable_sum fun x _ ↦ summable_abs_mul_norm_sq hw_sum f x).tsum_le_tsum hinner
        ((summable_norm_sq_lp f).mul_left D)).trans_eq (by rw [tsum_mul_left, tsum_norm_sq_lp f])
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hD₀).trans_eq (by ring))
  exact ⟨memℓp_two_of_summable (summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin),
    Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) hfin⟩

/-- **Discrete Schur operator** $(\mathcal{A} f)(x) = \sum_y w(x, y) f(y)$ on
$\ell^2(\iota, \mathbb{C})$ for a real symmetric kernel $w$ with bounded `schurDegree`. -/
def schurOp : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ ∑' y, (w x y : ℂ) * f y,
        (schurKernel_memℓp_and_tsum_le w hw_symm hw_sum hw_bdd f).1⟩
      map_add' := fun f g ↦ by
        ext x; change (∑' y, (w x y : ℂ) * (f y + g y)) = _ + _; simp_rw [mul_add]
        exact (summable_schurKernel_mul hw_sum f x).tsum_add (summable_schurKernel_mul hw_sum g x)
      map_smul' := fun c f ↦ by
        ext x; change (∑' y, (w x y : ℂ) * (c * f y)) = c * ∑' y, (w x y : ℂ) * f y
        have heq : (fun y ↦ (w x y : ℂ) * (c * f y)) = fun y ↦ c * ((w x y : ℂ) * f y) := by
          ext y; ring
        rw [heq, tsum_mul_left] }
    (schurDegreeSup w)
    (fun f ↦ norm_lp2_le_of_tsum _ (mul_nonneg (schurDegreeSup_nonneg hw_bdd) (norm_nonneg _))
      (schurKernel_memℓp_and_tsum_le w hw_symm hw_sum hw_bdd f).2)

@[simp] theorem schurOp_apply (f : lp (fun _ : ι ↦ ℂ) 2) (x : ι) :
    schurOp w hw_symm hw_sum hw_bdd f x = ∑' y, (w x y : ℂ) * f y := by rfl

/-- **Discrete Schur test norm bound**: `‖schurOp w ...‖ ≤ schurDegreeSup w`. -/
theorem opNorm_schurOp_le : ‖schurOp w hw_symm hw_sum hw_bdd‖ ≤ schurDegreeSup w :=
  LinearMap.mkContinuous_norm_le _ (schurDegreeSup_nonneg hw_bdd) _

/-- Pointwise degree form of the discrete Schur test: if `0 ≤ M` and `∀ x, schurDegree w x ≤ M`,
then `‖schurOp w ...‖ ≤ M`. -/
theorem opNorm_schurOp_le_of_forall {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ x, schurDegree w x ≤ M) :
    ‖schurOp w hw_symm hw_sum hw_bdd‖ ≤ M :=
  (opNorm_schurOp_le w hw_symm hw_sum hw_bdd).trans (schurDegreeSup_le_of_forall hM₀ hM)

/-- **Self-adjointness of the discrete Schur operator** for any real symmetric kernel `w`. -/
theorem isSelfAdjoint_schurOp : IsSelfAdjoint (schurOp w hw_symm hw_sum hw_bdd) := by
  refine isSelfAdjoint_lp2_of_single _ fun i j a b ↦ ?_
  have hT : ∀ (u v : ι) (c : ℂ),
      schurOp w hw_symm hw_sum hw_bdd (lp.single (E := fun _ : ι ↦ ℂ) 2 u c) v =
        (w v u : ℂ) * c := fun u v c ↦ by
    rw [schurOp_apply]
    simpa only [lp.single_apply, Pi.single_eq_same] using (hasSum_single u
      (f := fun y ↦ (w v y : ℂ) * (lp.single (E := fun _ : ι ↦ ℂ) 2 u c) y)
      (fun y hy ↦ by rw [lp.single_apply, Pi.single_eq_of_ne hy, mul_zero])).tsum_eq
  rw [lp.inner_single_right, lp.inner_single_left, hT i j a, hT j i b,
    RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal, hw_symm j i]; ring
end SchurOp

/-! ### 4. Bounded Real Diagonal Multiplication Operator $\mathcal{Q}(V)$ on $\ell^2(\iota)$ -/

section FixedPotential
variable (V : ι → ℝ) (hV : BddAbove (Set.range (fun x ↦ |V x|)))
include V hV

private lemma diagMul_memℓp_and_tsum_le (f : lp (fun _ : ι ↦ ℂ) 2) :
    Memℓp (fun x ↦ (V x : ℂ) * f x) 2 ∧
      (∑' x, ‖(V x : ℂ) * f x‖ ^ 2) ≤ (sSup (Set.range (fun x ↦ |V x|)) * ‖f‖) ^ 2 := by
  set M := sSup (Set.range (fun x ↦ |V x|))
  have hpt : ∀ x : ι, ‖(V x : ℂ) * f x‖ ^ 2 ≤ M ^ 2 * ‖f x‖ ^ 2 := fun x ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (le_csSup hV (Set.mem_range_self x)) 2) (sq_nonneg _)
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt
    ((summable_norm_sq_lp f).mul_left (M ^ 2))
  exact ⟨memℓp_two_of_summable hsum,
    (hsum.tsum_le_tsum hpt ((summable_norm_sq_lp f).mul_left (M ^ 2))).trans_eq
      (by rw [tsum_mul_left, tsum_norm_sq_lp f, mul_pow])⟩

/-- **Bounded real diagonal multiplication operator** $(\mathcal{Q}(V) f)(x) = V(x) f(x)$ on
$\ell^2(\iota, \mathbb{C})$ for a bounded real potential $V : \iota \to \mathbb{R}$. -/
def diagMulOp : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ (V x : ℂ) * f x, (diagMul_memℓp_and_tsum_le V hV f).1⟩
      map_add' := fun f g ↦ by ext x; exact mul_add (V x : ℂ) (f x) (g x)
      map_smul' := fun c f ↦ by
        ext x; change (V x : ℂ) * (c * f x) = c * ((V x : ℂ) * f x); ring }
    (sSup (Set.range (fun x ↦ |V x|)))
    (fun f ↦ norm_lp2_le_of_tsum _
      (mul_nonneg (sup_range_nonneg (fun _ ↦ abs_nonneg _) hV) (norm_nonneg _))
      (diagMul_memℓp_and_tsum_le V hV f).2)

@[simp] theorem diagMulOp_apply (f : lp (fun _ : ι ↦ ℂ) 2) (x : ι) :
    diagMulOp V hV f x = (V x : ℂ) * f x := by rfl

/-- Every bounded real diagonal multiplication operator `diagMulOp V hV` is self-adjoint. -/
theorem isSelfAdjoint_diagMulOp : IsSelfAdjoint (diagMulOp V hV) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun f g ↦ ?_
  change ⟪diagMulOp V hV f, g⟫_ℂ = ⟪f, diagMulOp V hV g⟫_ℂ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; refine tsum_congr fun x ↦ ?_
  rw [diagMulOp_apply, diagMulOp_apply, RCLike.inner_apply, RCLike.inner_apply, map_mul,
    Complex.conj_ofReal]; ring

/-- When `0 ≤ V x` for every `x`, `diagMulOp V hV` is a positive operator. -/
theorem isPositive_diagMulOp_of_nonneg (hV_nonneg : ∀ x, 0 ≤ V x) :
    (diagMulOp V hV).IsPositive := by
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨isSelfAdjoint_diagMulOp V hV, fun f ↦ ?_⟩
  have hre : RCLike.re ⟪diagMulOp V hV f, f⟫_ℂ =
      ∑' x, RCLike.reCLM ⟪(diagMulOp V hV f) x, f x⟫_ℂ := by
    change RCLike.reCLM ⟪diagMulOp V hV f, f⟫_ℂ = _
    rw [lp.inner_eq_tsum]; exact RCLike.reCLM.map_tsum (lp.summable_inner (diagMulOp V hV f) f)
  change 0 ≤ RCLike.re ⟪diagMulOp V hV f, f⟫_ℂ; rw [hre]; refine tsum_nonneg fun x ↦ ?_
  have hterm : ⟪(diagMulOp V hV f) x, f x⟫_ℂ = ((V x * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [diagMulOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    calc f x * ((V x : ℂ) * (starRingEnd ℂ) (f x))
        = (V x : ℂ) * (‖f x‖ : ℂ) ^ 2 := by rw [← Complex.mul_conj']; ring
      _ = ((V x * ‖f x‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hterm]; exact mul_nonneg (hV_nonneg x) (sq_nonneg _)

/-- Operator-norm upper bound `‖diagMulOp V hV‖ ≤ sSup (Set.range (fun x ↦ |V x|))`. -/
theorem opNorm_diagMulOp_le : ‖diagMulOp V hV‖ ≤ sSup (Set.range (fun x ↦ |V x|)) :=
  LinearMap.mkContinuous_norm_le _ (sup_range_nonneg (fun _ ↦ abs_nonneg _) hV) _

/-- **Exact operator norm of `diagMulOp`**: `‖diagMulOp V hV‖ = sSup (Set.range (fun x ↦ |V x|))`
over any (possibly empty) index type `ι`. -/
theorem opNorm_diagMulOp_eq : ‖diagMulOp V hV‖ = sSup (Set.range (fun x ↦ |V x|)) := by
  refine le_antisymm (opNorm_diagMulOp_le V hV) ?_
  rcases isEmpty_or_nonempty ι with hE | hne
  · rw [Set.range_eq_empty, Real.sSup_empty]; exact norm_nonneg _
  · classical
    refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨x, rfl⟩
    set e : lp (fun _ : ι ↦ ℂ) 2 := lp.single 2 x 1
    have hVe : diagMulOp V hV e = lp.single (E := fun _ : ι ↦ ℂ) 2 x (V x : ℂ) := by
      ext y; rw [diagMulOp_apply]; by_cases hy : y = x
      · subst hy; simp [e, lp.single_apply]
      · simp [e, lp.single_apply, hy]
    have hVe_norm : ‖diagMulOp V hV e‖ = |V x| := by
      rw [hVe, lp2_norm_single_eq, Complex.norm_real, Real.norm_eq_abs]
    exact hVe_norm.symm.trans_le
      (((diagMulOp V hV).le_opNorm e).trans_eq (by rw [lp2_norm_single_eq, norm_one, mul_one]))

/-- Pointwise bound form for `diagMulOp`: if `0 ≤ M` and `∀ x, |V x| ≤ M`, then
`‖diagMulOp V hV‖ ≤ M`. -/
theorem opNorm_diagMulOp_le_of_forall {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ x, |V x| ≤ M) :
    ‖diagMulOp V hV‖ ≤ M := (opNorm_diagMulOp_eq V hV).trans_le (sup_range_le hM₀ hM)
end FixedPotential

/-- Constant-potential specialization: `diagMulOp (fun _ ↦ c) hc` is `(c : ℂ) • id`. -/
theorem diagMulOp_const (c : ℝ) (hc : BddAbove (Set.range (fun _ : ι ↦ |c|))) :
    diagMulOp (fun _ : ι ↦ c) hc = (c : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ι ↦ ℂ) 2) := by
  ext f x; simp only [diagMulOp_apply, smul_apply, ContinuousLinearMap.id_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

/-- For a nonempty index type `ι`, the operator norm of `diagMulOp (fun _ ↦ c) hc` is `|c|`. -/
theorem opNorm_diagMulOp_const [Nonempty ι] (c : ℝ)
    (hc : BddAbove (Set.range (fun _ : ι ↦ |c|))) :
    ‖diagMulOp (fun _ : ι ↦ c) hc‖ = |c| := by
  rw [opNorm_diagMulOp_eq, Set.range_const, csSup_singleton]
end DiscreteSchur

/-! ### 5. Concrete Signed Symmetric Kernel Witness on `Fin 2` -/

section ConcreteWitness
/-- Signed symmetric off-diagonal kernel on `Fin 2` with entry `-1` off the diagonal and `0` on the
diagonal, witnessing `schurOp` on kernels taking strictly negative values. -/
def signedFin2Kernel : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else -1

/-- Mixed-sign diagonal potential on `Fin 2` with entries `2` and `-3`. -/
def signedFin2Potential : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else -3

@[simp] theorem signedFin2Kernel_zero_one : signedFin2Kernel 0 1 = -1 := by
  norm_num [signedFin2Kernel]

private lemma signedFin2Kernel_symm (i j : Fin 2) :
    signedFin2Kernel i j = signedFin2Kernel j i := by fin_cases i <;> fin_cases j <;> rfl

private lemma signedFin2Kernel_summable (i : Fin 2) :
    Summable (fun j : Fin 2 ↦ |signedFin2Kernel i j|) := hasSum_fintype _ |>.summable

@[simp] theorem schurDegree_signedFin2Kernel (i : Fin 2) : schurDegree signedFin2Kernel i = 1 := by
  rw [schurDegree_def, tsum_fintype, Fin.sum_univ_two]; fin_cases i <;> simp [signedFin2Kernel]

private lemma signedFin2Kernel_bddAbove : BddAbove (Set.range (schurDegree signedFin2Kernel)) :=
  ⟨1, by rintro _ ⟨i, rfl⟩; rw [schurDegree_signedFin2Kernel]⟩

@[simp] theorem schurDegreeSup_signedFin2Kernel : schurDegreeSup signedFin2Kernel = 1 := by
  have hrng : Set.range (schurDegree signedFin2Kernel) = {1} := by
    ext r; simp only [Set.mem_range, schurDegree_signedFin2Kernel, exists_const,
      Set.mem_singleton_iff, eq_comm]
  rw [schurDegreeSup_def, hrng, csSup_singleton]

private lemma signedFin2Potential_bddAbove :
    BddAbove (Set.range (fun i : Fin 2 ↦ |signedFin2Potential i|)) :=
  (Set.finite_range _).bddAbove

/-- Exact operator norm `‖schurOp signedFin2Kernel ...‖ = 1` on `ℓ²(Fin 2)`. -/
theorem opNorm_schurOp_signedFin2Kernel :
    ∃ (hsym : ∀ i j, signedFin2Kernel i j = signedFin2Kernel j i)
      (hsum : ∀ i, Summable (fun j ↦ |signedFin2Kernel i j|))
      (hbdd : BddAbove (Set.range (schurDegree signedFin2Kernel))),
      ‖schurOp signedFin2Kernel hsym hsum hbdd‖ = 1 := by
  refine ⟨signedFin2Kernel_symm, signedFin2Kernel_summable, signedFin2Kernel_bddAbove,
    le_antisymm ?_ ?_⟩
  · simpa only [schurDegreeSup_signedFin2Kernel] using
      opNorm_schurOp_le signedFin2Kernel signedFin2Kernel_symm signedFin2Kernel_summable
        signedFin2Kernel_bddAbove
  · set T := schurOp signedFin2Kernel signedFin2Kernel_symm signedFin2Kernel_summable
      signedFin2Kernel_bddAbove
    set e0 : lp (fun _ : Fin 2 ↦ ℂ) 2 := lp.single 2 0 1
    have hTe0 : T e0 = lp.single (E := fun _ : Fin 2 ↦ ℂ) 2 1 (-1 : ℂ) := by
      ext j; rw [schurOp_apply, tsum_fintype, Fin.sum_univ_two]
      fin_cases j <;> simp [e0, signedFin2Kernel, lp.single_apply]
    have hTe0_norm : ‖T e0‖ = 1 := by rw [hTe0, lp2_norm_single_eq, norm_neg, norm_one]
    exact hTe0_norm.symm.trans_le
      ((T.le_opNorm e0).trans_eq (by rw [lp2_norm_single_eq, norm_one, mul_one]))

/-- Self-adjointness, exact potential norm `= 3`, and combined bound `≤ 4` for `schurOp + diagMulOp`
on `ℓ²(Fin 2)` with signed kernel entry `-1`. -/
theorem opNorm_schurOp_add_diagMulOp_signedFin2_le :
    ∃ (hsym : ∀ i j, signedFin2Kernel i j = signedFin2Kernel j i)
      (hsum : ∀ i, Summable (fun j ↦ |signedFin2Kernel i j|))
      (hbdd : BddAbove (Set.range (schurDegree signedFin2Kernel)))
      (hV : BddAbove (Set.range (fun i : Fin 2 ↦ |signedFin2Potential i|))),
      IsSelfAdjoint (schurOp signedFin2Kernel hsym hsum hbdd + diagMulOp signedFin2Potential hV) ∧
        ‖diagMulOp signedFin2Potential hV‖ = 3 ∧
        ‖schurOp signedFin2Kernel hsym hsum hbdd + diagMulOp signedFin2Potential hV‖ ≤ 4 := by
  obtain ⟨hsym, hsum, hbdd, hA⟩ := opNorm_schurOp_signedFin2Kernel
  refine ⟨hsym, hsum, hbdd, signedFin2Potential_bddAbove,
    (isSelfAdjoint_schurOp _ _ _ _).add (isSelfAdjoint_diagMulOp _ _), ?_⟩
  have hQ : ‖diagMulOp signedFin2Potential signedFin2Potential_bddAbove‖ = 3 := by
    rw [opNorm_diagMulOp_eq]; refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
    · rintro _ ⟨i, rfl⟩; fin_cases i <;> norm_num [signedFin2Potential]
    · exact le_csSup signedFin2Potential_bddAbove ⟨1, by norm_num [signedFin2Potential]⟩
  exact ⟨hQ, (norm_add_le _ _).trans_eq (by rw [hA, hQ]; norm_num)⟩
end ConcreteWitness
end Papers.arxiv_2510_15546
end
