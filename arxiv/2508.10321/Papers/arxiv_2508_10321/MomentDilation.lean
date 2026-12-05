module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Random Operator-Valued Kernels
   and Moment Dilations", arXiv:2508.10321, https://arxiv.org/abs/2508.10321v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorDilation.HerglotzNaimark
public import Papers.arxiv_2508_10321.Defs

import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Moment Dilations of Random Operators

This module formalizes Theorem 8 and Corollary 9 of Section 3 of James Tian,
*Random Operator-Valued Kernels and Moment Dilations* (`arXiv:2508.10321v1`):

* `Papers.arxiv_2508_10321.isPDKernel_momentKernel`: positive definiteness of the moment
  kernel `K(m, n) = 𝔼[A^{*m} A^n]` on `ℕ`.
* `Papers.arxiv_2508_10321.dilationCyclicSubspace`: the closed cyclic subspace
  `overline{span}{U^k W H : k ∈ ℕ}` (eq. (3.3)).
* `Papers.arxiv_2508_10321.admitsMomentDilation_with_subspace_ineq_iff` and
  `Papers.arxiv_2508_10321.admitsMomentDilation_of_shiftKernel_le` (**Theorem 8**):
  characterization of filtered moment dilation `(𝒦, U, P, W)` with `U^* P U ≤ P` on
  `overline{span}{U^k W H : k ∈ ℕ}` via `K_{shift} ≤ K` (`K - K_{shift} ∈ pd(ℕ, H)`),
  constructed via the RKHS Kolmogorov factorization `RKHS.OfKernel` and
  `OperatorDilation.szNagy_unitary_dilation`.
* `Papers.arxiv_2508_10321.shiftKernel_eq_of_projection_eq_one` and
  `Papers.arxiv_2508_10321.admitsMomentDilation_with_id_iff_shift_invariant` (**Corollary 9**):
  characterization of unfiltered moment dilations (`P = I_𝒦`) by shift-invariance `K_{shift} = K`.
-/

public section

namespace Papers.arxiv_2508_10321

open ComplexConjugate ContinuousLinearMap Filter InnerProductSpace MeasureTheory
open scoped ComplexOrder ENNReal InnerProductSpace

universe u v

section MomentKernelPositivity

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma integrable_finsetSum_fn' {ℙ : Measure Ω} {ι : Type*}
    (S : Finset ι) {g : ι → Ω → ℂ} (hg : ∀ i ∈ S, Integrable (g i) ℙ) :
    Integrable (fun ω ↦ ∑ i ∈ S, g i ω) ℙ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hrew : (fun ω ↦ ∑ j ∈ insert i S, g j ω) = fun ω ↦ g i ω + ∑ j ∈ S, g j ω := by
      ext ω
      exact Finset.sum_insert hi
    rw [hrew]
    exact (hg i (Finset.mem_insert_self i S)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma integral_finsetSum_fn' {ℙ : Measure Ω} {ι : Type*}
    (S : Finset ι) {g : ι → Ω → ℂ} (hg : ∀ i ∈ S, Integrable (g i) ℙ) :
    (∫ ω, ∑ i ∈ S, g i ω ∂ℙ) = ∑ i ∈ S, ∫ ω, g i ω ∂ℙ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hrew : (fun ω ↦ ∑ j ∈ insert i S, g j ω) = fun ω ↦ g i ω + ∑ j ∈ S, g j ω := by
      ext ω
      exact Finset.sum_insert hi
    rw [hrew, integral_add (hg i (Finset.mem_insert_self i S))
      (integrable_finsetSum_fn' S fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi, ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

private lemma inner_self_complex_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  simp [inner_self_eq_norm_sq_to_K]

/-- **Positive definiteness of the moment kernel** (Theorem 8, first part of proof): for any
random operator `A` with integrable mixed moments `𝔼[A^{*m} A^n]`, the kernel
`K(m, n) = 𝔼[A^{*m} A^n]` belongs to `pd(ℕ, H)`. -/
theorem isPDKernel_momentKernel {ℙ : Measure Ω} {A : Ω → (H →L[ℂ] H)}
    (hA_int : ∀ m n : ℕ, Integrable (fun ω ↦ ((adjoint (A ω)) ^ m) ∘L ((A ω) ^ n)) ℙ) :
    IsPDKernel (momentKernel ℙ A) := by
  intro N m a
  have hint_ij (i j : Fin N) :
      Integrable (fun ω ↦ ⟪a i, (((adjoint (A ω)) ^ (m i)) ∘L ((A ω) ^ (m j))) (a j)⟫_ℂ) ℙ :=
    (innerSL ℂ (a i)).integrable_comp ((hA_int (m i) (m j)).apply_continuousLinearMap (a j))
  have hint_sum :
      Integrable (fun ω ↦ ∑ i : Fin N, ∑ j : Fin N,
        ⟪a i, (((adjoint (A ω)) ^ (m i)) ∘L ((A ω) ^ (m j))) (a j)⟫_ℂ) ℙ := by
    have hrew :
        (fun ω ↦ ∑ i : Fin N, ∑ j : Fin N,
          ⟪a i, (((adjoint (A ω)) ^ (m i)) ∘L ((A ω) ^ (m j))) (a j)⟫_ℂ) =
        fun ω ↦ ∑ p ∈ (Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N)),
          ⟪a p.1, (((adjoint (A ω)) ^ (m p.1)) ∘L ((A ω) ^ (m p.2))) (a p.2)⟫_ℂ := by
      ext ω
      exact (Finset.sum_product' _ _ _).symm
    rw [hrew]
    exact integrable_finsetSum_fn' _ fun p _ ↦ hint_ij p.1 p.2
  have hcomm :
      (∑ i : Fin N, ∑ j : Fin N, ⟪a i, momentKernel ℙ A (m i) (m j) (a j)⟫_ℂ) =
        ∫ ω, ∑ i : Fin N, ∑ j : Fin N,
          ⟪a i, (((adjoint (A ω)) ^ (m i)) ∘L ((A ω) ^ (m j))) (a j)⟫_ℂ ∂ℙ := by
    have hterm (i j : Fin N) :
        ⟪a i, momentKernel ℙ A (m i) (m j) (a j)⟫_ℂ =
          ∫ ω, ⟪a i, (((adjoint (A ω)) ^ (m i)) ∘L ((A ω) ^ (m j))) (a j)⟫_ℂ ∂ℙ := by
      let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ (a i)).comp (ContinuousLinearMap.apply ℂ H (a j))
      rw [momentKernel_apply]
      exact (L.integral_comp_comm (hA_int (m i) (m j))).symm
    simp_rw [hterm, ← integral_finsetSum_fn' _ fun j _ ↦ hint_ij _ j]
    rw [← integral_finsetSum_fn' _ fun i _ ↦ integrable_finsetSum_fn' _ fun j _ ↦ hint_ij i j]
  have hnorm_sq (ω : Ω) :
      (∑ i : Fin N, ∑ j : Fin N,
        ⟪a i, (((adjoint (A ω)) ^ (m i)) ∘L ((A ω) ^ (m j))) (a j)⟫_ℂ) =
        ((‖∑ i : Fin N, ((A ω) ^ (m i)) (a i)‖ ^ 2 : ℝ) : ℂ) := by
    have hadj_pow (k : ℕ) : (adjoint (A ω)) ^ k = adjoint ((A ω) ^ k) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pow]
    simp_rw [comp_apply, hadj_pow, adjoint_inner_right]
    rw [← inner_self_complex_eq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
  rw [hcomm]
  simp_rw [hnorm_sq]
  have hint_norm : Integrable (fun ω ↦ ((‖∑ i : Fin N, ((A ω) ^ (m i)) (a i)‖ ^ 2 : ℝ) : ℂ)) ℙ := by
    simpa only [hnorm_sq] using hint_sum
  have hre : 0 ≤ (∫ ω, ((‖∑ i : Fin N, ((A ω) ^ (m i)) (a i)‖ ^ 2 : ℝ) : ℂ) ∂ℙ).re := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_norm]
    exact integral_nonneg fun ω ↦ by
      simp only [Complex.reCLM_apply, Complex.ofReal_re]
      exact sq_nonneg _
  have him : (∫ ω, ((‖∑ i : Fin N, ((A ω) ^ (m i)) (a i)‖ ^ 2 : ℝ) : ℂ) ∂ℙ).im = 0 := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_norm]
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω ↦
      Complex.ofReal_im (‖∑ i : Fin N, ((A ω) ^ (m i)) (a i)‖ ^ 2))
  exact Complex.nonneg_iff.2 ⟨hre, him.symm⟩

end MomentKernelPositivity

section Theorem8AndCorollary9

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The closed cyclic subspace `overline{span}{U^k W H : k ∈ ℕ}` appearing in eq. (3.3) of
Theorem 8. -/
@[expose] def dilationCyclicSubspace {𝒦 : Type*} [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]
    (W : H →ₗᵢ[ℂ] 𝒦) (U : 𝒦 ≃ₗᵢ[ℂ] 𝒦) : Submodule ℂ 𝒦 :=
  Submodule.topologicalClosure
    (Submodule.span ℂ
      {y : 𝒦 | ∃ (k : ℕ) (a : H), y = (U.toLinearIsometry.toContinuousLinearMap ^ k) (W a)})

private lemma unitary_adjoint_comp_self {𝒦 : Type*} [NormedAddCommGroup 𝒦]
    [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦] (U : 𝒦 ≃ₗᵢ[ℂ] 𝒦) :
    U.toLinearIsometry.toContinuousLinearMap.adjoint ∘L
      U.toLinearIsometry.toContinuousLinearMap = 1 :=
  (isometry_iff_adjoint_comp_self U.toLinearIsometry.toContinuousLinearMap).1 U.isometry

private lemma unitary_self_comp_adjoint {𝒦 : Type*} [NormedAddCommGroup 𝒦]
    [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦] (U : 𝒦 ≃ₗᵢ[ℂ] 𝒦) :
    U.toLinearIsometry.toContinuousLinearMap ∘L
      U.toLinearIsometry.toContinuousLinearMap.adjoint = 1 := by
  ext x
  have h1 := congrArg (fun f : 𝒦 →L[ℂ] 𝒦 ↦ f (U.symm x)) (unitary_adjoint_comp_self U)
  simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply] at h1
  simp [h1]

private lemma unitary_adjoint_pow_comp_pow {𝒦 : Type*} [NormedAddCommGroup 𝒦]
    [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦] (U : 𝒦 ≃ₗᵢ[ℂ] 𝒦) (m n : ℕ) :
    (U.toLinearIsometry.toContinuousLinearMap.adjoint ^ m) ∘L
      (U.toLinearIsometry.toContinuousLinearMap ^ n) =
      if m ≤ n then U.toLinearIsometry.toContinuousLinearMap ^ (n - m)
      else U.toLinearIsometry.toContinuousLinearMap.adjoint ^ (m - n) := by
  let Uop := U.toLinearIsometry.toContinuousLinearMap
  have hcancel : Uop.adjoint ∘L Uop = 1 := unitary_adjoint_comp_self U
  induction m generalizing n with
  | zero =>
    simp [one_def, id_comp]
  | succ m ih =>
    cases n with
    | zero =>
      simp [one_def, comp_id]
    | succ n =>
      have hpow :
          (Uop.adjoint ^ (m + 1)) ∘L (Uop ^ (n + 1)) =
            (Uop.adjoint ^ m) ∘L (Uop.adjoint ∘L Uop) ∘L (Uop ^ n) := by
        rw [pow_succ, pow_succ']
        simp only [← ContinuousLinearMap.mul_def]
        ac_rfl
      rw [hpow, hcancel, one_def, id_comp, ih n]
      simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right]

private lemma inner_projection_eq_norm_sq {𝒦 : Type*} [NormedAddCommGroup 𝒦]
    [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦] {P : 𝒦 →L[ℂ] 𝒦}
    (hP_sa : IsSelfAdjoint P) (hP_idem : P ∘L P = P) (y : 𝒦) :
    ⟪y, P y⟫_ℂ = ((‖P y‖ ^ 2 : ℝ) : ℂ) := by
  have hadj : P.adjoint = P := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hP_sa
  calc
    ⟪y, P y⟫_ℂ = ⟪y, (P ∘L P) y⟫_ℂ := by rw [hP_idem]
    _ = ⟪P.adjoint y, P y⟫_ℂ := by rw [comp_apply, adjoint_inner_left]
    _ = ⟪P y, P y⟫_ℂ := by rw [hadj]
    _ = ((‖P y‖ ^ 2 : ℝ) : ℂ) := inner_self_complex_eq (P y)

private lemma norm_projection_le {𝒦 : Type*} [NormedAddCommGroup 𝒦]
    [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦] {P : 𝒦 →L[ℂ] 𝒦}
    (hP_sa : IsSelfAdjoint P) (hP_idem : P ∘L P = P) (y : 𝒦) :
    ‖P y‖ ≤ ‖y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have hortho : ⟪P y, y - P y⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_self_complex_eq (P y), ← inner_conj_symm,
      inner_projection_eq_norm_sq hP_sa hP_idem, Complex.conj_ofReal, sub_self]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P y) (y - P y) hortho
  rw [add_sub_cancel] at hpyth
  linarith [sq_nonneg ‖y - P y‖]

private lemma eq_projection_of_inner_projection_eq_norm_sq {𝒦 : Type*} [NormedAddCommGroup 𝒦]
    [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦] {P : 𝒦 →L[ℂ] 𝒦}
    (hP_sa : IsSelfAdjoint P) (hP_idem : P ∘L P = P) {x : 𝒦}
    (hnorm : ⟪x, P x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ)) :
    P x = x := by
  have hPnorm : ((‖P x‖ ^ 2 : ℝ) : ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_projection_eq_norm_sq hP_sa hP_idem x, hnorm]
  have hPx_inner : ⟪P x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, hnorm, Complex.conj_ofReal]
  have hdiff : ⟪x - P x, x - P x⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_self_complex_eq x, inner_self_complex_eq (P x),
      hnorm, hPx_inner, hPnorm]
    ring
  exact (sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℂ)).1 hdiff)).symm

private lemma gramSum_dilation_eq {𝒦 : Type*} [NormedAddCommGroup 𝒦]
    [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦]
    {W : H →ₗᵢ[ℂ] 𝒦} {U : 𝒦 ≃ₗᵢ[ℂ] 𝒦} {P : 𝒦 →L[ℂ] 𝒦}
    {K : ℕ → ℕ → (H →L[ℂ] H)}
    (hK : ∀ m n : ℕ,
      K m n =
        W.toContinuousLinearMap.adjoint ∘L
          (U.toLinearIsometry.toContinuousLinearMap.adjoint ^ m) ∘L
          P ∘L
          (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L
          W.toContinuousLinearMap)
    (N : ℕ) (m : Fin N → ℕ) (a : Fin N → H) :
    (∑ i : Fin N, ∑ j : Fin N, ⟪a i, K (m i) (m j) (a j)⟫_ℂ) =
      ⟪∑ i : Fin N, (U.toLinearIsometry.toContinuousLinearMap ^ (m i)) (W (a i)),
        P (∑ j : Fin N, (U.toLinearIsometry.toContinuousLinearMap ^ (m j)) (W (a j)))⟫_ℂ := by
  let Uop := U.toLinearIsometry.toContinuousLinearMap
  have hadj_pow (k : ℕ) : Uop.adjoint ^ k = adjoint (Uop ^ k) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pow]
  have hterm (i j : Fin N) :
      ⟪a i, K (m i) (m j) (a j)⟫_ℂ =
        ⟪(Uop ^ (m i)) (W (a i)), P ((Uop ^ (m j)) (W (a j)))⟫_ℂ := by
    rw [hK (m i) (m j)]
    simp only [Uop, comp_apply, hadj_pow, adjoint_inner_right,
      LinearIsometry.coe_toContinuousLinearMap]
  simp_rw [hterm]
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]

private lemma norm_sq_finsuppSum_kerFun {K : ℕ → ℕ → (H →L[ℂ] H)} [Fact (Matrix.of K).PosSemidef]
    (f : ℕ × H →₀ ℂ) (shift : ℕ → ℕ) :
    ‖f.sum (fun p z ↦ z • RKHS.kerFun (RKHS.OfKernel (Matrix.of K)) (shift p.1) p.2)‖ ^ 2 =
      RCLike.re (f.sum fun ⟨m, u⟩ z ↦
        f.sum fun ⟨n, v⟩ w ↦ star z * w * ⟪K (shift n) (shift m) u, v⟫_ℂ) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  congr 1
  simp only [Finsupp.sum, sum_inner, inner_smul_left]
  simp only [inner_sum, inner_smul_right]
  simp only [Finset.mul_sum, RKHS.inner_kerFun, RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel,
    Matrix.of_apply, starRingEnd_apply]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  ring

private lemma exists_shift_contraction_ofKernel {K : ℕ → ℕ → (H →L[ℂ] H)}
    (hK_pd : IsPDKernel K)
    (hShift : IsPDKernel (fun m n ↦ K m n - shiftKernel K m n)) :
    ∃ (H' : Type v) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℂ H') (_ : CompleteSpace H')
      (V : ℕ → (H →L[ℂ] H')) (B : H' →L[ℂ] H'),
      (∀ m n : ℕ, (V m).adjoint ∘L V n = K m n) ∧
      ‖B‖ ≤ 1 ∧
      ∀ n : ℕ, (B ^ n) ∘L V 0 = V n := by
  have : Fact (Matrix.of K).PosSemidef := ⟨isPDKernel_iff_matrixPosSemidef.1 hK_pd⟩
  have hShift_pos : (Matrix.of (fun m n ↦ K m n - shiftKernel K m n)).PosSemidef :=
    isPDKernel_iff_matrixPosSemidef.1 hShift
  let H' := RKHS.OfKernel (Matrix.of K)
  let V : ℕ → (H →L[ℂ] H') := fun n ↦ RKHS.kerFun H' n
  have hVV (m n : ℕ) : (V m).adjoint ∘L V n = K m n := by
    rw [← RKHS.kernel_apply, RKHS.OfKernel.kernel_ofKernel]
    rfl
  let φ₀ : (ℕ × H →₀ ℂ) →ₗ[ℂ] H' :=
    Finsupp.linearCombination ℂ (fun p : ℕ × H ↦ V p.1 p.2)
  let φ₁ : (ℕ × H →₀ ℂ) →ₗ[ℂ] H' :=
    Finsupp.linearCombination ℂ (fun p : ℕ × H ↦ V (p.1 + 1) p.2)
  have hφ_bound : ∀ f : ℕ × H →₀ ℂ, ‖φ₁ f‖ ≤ ‖φ₀ f‖ := by
    intro f
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have h0 : ‖φ₀ f‖ ^ 2 = RCLike.re (f.sum fun ⟨m, u⟩ z ↦
        f.sum fun ⟨n, v⟩ w ↦ star z * w * ⟪K n m u, v⟫_ℂ) := by
      simpa [φ₀, V, Finsupp.linearCombination_apply] using norm_sq_finsuppSum_kerFun f id
    have h1 : ‖φ₁ f‖ ^ 2 = RCLike.re (f.sum fun ⟨m, u⟩ z ↦
        f.sum fun ⟨n, v⟩ w ↦ star z * w * ⟪shiftKernel K n m u, v⟫_ℂ) := by
      simpa [φ₁, V, shiftKernel_apply, Finsupp.linearCombination_apply] using
        norm_sq_finsuppSum_kerFun f (· + 1)
    have hdiff : ‖φ₀ f‖ ^ 2 - ‖φ₁ f‖ ^ 2 =
        RCLike.re (f.sum fun ⟨m, u⟩ z ↦
          f.sum fun ⟨n, v⟩ w ↦ star z * w * ⟪(K n m - shiftKernel K n m) u, v⟫_ℂ) := by
      rw [h0, h1, ← map_sub]
      congr 1
      rw [← Finsupp.sum_sub]
      refine Finsupp.sum_congr fun ⟨m, u⟩ z ↦ ?_
      rw [← Finsupp.sum_sub]
      refine Finsupp.sum_congr fun ⟨n, v⟩ w ↦ ?_
      simp [sub_apply, inner_sub_left, mul_sub]
    have hnonneg :
        0 ≤ RCLike.re (f.sum fun ⟨m, u⟩ z ↦
          f.sum fun ⟨n, v⟩ w ↦ star z * w * ⟪(K n m - shiftKernel K n m) u, v⟫_ℂ) := by
      simp only [RCLike.star_def]
      simpa only [Matrix.of_apply] using hShift_pos.re_sum_kernel f
    linarith
  have hker : LinearMap.ker φ₀ ≤ LinearMap.ker φ₁ := by
    intro f hf
    rw [LinearMap.mem_ker] at hf ⊢
    have hle := hφ_bound f
    rw [hf, norm_zero] at hle
    exact norm_le_zero_iff.1 hle
  let qEquiv : ((ℕ × H →₀ ℂ) ⧸ LinearMap.ker φ₀) ≃ₗ[ℂ] LinearMap.range φ₀ :=
    φ₀.quotKerEquivRange
  let B_range : LinearMap.range φ₀ →ₗ[ℂ] H' :=
    (Submodule.liftQ (LinearMap.ker φ₀) φ₁ hker).comp qEquiv.symm.toLinearMap
  have hB_range_apply (f : ℕ × H →₀ ℂ) :
      B_range ⟨φ₀ f, LinearMap.mem_range_self φ₀ f⟩ = φ₁ f := by
    have hq : qEquiv.symm ⟨φ₀ f, LinearMap.mem_range_self φ₀ f⟩ =
        Submodule.Quotient.mk f := by
      apply qEquiv.injective
      simp [qEquiv]
    simp [B_range, hq]
  have hB_range_bound : ∀ y : LinearMap.range φ₀, ‖B_range y‖ ≤ 1 * ‖y‖ := by
    rintro ⟨_, f, rfl⟩
    rw [one_mul, hB_range_apply]
    exact hφ_bound f
  let B₀ : LinearMap.range φ₀ →L[ℂ] H' := B_range.mkContinuous 1 hB_range_bound
  have hdense : DenseRange (LinearMap.range φ₀).subtypeL := by
    rw [denseRange_iff_closure_range]
    have hrange_eq : Set.range (LinearMap.range φ₀).subtypeL =
        ((Submodule.span ℂ {x : H' | ∃ (n : ℕ) (a : H), RKHS.kerFun H' n a = x} :
          Submodule ℂ H') : Set H') := by
      have hspan_eq :
          Submodule.span ℂ (Set.range fun p : ℕ × H ↦ V p.1 p.2) =
            Submodule.span ℂ {x : H' | ∃ (n : ℕ) (a : H), RKHS.kerFun H' n a = x} := by
        congr 1
        ext x
        simp [V]
      simp [φ₀, Finsupp.range_linearCombination, hspan_eq]
    rw [hrange_eq, ← Submodule.topologicalClosure_coe, RKHS.kerFun_dense H', Submodule.top_coe]
  let B : H' →L[ℂ] H' := B₀.extend (LinearMap.range φ₀).subtypeL
  have hB_norm : ‖B‖ ≤ 1 := by
    refine (B₀.opNorm_extend_le (N := 1) hdense fun x ↦ by simp).trans ?_
    have hB₀_le : ‖B₀‖ ≤ 1 := LinearMap.mkContinuous_norm_le B_range zero_le_one hB_range_bound
    simpa using hB₀_le
  have hBV (n : ℕ) (a : H) : B (V n a) = V (n + 1) a := by
    have hmem : V n a ∈ LinearMap.range φ₀ :=
      ⟨Finsupp.single (n, a) 1, by simp [φ₀, Finsupp.linearCombination_single]⟩
    have hext : B ((LinearMap.range φ₀).subtypeL ⟨V n a, hmem⟩) = B₀ ⟨V n a, hmem⟩ :=
      B₀.extend_eq hdense isometry_subtype_coe.isUniformInducing ⟨V n a, hmem⟩
    change B ((LinearMap.range φ₀).subtypeL ⟨V n a, hmem⟩) = V (n + 1) a
    rw [hext]
    have hsingle0 : φ₀ (Finsupp.single (n, a) 1) = V n a := by
      simp [φ₀, Finsupp.linearCombination_single]
    have hsingle1 : φ₁ (Finsupp.single (n, a) 1) = V (n + 1) a := by
      simp [φ₁, Finsupp.linearCombination_single]
    have hsub : (⟨V n a, hmem⟩ : LinearMap.range φ₀) =
        ⟨φ₀ (Finsupp.single (n, a) 1), LinearMap.mem_range_self φ₀ _⟩ :=
      Subtype.ext hsingle0.symm
    rw [hsub]
    change B_range ⟨φ₀ (Finsupp.single (n, a) 1), LinearMap.mem_range_self φ₀ _⟩ = _
    rw [hB_range_apply, hsingle1]
  have hB_pow (n : ℕ) : (B ^ n) ∘L V 0 = V n := by
    induction n with
    | zero =>
      rw [pow_zero, one_def, id_comp]
    | succ n ih =>
      ext a
      rw [pow_succ', ContinuousLinearMap.mul_def, comp_assoc, comp_apply, comp_apply]
      have hna := congrArg (fun f : H →L[ℂ] H' ↦ f a) ih
      rw [comp_apply] at hna
      rw [hna, hBV n a]
  exact ⟨H', inferInstance, inferInstance, inferInstance, V, B, hVV, hB_norm, hB_pow⟩

/-- **Theorem 8 (`thm:8`)**: Let `A : Ω → (H →L[ℂ] H)` be a random operator on a probability space
`(Ω, ℙ)` with moment kernel `K(m, n) = 𝔼[A^{*m} A^n]` and shifted kernel
`K_{shift}(m, n) = K(m + 1, n + 1)`. Then:
1. There exists a moment dilation `(𝒦, W, U, P)` satisfying `U^* P U ≤ P` on
   `overline{span}{U^k W H : k ∈ ℕ}`
if and only if
2. `K_{shift} ≤ K`, i.e., `K - K_{shift} ∈ pd(ℕ, H)`. -/
theorem admitsMomentDilation_with_subspace_ineq_iff {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {A : Ω → (H →L[ℂ] H)}
    (hA_int : ∀ m n : ℕ, Integrable (fun ω ↦ ((adjoint (A ω)) ^ m) ∘L ((A ω) ^ n)) ℙ) :
    (∃ (𝒦 : Type v) (_ : NormedAddCommGroup 𝒦) (_ : InnerProductSpace ℂ 𝒦) (_ : CompleteSpace 𝒦)
        (W : H →ₗᵢ[ℂ] 𝒦) (U : 𝒦 ≃ₗᵢ[ℂ] 𝒦) (P : 𝒦 →L[ℂ] 𝒦),
      IsSelfAdjoint P ∧ P ∘L P = P ∧
      (∀ m n : ℕ,
        momentKernel ℙ A m n =
          W.toContinuousLinearMap.adjoint ∘L
            (U.toLinearIsometry.toContinuousLinearMap.adjoint ^ m) ∘L
            P ∘L
            (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L
            W.toContinuousLinearMap) ∧
      ∀ y ∈ dilationCyclicSubspace W U,
        RCLike.re ⟪y, (U.toLinearIsometry.toContinuousLinearMap.adjoint ∘L P ∘L
          U.toLinearIsometry.toContinuousLinearMap) y⟫_ℂ ≤
          RCLike.re ⟪y, P y⟫_ℂ) ↔
    IsPDKernel (fun m n ↦ momentKernel ℙ A m n - shiftKernel (momentKernel ℙ A) m n) := by
  constructor
  · rintro ⟨𝒦, _, _, _, W, U, P, hP_sa, hP_idem, hDil, hSub⟩ N m a
    let Uop := U.toLinearIsometry.toContinuousLinearMap
    let y : 𝒦 := ∑ i : Fin N, (Uop ^ (m i)) (W (a i))
    have hy_mem : y ∈ dilationCyclicSubspace W U := by
      refine Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun i _ ↦ ?_)
      exact Submodule.subset_span ⟨m i, a i, rfl⟩
    have hK_quad :
        (∑ i : Fin N, ∑ j : Fin N, ⟪a i, momentKernel ℙ A (m i) (m j) (a j)⟫_ℂ) =
          ⟪y, P y⟫_ℂ :=
      gramSum_dilation_eq hDil N m a
    have hShift_dil : ∀ r s : ℕ,
        shiftKernel (momentKernel ℙ A) r s =
          W.toContinuousLinearMap.adjoint ∘L (Uop.adjoint ^ r) ∘L
            (Uop.adjoint ∘L P ∘L Uop) ∘L (Uop ^ s) ∘L W.toContinuousLinearMap := by
      intro r s
      rw [shiftKernel_apply, hDil (r + 1) (s + 1), pow_succ, pow_succ']
      simp only [← ContinuousLinearMap.mul_def]
      ac_rfl
    have hShift_quad :
        (∑ i : Fin N, ∑ j : Fin N,
          ⟪a i, shiftKernel (momentKernel ℙ A) (m i) (m j) (a j)⟫_ℂ) =
          ⟪y, (Uop.adjoint ∘L P ∘L Uop) y⟫_ℂ :=
      gramSum_dilation_eq hShift_dil N m a
    have hdiff :
        (∑ i : Fin N, ∑ j : Fin N,
          ⟪a i, (momentKernel ℙ A (m i) (m j) -
            shiftKernel (momentKernel ℙ A) (m i) (m j)) (a j)⟫_ℂ) =
          ⟪y, P y⟫_ℂ - ⟪y, (Uop.adjoint ∘L P ∘L Uop) y⟫_ℂ := by
      simp only [sub_apply, inner_sub_right, Finset.sum_sub_distrib]
      rw [hK_quad, hShift_quad]
    have hPy : ⟪y, P y⟫_ℂ = ((‖P y‖ ^ 2 : ℝ) : ℂ) := inner_projection_eq_norm_sq hP_sa hP_idem y
    have hPUy : ⟪y, (Uop.adjoint ∘L P ∘L Uop) y⟫_ℂ = ((‖P (Uop y)‖ ^ 2 : ℝ) : ℂ) := by
      rw [comp_apply, comp_apply, adjoint_inner_right, inner_projection_eq_norm_sq hP_sa hP_idem]
    rw [hdiff, hPy, hPUy, ← Complex.ofReal_sub, Complex.nonneg_iff]
    refine ⟨?_, Complex.ofReal_im (‖P y‖ ^ 2 - ‖P (Uop y)‖ ^ 2)⟩
    have hsub_y := hSub y hy_mem
    rw [hPy, hPUy] at hsub_y
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at hsub_y ⊢
    linarith
  · intro hShift
    let K := momentKernel ℙ A
    obtain ⟨H', _, _, _, V, B, hVV, hB_norm, hB_pow⟩ :=
      exists_shift_contraction_ofKernel (isPDKernel_momentKernel hA_int) hShift
    have hV0_isom : Isometry (V 0) := by
      rw [isometry_iff_adjoint_comp_self, hVV 0 0, momentKernel_apply]
      simp [one_def]
    obtain ⟨𝒦, _, _, _, J, U, hU_pow, _, _⟩ := OperatorDilation.szNagy_unitary_dilation hB_norm
    let V0_isom : H →ₗᵢ[ℂ] H' :=
      { toLinearMap := (V 0).toLinearMap
        norm_map' := hV0_isom.norm_map_of_map_zero (map_zero (V 0)) }
    let W : H →ₗᵢ[ℂ] 𝒦 := J.comp V0_isom
    let P : 𝒦 →L[ℂ] 𝒦 := J.toContinuousLinearMap ∘L J.toContinuousLinearMap.adjoint
    have hP_sa : IsSelfAdjoint P := by
      rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, adjoint_comp, adjoint_adjoint]
    have hP_idem : P ∘L P = P := by
      have hJ_isom : J.toContinuousLinearMap.adjoint ∘L J.toContinuousLinearMap = 1 :=
        (isometry_iff_adjoint_comp_self J.toContinuousLinearMap).1 J.isometry
      calc
        P ∘L P = J.toContinuousLinearMap ∘L
            (J.toContinuousLinearMap.adjoint ∘L J.toContinuousLinearMap) ∘L
            J.toContinuousLinearMap.adjoint := by simp only [P, comp_assoc]
        _ = P := by rw [hJ_isom, one_def, id_comp]
    have hDil : ∀ m n : ℕ,
        momentKernel ℙ A m n =
          W.toContinuousLinearMap.adjoint ∘L
            (U.toLinearIsometry.toContinuousLinearMap.adjoint ^ m) ∘L
            P ∘L
            (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L
            W.toContinuousLinearMap := by
      intro m n
      have hW_clm : W.toContinuousLinearMap = J.toContinuousLinearMap ∘L V 0 := rfl
      have hBm : (B ^ m).adjoint = J.toContinuousLinearMap.adjoint ∘L
          (U.toLinearIsometry.toContinuousLinearMap.adjoint ^ m) ∘L J.toContinuousLinearMap := by
        have h1 := congrArg ContinuousLinearMap.adjoint (hU_pow m)
        rw [adjoint_comp, adjoint_comp, adjoint_adjoint, comp_assoc] at h1
        have hadj_u : (U.toLinearIsometry.toContinuousLinearMap ^ m).adjoint =
            U.toLinearIsometry.toContinuousLinearMap.adjoint ^ m := by
          rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
            star_pow]
        rw [hadj_u] at h1
        exact h1.symm
      calc
        momentKernel ℙ A m n = (V m).adjoint ∘L V n := (hVV m n).symm
        _ = ((B ^ m) ∘L V 0).adjoint ∘L ((B ^ n) ∘L V 0) := by rw [hB_pow m, hB_pow n]
        _ = (V 0).adjoint ∘L (B ^ m).adjoint ∘L (B ^ n) ∘L V 0 := by
            simp only [adjoint_comp, comp_assoc]
        _ = (V 0).adjoint ∘L
              (J.toContinuousLinearMap.adjoint ∘L
                (U.toLinearIsometry.toContinuousLinearMap.adjoint ^ m) ∘L
                J.toContinuousLinearMap) ∘L
              (J.toContinuousLinearMap.adjoint ∘L
                (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L
                J.toContinuousLinearMap) ∘L V 0 := by
            rw [hBm, hU_pow n]
        _ = W.toContinuousLinearMap.adjoint ∘L
              (U.toLinearIsometry.toContinuousLinearMap.adjoint ^ m) ∘L
              P ∘L
              (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L
              W.toContinuousLinearMap := by
            simp only [hW_clm, P, adjoint_comp, comp_assoc]
    refine ⟨𝒦, inferInstance, inferInstance, inferInstance, W, U, P, hP_sa, hP_idem, hDil, ?_⟩
    let Uop := U.toLinearIsometry.toContinuousLinearMap
    let lhsFn : 𝒦 → ℝ := fun y ↦ RCLike.re ⟪y, (Uop.adjoint ∘L P ∘L Uop) y⟫_ℂ
    let rhsFn : 𝒦 → ℝ := fun y ↦ RCLike.re ⟪y, P y⟫_ℂ
    have hlhs_cont : Continuous lhsFn :=
      RCLike.continuous_re.comp
        (continuous_inner.comp (continuous_id.prodMk (Uop.adjoint ∘L P ∘L Uop).continuous))
    have hrhs_cont : Continuous rhsFn :=
      RCLike.continuous_re.comp (continuous_inner.comp (continuous_id.prodMk P.continuous))
    have hspan_le : ∀ y ∈ Submodule.span ℂ
        {z : 𝒦 | ∃ (k : ℕ) (a : H), z = (Uop ^ k) (W a)}, lhsFn y ≤ rhsFn y := by
      intro y hy
      rw [Submodule.mem_span_set'] at hy
      obtain ⟨N, c, g, rfl⟩ := hy
      choose k a hg using fun i : Fin N ↦ (g i).2
      let b : Fin N → H := fun i ↦ c i • a i
      have hy_eq : (∑ i : Fin N, c i • (g i : 𝒦)) = ∑ i : Fin N, (Uop ^ (k i)) (W (b i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [b]
        rw [hg i, map_smul, map_smul]
      rw [hy_eq]
      have hK_quad := gramSum_dilation_eq hDil N k b
      have hShift_dil : ∀ r s : ℕ,
          shiftKernel (momentKernel ℙ A) r s =
            W.toContinuousLinearMap.adjoint ∘L (Uop.adjoint ^ r) ∘L
              (Uop.adjoint ∘L P ∘L Uop) ∘L (Uop ^ s) ∘L W.toContinuousLinearMap := by
        intro r s
        rw [shiftKernel_apply, hDil (r + 1) (s + 1), pow_succ, pow_succ']
        simp only [← ContinuousLinearMap.mul_def]
        ac_rfl
      have hShift_quad := gramSum_dilation_eq hShift_dil N k b
      have hdiff_nonneg := (Complex.nonneg_iff.1 (hShift N k b)).1
      simp only [sub_apply, inner_sub_right, Finset.sum_sub_distrib, Complex.sub_re] at hdiff_nonneg
      rw [hK_quad, hShift_quad] at hdiff_nonneg
      change RCLike.re ⟪_, _⟫_ℂ ≤ RCLike.re ⟪_, _⟫_ℂ
      simp only [RCLike.re_to_complex]
      linarith
    intro y hy
    exact isClosed_le hlhs_cont hrhs_cont |>.closure_subset_iff.2 hspan_le hy

/-- **Sufficiency half of Theorem 8**: if `K_{shift} ≤ K` (`K - K_{shift} ∈ pd(ℕ, H)`), then `A`
admits a moment dilation. -/
theorem admitsMomentDilation_of_shiftKernel_le {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {A : Ω → (H →L[ℂ] H)}
    (hA_int : ∀ m n : ℕ, Integrable (fun ω ↦ ((adjoint (A ω)) ^ m) ∘L ((A ω) ^ n)) ℙ)
    (hShift : IsPDKernel (fun m n ↦ momentKernel ℙ A m n - shiftKernel (momentKernel ℙ A) m n)) :
    AdmitsMomentDilation ℙ A := by
  obtain ⟨𝒦, i1, i2, i3, W, U, P, hP_sa, hP_idem, hDil, _⟩ :=
    (admitsMomentDilation_with_subspace_ineq_iff hA_int).2 hShift
  exact ⟨𝒦, i1, i2, i3, W, U, P, hP_sa, hP_idem, hDil⟩

/-- **Corollary 9 (forward direction)**: in any moment dilation `(𝒦, W, U, P)`, if `P = I_𝒦`,
then the moment kernel is shift-invariant (`K_{shift} = K`). -/
theorem shiftKernel_eq_of_projection_eq_one {ℙ : Measure Ω} {A : Ω → (H →L[ℂ] H)}
    {𝒦 : Type v} [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦]
    {W : H →ₗᵢ[ℂ] 𝒦} {U : 𝒦 ≃ₗᵢ[ℂ] 𝒦} {P : 𝒦 →L[ℂ] 𝒦}
    (hP : P = 1)
    (hDil : ∀ m n : ℕ,
      momentKernel ℙ A m n =
        W.toContinuousLinearMap.adjoint ∘L
          (U.toLinearIsometry.toContinuousLinearMap.adjoint ^ m) ∘L
          P ∘L
          (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L
          W.toContinuousLinearMap) :
    shiftKernel (momentKernel ℙ A) = momentKernel ℙ A := by
  ext m n a
  rw [shiftKernel_apply, hDil (m + 1) (n + 1), hDil m n, hP, one_def, id_comp, id_comp]
  have hcancel :
      (U.toLinearIsometry.toContinuousLinearMap.adjoint ^ (m + 1)) ∘L
        (U.toLinearIsometry.toContinuousLinearMap ^ (n + 1)) =
      (U.toLinearIsometry.toContinuousLinearMap.adjoint ^ m) ∘L
        (U.toLinearIsometry.toContinuousLinearMap ^ n) := by
    rw [pow_succ, pow_succ']
    simp only [← ContinuousLinearMap.mul_def]
    have hu : U.toLinearIsometry.toContinuousLinearMap.adjoint *
        U.toLinearIsometry.toContinuousLinearMap = 1 :=
      unitary_adjoint_comp_self U
    calc
      (U.toLinearIsometry.toContinuousLinearMap.adjoint ^ m *
          U.toLinearIsometry.toContinuousLinearMap.adjoint) *
          (U.toLinearIsometry.toContinuousLinearMap *
            U.toLinearIsometry.toContinuousLinearMap ^ n)
        = U.toLinearIsometry.toContinuousLinearMap.adjoint ^ m *
            (U.toLinearIsometry.toContinuousLinearMap.adjoint *
              U.toLinearIsometry.toContinuousLinearMap) *
            U.toLinearIsometry.toContinuousLinearMap ^ n := by ac_rfl
      _ = U.toLinearIsometry.toContinuousLinearMap.adjoint ^ m *
            U.toLinearIsometry.toContinuousLinearMap ^ n := by rw [hu, mul_one]
  exact congrArg (fun T ↦ (W.toContinuousLinearMap.adjoint ∘L T ∘L W.toContinuousLinearMap) a)
    hcancel

/-- **Corollary 9 (equivalence)**: `A` admits a moment dilation with `P = I_𝒦`
(`𝔼[A^{*m} A^n] = W^* U^{*m} U^n W`) if and only if its moment kernel `K` is shift-invariant
(`K_{shift} = K`). -/
theorem admitsMomentDilation_with_id_iff_shift_invariant {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {A : Ω → (H →L[ℂ] H)}
    (hA_int : ∀ m n : ℕ, Integrable (fun ω ↦ ((adjoint (A ω)) ^ m) ∘L ((A ω) ^ n)) ℙ) :
    (∃ (𝒦 : Type v) (_ : NormedAddCommGroup 𝒦) (_ : InnerProductSpace ℂ 𝒦) (_ : CompleteSpace 𝒦)
        (W : H →ₗᵢ[ℂ] 𝒦) (U : 𝒦 ≃ₗᵢ[ℂ] 𝒦),
      ∀ m n : ℕ,
        momentKernel ℙ A m n =
          W.toContinuousLinearMap.adjoint ∘L
            (U.toLinearIsometry.toContinuousLinearMap.adjoint ^ m) ∘L
            (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L
            W.toContinuousLinearMap) ↔
    shiftKernel (momentKernel ℙ A) = momentKernel ℙ A := by
  constructor
  · rintro ⟨𝒦, _, _, _, W, U, hDil⟩
    refine shiftKernel_eq_of_projection_eq_one
      (W := W) (U := U) (P := (1 : 𝒦 →L[ℂ] 𝒦)) rfl fun m n ↦ ?_
    rw [hDil m n, one_def, id_comp]
  · intro hStat
    have hShift_zero :
        (fun m n ↦ momentKernel ℙ A m n - shiftKernel (momentKernel ℙ A) m n) =
          fun _ _ ↦ 0 := by
      ext m n
      rw [hStat, sub_self]
    have hShift_pd :
        IsPDKernel (fun m n ↦ momentKernel ℙ A m n - shiftKernel (momentKernel ℙ A) m n) := by
      rw [hShift_zero]
      exact isPDKernel_zero
    let K := momentKernel ℙ A
    have hK_pd : IsPDKernel K := isPDKernel_momentKernel hA_int
    have hHerm := hK_pd.isHermitian_matrix
    obtain ⟨𝒦, _, _, _, W, U, P, hP_sa, hP_idem, hDil, _⟩ :=
      (admitsMomentDilation_with_subspace_ineq_iff hA_int).2 hShift_pd
    have hK_diag_shift : ∀ m n : ℕ, K m n = if m ≤ n then K 0 (n - m) else K (m - n) 0 := by
      intro m n
      induction m generalizing n with
      | zero => simp
      | succ m ih =>
        cases n with
        | zero => simp
        | succ n =>
          have hstep : K (m + 1) (n + 1) = K m n := congrFun (congrFun hStat m) n
          rw [hstep, ih n]
          simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right]
    let Uop := U.toLinearIsometry.toContinuousLinearMap
    have hU_pow_isom (r : ℕ) : Isometry ((Uop ^ r : 𝒦 →L[ℂ] 𝒦)) := by
      induction r with
      | zero => simpa [one_def] using isometry_id
      | succ r ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def]
        exact U.isometry.comp ih
    have hPk (k : ℕ) (a : H) : P ((Uop ^ k) (W a)) = (Uop ^ k) (W a) := by
      refine eq_projection_of_inner_projection_eq_norm_sq hP_sa hP_idem ?_
      have hKkk : K k k = 1 := by
        rw [hK_diag_shift k k]
        simp [K, momentKernel_apply, one_def]
      have h1 := congrArg (fun T : H →L[ℂ] H ↦ ⟪a, T a⟫_ℂ) (hDil k k)
      change ⟪a, K k k a⟫_ℂ = _ at h1
      rw [hKkk, one_apply_eq_self, inner_self_complex_eq] at h1
      simp only [comp_apply] at h1
      rw [adjoint_inner_right] at h1
      change ((‖a‖ ^ 2 : ℝ) : ℂ) = ⟪W a, (Uop.adjoint ^ k) (P ((Uop ^ k) (W a)))⟫_ℂ at h1
      have hadj_pow : Uop.adjoint ^ k = adjoint (Uop ^ k) := by
        rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pow]
      rw [hadj_pow, adjoint_inner_right] at h1
      have hnorm_x : ‖(Uop ^ k) (W a)‖ = ‖a‖ := by
        rw [(hU_pow_isom k).norm_map_of_map_zero (map_zero _), W.norm_map]
      rw [hnorm_x]
      exact h1.symm
    have h0n (k : ℕ) :
        W.toContinuousLinearMap.adjoint ∘L (Uop ^ k) ∘L W.toContinuousLinearMap = K 0 k := by
      ext a
      have h0 := congrArg (fun T : H →L[ℂ] H ↦ T a) (hDil 0 k)
      change momentKernel ℙ A 0 k a =
        W.toContinuousLinearMap.adjoint ((1 : 𝒦 →L[ℂ] 𝒦) (P ((Uop ^ k) (W a)))) at h0
      simp only [one_def, id_apply] at h0
      rw [hPk k a] at h0
      exact h0.symm
    refine ⟨𝒦, inferInstance, inferInstance, inferInstance, W, U, fun m n ↦ ?_⟩
    change K m n =
      W.toContinuousLinearMap.adjoint ∘L
        ((U.toLinearIsometry.toContinuousLinearMap.adjoint ^ m) ∘L
          (U.toLinearIsometry.toContinuousLinearMap ^ n)) ∘L
        W.toContinuousLinearMap
    rw [unitary_adjoint_pow_comp_pow U m n, hK_diag_shift m n]
    split_ifs with hmn
    · exact (h0n (n - m)).symm
    · have hadj_K : adjoint (K 0 (m - n)) = K (m - n) 0 := by
        have := congrFun (congrFun hHerm (m - n)) 0
        simpa [Matrix.conjTranspose_apply, Matrix.of_apply, star_eq_adjoint] using this
      have h1 := congrArg ContinuousLinearMap.adjoint (h0n (m - n))
      rw [adjoint_comp, adjoint_comp, adjoint_adjoint, comp_assoc] at h1
      have hadj_u : (Uop ^ (m - n)).adjoint = Uop.adjoint ^ (m - n) := by
        rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pow]
      rw [hadj_u] at h1
      rw [h1, hadj_K]

end Theorem8AndCorollary9

end Papers.arxiv_2508_10321
