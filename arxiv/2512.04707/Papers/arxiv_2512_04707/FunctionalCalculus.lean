module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghai Huo, Guangbin Ren, Irene Sabadini,
   "Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition",
   arXiv:2512.04707 (v1), https://arxiv.org/abs/2512.04707. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04707.SpectrumAlgebra
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Right and Left Octonionic Functional Calculi

This module formalizes Subsection 11.2 of Qinghai Huo, Guangbin Ren, and Irene Sabadini,
*Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition* (`arXiv:2512.04707v1`),
under standard Lean axioms. Theorem 11.2 (`regCompPow`, power preservation, para-linearity,
real-part multiplicativity, and involution duality) appears in
`Papers.«arxiv-2512.04707».FunctionalCalculusProperties`, basis independence (Theorem 11.3)
appears in `Papers.«arxiv-2512.04707».FunctionalCalculusUniqueness`, and Remark 11.4 together with
Errata #10–#11 appear in `Papers.«arxiv-2512.04707».FunctionalCalculusCounterexamples`.

## Main declarations

- `Papers.«arxiv-2512.04707».kerProj`: the kernel orthogonal projection
  `P_0(x) := ∑' α, P_{vKer α}(x)`, proved bounded (`‖P_0‖ ≤ 1`), para-linear self-adjoint,
  idempotent (`P_0 ⊚ P_0 = P_0`), orthogonal to `sliceProj (vPos i) _`, and satisfying Parseval
  completeness `P_0 x + ∑' i, P_{vPos i} x = x`.
- `Papers.«arxiv-2512.04707».rightFuncCalc`, `Papers.«arxiv-2512.04707».leftFuncCalc`:
  Definition 11.1 right and left functional calculi
  `Φ, Ψ : BoundedOctFun (spectralSet lam) →ₗ[ℝ] ContinuousRightParaLinearMap H H` defined via
  strong pointwise convergence, with explicit series formulas `hasSum_rightFuncCalc`,
  `hasSum_leftFuncCalc`, evaluation on constants (`rightFuncCalc_const`, `leftFuncCalc_const`),
  agreement on `reSubmodule (BoundedOctFun (spectralSet lam))`, and norm bounds
  (`‖Φ(f)‖ ≤ ‖f‖` on real functions and `‖Φ(f)‖ ≤ 8 * ‖f‖` in general).

## Source correspondence (`arXiv:2512.04707v1`)

- Subsection 11.2 (`251103Oselfadjoint.tex:1962-1982`, `\label{def:functional_calculi}`):
  `kerProj`, `kerProj_regComp_self`, `kerProj_regComp_sliceProj`, `sliceProj_regComp_kerProj`,
  `kerProj_add_tsum_sliceProj`, `rightFuncCalc`, `leftFuncCalc`, `hasSum_rightFuncCalc`,
  `hasSum_leftFuncCalc`, `rightFuncCalc_const`, `leftFuncCalc_const`, `rightFuncCalc_one`,
  `leftFuncCalc_one`.
- Subsection 11.3, part (5) (`251103Oselfadjoint.tex:2010-2017,2074-2087`,
  `\label{thm:functional_calculus_properties}`): `norm_rightFuncCalc_le_of_mem_reSubmodule`,
  `norm_rightFuncCalc_le`, `norm_leftFuncCalc_le_of_mem_reSubmodule`, `norm_leftFuncCalc_le`.
- See `README.md#formalization-notes` for details on strong vs. operator-norm convergence
  (`Erratum #10`).
-/

public section

namespace Papers.arxiv_2512_04707

open Filter TauCeti
open scoped InnerProductSpace Topology

/-! ### Strong Orthogonal Series Helper Lemmas on `H` -/

section SumHelpers

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H]

private theorem real_inner_octSMulRight_eq_zero_of_isWeakAssocOrthonormal_fc
    {ι : Type*} {v : ι → H} (hv : IsWeakAssocOrthonormal v)
    {i j : ι} (hij : i ≠ j) (p q : DivisionOctonionReal) :
    ⟪v i ◃ p, v j ◃ q⟫_ℝ = 0 := by
  have horth := orthonormal_real_of_isWeakAssocOrthonormal hv
  conv_lhs => rw [oct_eq_sum_octBasis p, map_sum, oct_eq_sum_octBasis q, map_sum]
  simp only [octSMulRight_smul_right, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  have hne : (i, l) ≠ (j, k) := fun h ↦ hij (congr_arg Prod.fst h)
  have hinner : ⟪v i ◃ octBasis l, v j ◃ octBasis k⟫_ℝ = 0 := horth.2 hne
  rw [hinner, mul_zero, mul_zero]

section CompleteSumHelpers
variable [CompleteSpace H]

private theorem hasSum_orth_sliceProj_mul {ι : Type*} {v : ι → H}
    (hv : IsWeakAssocOrthonormal v) (hv_slice : ∀ i, v i ∈ sliceCone H)
    (c : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ i, |c i| ≤ C) (x : H) :
    ∃ y : H, HasSum (fun i : ι ↦ c i • sliceProj (v i) (hv_slice i) x) y ∧
      ‖y‖ ≤ C * ‖x‖ := by
  classical
  have horth : Pairwise fun i j : ι ↦
      ⟪c i • sliceProj (v i) (hv_slice i) x, c j • sliceProj (v j) (hv_slice j) x⟫_ℝ = 0 := by
    intro i j hij
    rw [real_inner_smul_left, real_inner_smul_right, sliceProj_apply, sliceProj_apply,
      real_inner_octSMulRight_eq_zero_of_isWeakAssocOrthonormal_fc hv hij, mul_zero, mul_zero]
  have hsumm_sq : Summable fun i : ι ↦ ‖c i • sliceProj (v i) (hv_slice i) x‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
      ((hv.summable_norm_octInner_sq x).mul_left (C ^ 2))
    rw [norm_smul, Real.norm_eq_abs, sliceProj_apply, norm_octSMulRight,
      hv.isOctOrthonormal.norm_eq_one i, one_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq' (by linarith [abs_nonneg (c i), hc i]) (hc i)) (sq_nonneg _)
  have hs : Summable fun i : ι ↦ c i • sliceProj (v i) (hv_slice i) x := by
    rw [summable_iff_vanishing_norm]
    intro ε hε
    have hs' := summable_iff_vanishing_norm.mp hsumm_sq
    rcases hs' (ε ^ 2) (sq_pos_of_pos hε) with ⟨s, hs⟩
    refine ⟨s, fun t hdisj ↦ ?_⟩
    have hnorm_sq : ‖∑ i ∈ t, c i • sliceProj (v i) (hv_slice i) x‖ ^ 2 =
        ∑ i ∈ t, ‖c i • sliceProj (v i) (hv_slice i) x‖ ^ 2 :=
      TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (fun {_} _ {_} _ hij ↦ horth hij)
    have hsum_nonneg : 0 ≤ ∑ i ∈ t, ‖c i • sliceProj (v i) (hv_slice i) x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hlt : ∑ i ∈ t, ‖c i • sliceProj (v i) (hv_slice i) x‖ ^ 2 < ε ^ 2 := by
      have ht := hs t hdisj
      rwa [Real.norm_of_nonneg hsum_nonneg] at ht
    rw [← hnorm_sq] at hlt
    exact (abs_lt_of_sq_lt_sq' hlt hε.le).2
  obtain ⟨y, hy⟩ := hs
  have hsq : HasSum (fun i : ι ↦ ‖c i • sliceProj (v i) (hv_slice i) x‖ ^ 2) (‖y‖ ^ 2) :=
    TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero horth hy
  have htsum_le : ‖y‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    calc ‖y‖ ^ 2
        = ∑' i : ι, ‖c i • sliceProj (v i) (hv_slice i) x‖ ^ 2 := hsq.tsum_eq.symm
      _ ≤ ∑' i : ι, C ^ 2 * ‖octInner (v i) x‖ ^ 2 := by
          refine hsq.summable.tsum_le_tsum (fun i ↦ ?_)
            ((hv.summable_norm_octInner_sq x).mul_left (C ^ 2))
          rw [norm_smul, Real.norm_eq_abs, sliceProj_apply, norm_octSMulRight,
            hv.isOctOrthonormal.norm_eq_one i, one_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right
            (sq_le_sq' (by linarith [abs_nonneg (c i), hc i]) (hc i)) (sq_nonneg _)
      _ = C ^ 2 * ∑' i : ι, ‖octInner (v i) x‖ ^ 2 :=
          (hv.summable_norm_octInner_sq x).tsum_const_smul (C ^ 2)
      _ ≤ C ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left (hv.tsum_norm_octInner_sq_le x) (sq_nonneg C)
      _ = (C * ‖x‖) ^ 2 := by ring
  exact ⟨y, hy, (abs_le_of_sq_le_sq' htsum_le (by positivity)).2⟩

private theorem hasSum_orth_sliceProj {ι : Type*} {v : ι → H}
    (hv : IsWeakAssocOrthonormal v) (hv_slice : ∀ i, v i ∈ sliceCone H) (x : H) :
    ∃ y : H, HasSum (fun i : ι ↦ sliceProj (v i) (hv_slice i) x) y ∧ ‖y‖ ≤ ‖x‖ := by
  have h := hasSum_orth_sliceProj_mul hv hv_slice (fun _ ↦ (1 : ℝ)) zero_le_one
    (fun _ ↦ by norm_num) x
  simpa only [one_smul, one_mul] using h

private theorem summable_orth_sliceProj_mul {ι : Type*} {v : ι → H}
    (hv : IsWeakAssocOrthonormal v) (hv_slice : ∀ i, v i ∈ sliceCone H)
    (c : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ i, |c i| ≤ C) (x : H) :
    Summable fun i : ι ↦ c i • sliceProj (v i) (hv_slice i) x :=
  (hasSum_orth_sliceProj_mul hv hv_slice c hC hc x).choose_spec.1.summable

private theorem summable_orth_sliceProj {ι : Type*} {v : ι → H}
    (hv : IsWeakAssocOrthonormal v) (hv_slice : ∀ i, v i ∈ sliceCone H) (x : H) :
    Summable fun i : ι ↦ sliceProj (v i) (hv_slice i) x :=
  (hasSum_orth_sliceProj hv hv_slice x).choose_spec.1.summable

omit [CompleteSpace H] in
private theorem isRightParaLinear_of_hasSum_pointwise {ι : Type*}
    {T_i : ι → ContinuousRightParaLinearMap H H} {L : H →L[ℝ] H}
    (hsum : ∀ x : H, HasSum (fun i : ι ↦ T_i i x) (L x)) :
    IsRightParaLinear L.toLinearMap := by
  rw [isRightParaLinear_iff]
  intro p x
  have h1 : HasSum (fun i : ι ↦ T_i i x ◃ p) (L x ◃ p) := by
    simpa only [octSMulRightCLM_apply] using (octSMulRightCLM p).hasSum (hsum x)
  have h2 : HasSum (fun i : ι ↦ T_i i (x ◃ p)) (L (x ◃ p)) := hsum (x ◃ p)
  have hdiff : HasSum (fun i : ι ↦ secondRightAssoc p (T_i i).toContinuousLinearMap.toLinearMap x)
      (secondRightAssoc p L.toLinearMap x) := h1.sub h2
  have hre : HasSum (fun i : ι ↦
      reProj (secondRightAssoc p (T_i i).toContinuousLinearMap.toLinearMap x))
      (reProj (secondRightAssoc p L.toLinearMap x)) := by
    simpa only [reProjCLM_apply] using (reProjCLM (H := H)).hasSum hdiff
  have h0 : (fun i : ι ↦ reProj (secondRightAssoc p (T_i i).toContinuousLinearMap.toLinearMap x)) =
      0 := funext fun i ↦ (T_i i).reProj_secondRightAssoc p x
  rw [h0] at hre
  exact hre.unique hasSum_zero

end CompleteSumHelpers

end SumHelpers

/-! ### Subsection 11.2: Kernel Projection `P_0` and Functional Calculi `Φ, Ψ` -/

section KernelProjection

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H] [CompleteSpace H]

private noncomputable def kerProjFun {κKer : Type*} (vKer : κKer → H)
    (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hKer : IsWeakAssocOrthonormal vKer) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun x := ∑' α : κKer, sliceProj (vKer α) (hvKer_slice α) x
      map_add' x₁ x₂ := by
        have h1 := summable_orth_sliceProj hKer hvKer_slice x₁
        have h2 := summable_orth_sliceProj hKer hvKer_slice x₂
        simpa [map_add] using h1.tsum_add h2
      map_smul' r x := by
        have h := summable_orth_sliceProj hKer hvKer_slice x
        simpa [map_smul, ContinuousLinearMap.coe_id] using
          ((r • ContinuousLinearMap.id ℝ H).map_tsum h).symm }
    1
    fun x ↦ by
      rw [one_mul]
      obtain ⟨y, hy, hle⟩ := hasSum_orth_sliceProj hKer hvKer_slice x
      change ‖∑' α : κKer, sliceProj (vKer α) (hvKer_slice α) x‖ ≤ ‖x‖
      rwa [hy.tsum_eq]

/-- Kernel orthogonal projection `P_0(x) := ∑' α, P_{vKer α}(x)` (`251103Oselfadjoint.tex:1965`)
associated with a weak associative orthonormal kernel family `vKer : κKer → H` in `sliceCone H`. -/
noncomputable def kerProj {κKer : Type*} (vKer : κKer → H)
    (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hKer : IsWeakAssocOrthonormal vKer) : ContinuousRightParaLinearMap H H where
  toContinuousLinearMap := kerProjFun vKer hvKer_slice hKer
  paraLinear' := isRightParaLinear_of_hasSum_pointwise fun x ↦ by
    obtain ⟨y, hy, _⟩ := hasSum_orth_sliceProj hKer hvKer_slice x
    have hval : kerProjFun vKer hvKer_slice hKer x = y := hy.tsum_eq
    rwa [hval]

theorem hasSum_kerProj_apply {κKer : Type*} (vKer : κKer → H)
    (hvKer_slice : ∀ α, vKer α ∈ sliceCone H) (hKer : IsWeakAssocOrthonormal vKer) (x : H) :
    HasSum (fun α : κKer ↦ sliceProj (vKer α) (hvKer_slice α) x)
      (kerProj vKer hvKer_slice hKer x) := by
  obtain ⟨y, hy, _⟩ := hasSum_orth_sliceProj hKer hvKer_slice x
  have hval : kerProj vKer hvKer_slice hKer x = y := hy.tsum_eq
  rwa [hval]

theorem kerProj_apply {κKer : Type*} (vKer : κKer → H)
    (hvKer_slice : ∀ α, vKer α ∈ sliceCone H) (hKer : IsWeakAssocOrthonormal vKer) (x : H) :
    kerProj vKer hvKer_slice hKer x = ∑' α : κKer, sliceProj (vKer α) (hvKer_slice α) x :=
  (hasSum_kerProj_apply vKer hvKer_slice hKer x).tsum_eq.symm

theorem norm_kerProj_le {κKer : Type*} (vKer : κKer → H)
    (hvKer_slice : ∀ α, vKer α ∈ sliceCone H) (hKer : IsWeakAssocOrthonormal vKer) :
    ‖kerProj vKer hvKer_slice hKer‖ ≤ 1 :=
  (kerProj vKer hvKer_slice hKer).opNorm_le_bound zero_le_one fun x ↦ by
    rw [one_mul]
    obtain ⟨y, hy, hle⟩ := hasSum_orth_sliceProj hKer hvKer_slice x
    rwa [(hasSum_kerProj_apply vKer hvKer_slice hKer x).unique hy]

theorem kerProj_adjoint {κKer : Type*} (vKer : κKer → H)
    (hvKer_slice : ∀ α, vKer α ∈ sliceCone H) (hKer : IsWeakAssocOrthonormal vKer) :
    (kerProj vKer hvKer_slice hKer).adjoint = kerProj vKer hvKer_slice hKer := by
  rw [← isParaSelfAdjoint_def, isParaSelfAdjoint_iff_real_inner_eq]
  intro x y
  have hx := hasSum_kerProj_apply vKer hvKer_slice hKer x
  have hy := hasSum_kerProj_apply vKer hvKer_slice hKer y
  have hix : HasSum (fun α : κKer ↦ ⟪sliceProj (vKer α) (hvKer_slice α) x, y⟫_ℝ)
      ⟪kerProj vKer hvKer_slice hKer x, y⟫_ℝ := by
    simpa [real_inner_comm] using (innerSL ℝ y).hasSum hx
  have hiy : HasSum (fun α : κKer ↦ ⟪x, sliceProj (vKer α) (hvKer_slice α) y⟫_ℝ)
      ⟪x, kerProj vKer hvKer_slice hKer y⟫_ℝ :=
    (innerSL ℝ x).hasSum hy
  refine hix.unique (hiy.congr_fun fun α ↦ ?_)
  exact isParaSelfAdjoint_iff_real_inner_eq.mp
    (isParaSelfAdjoint_sliceProj (vKer α) (hvKer_slice α)) x y

theorem kerProj_apply_vKer {κKer : Type*} (vKer : κKer → H)
    (hvKer_slice : ∀ α, vKer α ∈ sliceCone H) (hKer : IsWeakAssocOrthonormal vKer)
    (α : κKer) :
    kerProj vKer hvKer_slice hKer (vKer α) = vKer α := by
  classical
  have hsum := hasSum_kerProj_apply vKer hvKer_slice hKer (vKer α)
  have hterm : (fun β : κKer ↦ sliceProj (vKer β) (hvKer_slice β) (vKer α)) =
      fun β : κKer ↦ if β = α then vKer α else 0 := by
    funext β
    rw [sliceProj_apply]
    split_ifs with hβα
    · subst hβα; rw [hKer.isOctOrthonormal.octInner_self β, octSMulRight_one]
    · rw [hKer.isOctOrthonormal.octInner_eq_zero hβα, octSMulRight_zero_right]
  rw [hterm] at hsum
  exact hsum.unique (hasSum_ite_eq α (vKer α))

theorem kerProj_apply_vKer_octSMulRight {κKer : Type*} (vKer : κKer → H)
    (hvKer_slice : ∀ α, vKer α ∈ sliceCone H) (hKer : IsWeakAssocOrthonormal vKer)
    (α : κKer) (p : DivisionOctonionReal) :
    kerProj vKer hvKer_slice hKer (vKer α ◃ p) = vKer α ◃ p := by
  classical
  have hsum := hasSum_kerProj_apply vKer hvKer_slice hKer (vKer α ◃ p)
  have hterm : (fun β : κKer ↦ sliceProj (vKer β) (hvKer_slice β) (vKer α ◃ p)) =
      fun β : κKer ↦ if β = α then vKer α ◃ p else 0 := by
    funext β
    rw [sliceProj_apply, hKer.octInner_octSMulRight_right]
    split_ifs with hβα
    · subst hβα; rw [hKer.isOctOrthonormal.octInner_self β, one_mul]
    · rw [hKer.isOctOrthonormal.octInner_eq_zero hβα, zero_mul, octSMulRight_zero_right]
  rw [hterm] at hsum
  exact hsum.unique (hasSum_ite_eq α (vKer α ◃ p))

theorem kerProj_regComp_self {κKer : Type*} (vKer : κKer → H)
    (hvKer_slice : ∀ α, vKer α ∈ sliceCone H) (hKer : IsWeakAssocOrthonormal vKer) :
    (kerProj vKer hvKer_slice hKer).regComp (kerProj vKer hvKer_slice hKer) =
      kerProj vKer hvKer_slice hKer := by
  refine ContinuousRightParaLinearMap.ext_reSubmodule fun u hu ↦ ?_
  rw [ContinuousRightParaLinearMap.regComp_apply_of_mem_reSubmodule _ _ hu]
  have hsum := hasSum_kerProj_apply vKer hvKer_slice hKer u
  have hP0 := (kerProj vKer hvKer_slice hKer).toContinuousLinearMap.hasSum hsum
  have hterm : (fun α : κKer ↦
      (kerProj vKer hvKer_slice hKer).toContinuousLinearMap (sliceProj (vKer α) (hvKer_slice α) u))
      = fun α : κKer ↦ sliceProj (vKer α) (hvKer_slice α) u := by
    funext α
    rw [ContinuousRightParaLinearMap.coe_toContinuousLinearMap_apply, sliceProj_apply,
      kerProj_apply_vKer_octSMulRight]
  rw [hterm] at hP0
  exact hP0.unique hsum

theorem kerProj_add_tsum_sliceProj {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (x : H) :
    kerProj vKer hvKer_slice hvKer_wao x +
      ∑' i : κPos, sliceProj (vPos i) (hvPos_slice i) x = x := by
  have hvPos_wao : IsWeakAssocOrthonormal vPos :=
    hbasis.isWeakAssocOrthonormal.comp Sum.inl Sum.inl_injective
  have h1 := hasSum_orth_sliceProj hvPos_wao hvPos_slice x
  obtain ⟨yPos, hyPos, _⟩ := h1
  have hyKer := hasSum_kerProj_apply vKer hvKer_slice hvKer_wao x
  have hsum_all := hbasis.hasSum_octInner x
  have hsplit : HasSum (fun z : κPos ⊕ κKer ↦
      Sum.elim (fun i ↦ sliceProj (vPos i) (hvPos_slice i) x)
        (fun α ↦ sliceProj (vKer α) (hvKer_slice α) x) z)
      (yPos + kerProj vKer hvKer_slice hvKer_wao x) :=
    hyPos.sum hyKer
  have hcomb : (fun z : κPos ⊕ κKer ↦
      Sum.elim (fun i ↦ sliceProj (vPos i) (hvPos_slice i) x)
        (fun α ↦ sliceProj (vKer α) (hvKer_slice α) x) z) =
      fun z ↦ Sum.elim vPos vKer z ◃ octInner (Sum.elim vPos vKer z) x := by
    funext z; cases z <;> simp [sliceProj_apply]
  rw [hcomb] at hsplit
  have heq := hsplit.unique hsum_all
  rw [hyPos.tsum_eq, add_comm]
  exact heq

theorem kerProj_regComp_sliceProj {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (i : κPos) :
    (kerProj vKer hvKer_slice hvKer_wao).regComp
        (sliceProj (vPos i) (hvPos_slice i)) = 0 := by
  refine ContinuousRightParaLinearMap.ext_reSubmodule fun u hu ↦ ?_
  rw [ContinuousRightParaLinearMap.regComp_apply_of_mem_reSubmodule _ _ hu,
    ContinuousRightParaLinearMap.zero_apply, sliceProj_apply]
  have hsum := hasSum_kerProj_apply vKer hvKer_slice hvKer_wao (vPos i ◃ octInner (vPos i) u)
  have hterm : (fun α : κKer ↦
      sliceProj (vKer α) (hvKer_slice α) (vPos i ◃ octInner (vPos i) u)) = 0 := by
    funext α
    have horth := hbasis.isWeakAssocOrthonormal.octInner_octSMulRight_right
      (Sum.inr α) (Sum.inl i) (octInner (vPos i) u)
    have h0 : octInner (Sum.elim vPos vKer (Sum.inr α)) (Sum.elim vPos vKer (Sum.inl i)) = 0 :=
      hbasis.isWeakAssocOrthonormal.isOctOrthonormal.octInner_eq_zero (by simp)
    rw [sliceProj_apply]
    change vKer α ◃ octInner (Sum.elim vPos vKer (Sum.inr α))
        (Sum.elim vPos vKer (Sum.inl i) ◃ octInner (vPos i) u) = 0
    rw [horth, h0, zero_mul, octSMulRight_zero_right]
  rw [hterm] at hsum
  exact hsum.unique hasSum_zero

theorem sliceProj_regComp_kerProj {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (i : κPos) :
    (sliceProj (vPos i) (hvPos_slice i)).regComp
      (kerProj vKer hvKer_slice hvKer_wao) = 0 := by
  apply ContinuousRightParaLinearMap.adjoint.injective
  rw [ContinuousRightParaLinearMap.adjoint_regComp, sliceProj_adjoint, kerProj_adjoint,
    map_zero]
  exact kerProj_regComp_sliceProj hvPos_slice hvKer_slice hbasis hvKer_wao i

end KernelProjection

/-! ### Subsection 11.2: Definition 11.1 (Right and Left Functional Calculi `Φ, Ψ`) -/

section FuncCalcDefs

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H] [CompleteSpace H]

private theorem inner_kerProj_sliceProj {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (i : κPos) (x y : H) :
    ⟪kerProj vKer hvKer_slice hvKer_wao x, sliceProj (vPos i) (hvPos_slice i) y⟫_ℝ = 0 := by
  have hsum := hasSum_kerProj_apply vKer hvKer_slice hvKer_wao x
  have hinner : HasSum
      (fun α : κKer ↦ ⟪sliceProj (vKer α) (hvKer_slice α) x,
        sliceProj (vPos i) (hvPos_slice i) y⟫_ℝ)
      ⟪kerProj vKer hvKer_slice hvKer_wao x, sliceProj (vPos i) (hvPos_slice i) y⟫_ℝ := by
    simpa [real_inner_comm] using (innerSL ℝ (sliceProj (vPos i) (hvPos_slice i) y)).hasSum hsum
  have h0 : (fun α : κKer ↦ ⟪sliceProj (vKer α) (hvKer_slice α) x,
      sliceProj (vPos i) (hvPos_slice i) y⟫_ℝ) = 0 := by
    funext α
    rw [sliceProj_apply, sliceProj_apply]
    have hne : (Sum.inr α : κPos ⊕ κKer) ≠ Sum.inl i := by simp
    simpa using real_inner_octSMulRight_eq_zero_of_isWeakAssocOrthonormal_fc
      hbasis.isWeakAssocOrthonormal hne (octInner (vKer α) x) (octInner (vPos i) y)
  rw [h0] at hinner
  exact hinner.unique hasSum_zero

private theorem hasSum_funcCalc_real_apply {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) {lam : κPos → ℝ}
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (g : spectralSet lam → ℝ) {C : ℝ} (hC : 0 ≤ C) (hg : ∀ q : spectralSet lam, |g q| ≤ C)
    (x : H) :
    ∃ y : H,
      HasSum (fun i : κPos ↦ g ⟨lam i, mem_spectralSet_apply lam i⟩ •
        sliceProj (vPos i) (hvPos_slice i) x) y ∧
      ‖g ⟨0, zero_mem_spectralSet lam⟩ • kerProj vKer hvKer_slice hvKer_wao x + y‖ ≤ C * ‖x‖ := by
  have hvPos_wao : IsWeakAssocOrthonormal vPos :=
    hbasis.isWeakAssocOrthonormal.comp Sum.inl Sum.inl_injective
  have hc : ∀ i : κPos, |g ⟨lam i, mem_spectralSet_apply lam i⟩| ≤ C :=
    fun i ↦ hg ⟨lam i, mem_spectralSet_apply lam i⟩
  obtain ⟨y, hy, _⟩ := hasSum_orth_sliceProj_mul hvPos_wao hvPos_slice
    (fun i ↦ g ⟨lam i, mem_spectralSet_apply lam i⟩) hC hc x
  have hsum_P0 :
      ⟪g ⟨0, zero_mem_spectralSet lam⟩ • kerProj vKer hvKer_slice hvKer_wao x, y⟫_ℝ = 0 := by
    have hinner : HasSum (fun i : κPos ↦
        ⟪g ⟨0, zero_mem_spectralSet lam⟩ • kerProj vKer hvKer_slice hvKer_wao x,
          g ⟨lam i, mem_spectralSet_apply lam i⟩ • sliceProj (vPos i) (hvPos_slice i) x⟫_ℝ)
        ⟪g ⟨0, zero_mem_spectralSet lam⟩ • kerProj vKer hvKer_slice hvKer_wao x, y⟫_ℝ :=
      (innerSL ℝ (g ⟨0, zero_mem_spectralSet lam⟩ •
        kerProj vKer hvKer_slice hvKer_wao x)).hasSum hy
    have h0 : (fun i : κPos ↦ ⟪g ⟨0, zero_mem_spectralSet lam⟩ •
        kerProj vKer hvKer_slice hvKer_wao x,
        g ⟨lam i, mem_spectralSet_apply lam i⟩ • sliceProj (vPos i) (hvPos_slice i) x⟫_ℝ) =
        fun _ ↦ 0 := by
      funext i
      rw [real_inner_smul_left, real_inner_smul_right,
        inner_kerProj_sliceProj hvPos_slice hvKer_slice hbasis hvKer_wao i x x, mul_zero, mul_zero]
    rw [h0] at hinner
    exact hinner.unique hasSum_zero
  have hnorm_sum_sq :
      ‖g ⟨0, zero_mem_spectralSet lam⟩ • kerProj vKer hvKer_slice hvKer_wao x + y‖ ^ 2 =
        ‖g ⟨0, zero_mem_spectralSet lam⟩ • kerProj vKer hvKer_slice hvKer_wao x‖ ^ 2 +
          ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, hsum_P0, mul_zero, add_zero]
  have hy_pair : Pairwise fun i j : κPos ↦
      ⟪g ⟨lam i, mem_spectralSet_apply lam i⟩ • sliceProj (vPos i) (hvPos_slice i) x,
        g ⟨lam j, mem_spectralSet_apply lam j⟩ • sliceProj (vPos j) (hvPos_slice j) x⟫_ℝ = 0 := by
    intro i j hij
    rw [real_inner_smul_left, real_inner_smul_right, sliceProj_apply, sliceProj_apply,
      real_inner_octSMulRight_eq_zero_of_isWeakAssocOrthonormal_fc hvPos_wao hij, mul_zero,
      mul_zero]
  have hy_sq := TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero hy_pair hy
  have hyKer := hasSum_kerProj_apply vKer hvKer_slice hvKer_wao x
  have hker_pair : Pairwise fun α β : κKer ↦
      ⟪sliceProj (vKer α) (hvKer_slice α) x, sliceProj (vKer β) (hvKer_slice β) x⟫_ℝ = 0 := by
    intro α β hαβ
    rw [sliceProj_apply, sliceProj_apply,
      real_inner_octSMulRight_eq_zero_of_isWeakAssocOrthonormal_fc hvKer_wao hαβ]
  have hker_sq := TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero hker_pair hyKer
  have hpars := hbasis.hasSum_norm_octInner_sq x
  have hpars_split : HasSum (fun z : κPos ⊕ κKer ↦ ‖octInner (Sum.elim vPos vKer z) x‖ ^ 2)
      ((∑' i : κPos, ‖octInner (vPos i) x‖ ^ 2) + (∑' α : κKer, ‖octInner (vKer α) x‖ ^ 2)) :=
    HasSum.sum (hvPos_wao.summable_norm_octInner_sq x).hasSum
      (hvKer_wao.summable_norm_octInner_sq x).hasSum
  have hpars_eq :
      (∑' i : κPos, ‖octInner (vPos i) x‖ ^ 2) + (∑' α : κKer, ‖octInner (vKer α) x‖ ^ 2) =
        ‖x‖ ^ 2 :=
    hpars_split.unique hpars
  have hker_norm_sq :
      ‖kerProj vKer hvKer_slice hvKer_wao x‖ ^ 2 = ∑' α : κKer, ‖octInner (vKer α) x‖ ^ 2 := by
    rw [← hker_sq.tsum_eq]
    refine tsum_congr fun α ↦ ?_
    rw [sliceProj_apply, norm_octSMulRight, hvKer_wao.isOctOrthonormal.norm_eq_one α, one_mul]
  have hy_norm_le : ‖y‖ ^ 2 ≤ C ^ 2 * ∑' i : κPos, ‖octInner (vPos i) x‖ ^ 2 := by
    calc ‖y‖ ^ 2
        = ∑' i : κPos, ‖g ⟨lam i, mem_spectralSet_apply lam i⟩ •
            sliceProj (vPos i) (hvPos_slice i) x‖ ^ 2 := hy_sq.tsum_eq.symm
      _ ≤ ∑' i : κPos, C ^ 2 * ‖octInner (vPos i) x‖ ^ 2 := by
          refine hy_sq.summable.tsum_le_tsum (fun i ↦ ?_)
            ((hvPos_wao.summable_norm_octInner_sq x).mul_left (C ^ 2))
          rw [norm_smul, Real.norm_eq_abs, sliceProj_apply, norm_octSMulRight,
            hvPos_wao.isOctOrthonormal.norm_eq_one i, one_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right
            (sq_le_sq' (by linarith [abs_nonneg (g ⟨lam i, mem_spectralSet_apply lam i⟩), hc i])
              (hc i)) (sq_nonneg _)
      _ = C ^ 2 * ∑' i : κPos, ‖octInner (vPos i) x‖ ^ 2 :=
          (hvPos_wao.summable_norm_octInner_sq x).tsum_const_smul (C ^ 2)
  have hker_le :
      ‖g ⟨0, zero_mem_spectralSet lam⟩ • kerProj vKer hvKer_slice hvKer_wao x‖ ^ 2 ≤
        C ^ 2 * ∑' α : κKer, ‖octInner (vKer α) x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, hker_norm_sq]
    have hg0 := hg ⟨0, zero_mem_spectralSet lam⟩
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq' (by linarith [abs_nonneg (g ⟨0, zero_mem_spectralSet lam⟩), hg0]) hg0)
      (tsum_nonneg fun _ ↦ sq_nonneg _)
  have hsq_le :
      ‖g ⟨0, zero_mem_spectralSet lam⟩ • kerProj vKer hvKer_slice hvKer_wao x + y‖ ^ 2 ≤
        (C * ‖x‖) ^ 2 := by
    calc ‖g ⟨0, zero_mem_spectralSet lam⟩ • kerProj vKer hvKer_slice hvKer_wao x + y‖ ^ 2
        = ‖g ⟨0, zero_mem_spectralSet lam⟩ • kerProj vKer hvKer_slice hvKer_wao x‖ ^ 2 +
            ‖y‖ ^ 2 := hnorm_sum_sq
      _ ≤ C ^ 2 * ∑' α : κKer, ‖octInner (vKer α) x‖ ^ 2 +
            C ^ 2 * ∑' i : κPos, ‖octInner (vPos i) x‖ ^ 2 := add_le_add hker_le hy_norm_le
      _ = C ^ 2 * ((∑' i : κPos, ‖octInner (vPos i) x‖ ^ 2) +
            (∑' α : κKer, ‖octInner (vKer α) x‖ ^ 2)) := by ring
      _ = C ^ 2 * ‖x‖ ^ 2 := by rw [hpars_eq]
      _ = (C * ‖x‖) ^ 2 := by ring
  exact ⟨y, hy, (abs_le_of_sq_le_sq' hsq_le (mul_nonneg hC (norm_nonneg x))).2⟩

private noncomputable def funcCalcRealCLM {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (f : BoundedOctFun (spectralSet lam)) : H →L[ℝ] H :=
  let g : spectralSet lam → ℝ := fun q ↦ octRe (f q)
  have hg : ∀ q : spectralSet lam, |g q| ≤ ‖f‖ := fun q ↦
    (Real.norm_eq_abs _).symm.trans_le ((norm_octRe_le _).trans (BoundedOctFun.norm_apply_le f q))
  have hvPos_wao : IsWeakAssocOrthonormal vPos :=
    hbasis.isWeakAssocOrthonormal.comp Sum.inl Sum.inl_injective
  LinearMap.mkContinuous
    { toFun x := g ⟨0, zero_mem_spectralSet lam⟩ • kerProj vKer hvKer_slice hvKer_wao x +
        ∑' i : κPos, g ⟨lam i, mem_spectralSet_apply lam i⟩ • sliceProj (vPos i) (hvPos_slice i) x
      map_add' x₁ x₂ := by
        have hs₁ := summable_orth_sliceProj_mul hvPos_wao hvPos_slice
          (fun i ↦ g ⟨lam i, mem_spectralSet_apply lam i⟩) (norm_nonneg f)
          (fun i ↦ hg _) x₁
        have hs₂ := summable_orth_sliceProj_mul hvPos_wao hvPos_slice
          (fun i ↦ g ⟨lam i, mem_spectralSet_apply lam i⟩) (norm_nonneg f)
          (fun i ↦ hg _) x₂
        rw [map_add, smul_add]
        have hadd :
            (∑' i : κPos, g ⟨lam i, mem_spectralSet_apply lam i⟩ •
              sliceProj (vPos i) (hvPos_slice i) (x₁ + x₂)) =
            (∑' i : κPos, g ⟨lam i, mem_spectralSet_apply lam i⟩ •
              sliceProj (vPos i) (hvPos_slice i) x₁) +
            (∑' i : κPos, g ⟨lam i, mem_spectralSet_apply lam i⟩ •
              sliceProj (vPos i) (hvPos_slice i) x₂) := by
          simpa only [map_add, smul_add] using hs₁.tsum_add hs₂
        rw [hadd]
        abel
      map_smul' r x := by
        have hs := summable_orth_sliceProj_mul hvPos_wao hvPos_slice
          (fun i ↦ g ⟨lam i, mem_spectralSet_apply lam i⟩) (norm_nonneg f)
          (fun i ↦ hg _) x
        rw [RingHom.id_apply, map_smul, smul_comm _ r, smul_add]
        congr 1
        have hsm :
            (∑' i : κPos, g ⟨lam i, mem_spectralSet_apply lam i⟩ •
              sliceProj (vPos i) (hvPos_slice i) (r • x)) =
            r • ∑' i : κPos, g ⟨lam i, mem_spectralSet_apply lam i⟩ •
              sliceProj (vPos i) (hvPos_slice i) x := by
          have hs_map := ((r • ContinuousLinearMap.id ℝ H).map_tsum hs).symm
          simpa only [map_smul, smul_comm _ r, smul_apply, ContinuousLinearMap.id_apply] using
            hs_map
        exact hsm }
    ‖f‖
    fun x ↦ by
      obtain ⟨y, hy, _⟩ :=
        hasSum_funcCalc_real_apply hvPos_slice hvKer_slice hbasis hvKer_wao g
          (norm_nonneg f) hg x
      change ‖g ⟨0, zero_mem_spectralSet lam⟩ • kerProj vKer hvKer_slice hvKer_wao x +
        ∑' i : κPos, g ⟨lam i, mem_spectralSet_apply lam i⟩ •
          sliceProj (vPos i) (hvPos_slice i) x‖ ≤ ‖f‖ * ‖x‖
      rwa [hy.tsum_eq]

private theorem funcCalcRealCLM_apply {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (f : BoundedOctFun (spectralSet lam)) (x : H) :
    funcCalcRealCLM hvPos_slice lam hvKer_slice hbasis hvKer_wao f x =
      octRe (f ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao x +
        ∑' i : κPos, octRe (f ⟨lam i, mem_spectralSet_apply lam i⟩) •
          sliceProj (vPos i) (hvPos_slice i) x :=
  rfl

private theorem isRightParaLinear_funcCalcRealCLM {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (f : BoundedOctFun (spectralSet lam)) :
    IsRightParaLinear
      (funcCalcRealCLM hvPos_slice lam hvKer_slice hbasis hvKer_wao f).toLinearMap := by
  rw [isRightParaLinear_iff]
  intro p x
  let c0 : ℝ := octRe (f ⟨0, zero_mem_spectralSet lam⟩)
  let ci : κPos → ℝ := fun i ↦ octRe (f ⟨lam i, mem_spectralSet_apply lam i⟩)
  let P0 : ContinuousRightParaLinearMap H H := kerProj vKer hvKer_slice hvKer_wao
  let Pi : κPos → ContinuousRightParaLinearMap H H := fun i ↦ sliceProj (vPos i) (hvPos_slice i)
  have hg : ∀ q : spectralSet lam, |octRe (f q)| ≤ ‖f‖ := fun q ↦
    (Real.norm_eq_abs _).symm.trans_le ((norm_octRe_le _).trans (BoundedOctFun.norm_apply_le f q))
  obtain ⟨y1, hy1, _⟩ :=
    hasSum_funcCalc_real_apply hvPos_slice hvKer_slice hbasis hvKer_wao
      (fun q ↦ octRe (f q)) (norm_nonneg f) hg x
  obtain ⟨y2, hy2, _⟩ :=
    hasSum_funcCalc_real_apply hvPos_slice hvKer_slice hbasis hvKer_wao
      (fun q ↦ octRe (f q)) (norm_nonneg f) hg (x ◃ p)
  have hL1 : funcCalcRealCLM hvPos_slice lam hvKer_slice hbasis hvKer_wao f x = c0 • P0 x + y1 := by
    rw [funcCalcRealCLM_apply, hy1.tsum_eq]
  have hL2 : funcCalcRealCLM hvPos_slice lam hvKer_slice hbasis hvKer_wao f (x ◃ p) =
      c0 • P0 (x ◃ p) + y2 := by
    rw [funcCalcRealCLM_apply, hy2.tsum_eq]
  have hy1p : HasSum (fun i : κPos ↦ ci i • (Pi i x ◃ p)) (y1 ◃ p) := by
    simpa only [octSMulRightCLM_apply, map_smul] using (octSMulRightCLM p).hasSum hy1
  have hdiff : HasSum
      (fun i : κPos ↦ ci i • secondRightAssoc p (Pi i).toContinuousLinearMap.toLinearMap x)
      (y1 ◃ p - y2) := by
    have hs := hy1p.sub hy2
    refine hs.congr_fun fun i ↦ ?_
    simp only [ci, Pi, secondRightAssoc_def, ContinuousLinearMap.coe_coe,
      ContinuousRightParaLinearMap.coe_toContinuousLinearMap_apply, ← smul_sub]
  have hre_y : reProj (y1 ◃ p - y2) = 0 := by
    have hre := (reProjCLM (H := H)).hasSum hdiff
    have h0 : (fun i : κPos ↦
        reProjCLM (ci i • secondRightAssoc p (Pi i).toContinuousLinearMap.toLinearMap x)) =
        fun _ ↦ 0 := by
      funext i
      rw [reProjCLM_apply, map_smul]
      have hsec : reProj (secondRightAssoc p (Pi i).toContinuousLinearMap.toLinearMap x) = 0 := by
        simp
      rw [hsec, smul_zero]
    rw [h0] at hre
    simpa only [reProjCLM_apply] using hre.unique hasSum_zero
  have hre0 : reProj (c0 • secondRightAssoc p P0.toContinuousLinearMap.toLinearMap x) = 0 := by
    rw [map_smul]
    have hsec : reProj (secondRightAssoc p P0.toContinuousLinearMap.toLinearMap x) = 0 := by
      simp
    rw [hsec, smul_zero]
  rw [secondRightAssoc_def, ContinuousLinearMap.coe_coe, hL1, hL2, octSMulRight_add_left,
    octSMulRight_smul_left]
  have hsplit : (c0 • (P0 x ◃ p) + y1 ◃ p) - (c0 • P0 (x ◃ p) + y2) =
      c0 • secondRightAssoc p P0.toContinuousLinearMap.toLinearMap x + (y1 ◃ p - y2) := by
    rw [secondRightAssoc_def, ContinuousLinearMap.coe_coe, smul_sub]
    change (c0 • (P0 x ◃ p) + y1 ◃ p) - (c0 • P0 (x ◃ p) + y2) =
      (c0 • (P0 x ◃ p) - c0 • P0 (x ◃ p)) + (y1 ◃ p - y2)
    abel_nf
  rw [hsplit, map_add, hre0, hre_y, add_zero]

private noncomputable def funcCalcRealOp {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (f : BoundedOctFun (spectralSet lam)) : ContinuousRightParaLinearMap H H where
  toContinuousLinearMap := funcCalcRealCLM hvPos_slice lam hvKer_slice hbasis hvKer_wao f
  paraLinear' := isRightParaLinear_funcCalcRealCLM hvPos_slice lam hvKer_slice hbasis hvKer_wao f

private theorem funcCalcRealOp_apply {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (f : BoundedOctFun (spectralSet lam)) (x : H) :
    funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao f x =
      octRe (f ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao x +
        ∑' i : κPos, octRe (f ⟨lam i, mem_spectralSet_apply lam i⟩) •
          sliceProj (vPos i) (hvPos_slice i) x :=
  rfl

private theorem hasSum_funcCalcRealOp {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (f : BoundedOctFun (spectralSet lam)) (x : H) :
    HasSum (fun i : κPos ↦ octRe (f ⟨lam i, mem_spectralSet_apply lam i⟩) •
      sliceProj (vPos i) (hvPos_slice i) x)
      (funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao f x -
        octRe (f ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao x) := by
  have hvPos_wao : IsWeakAssocOrthonormal vPos :=
    hbasis.isWeakAssocOrthonormal.comp Sum.inl Sum.inl_injective
  have hg : ∀ q : spectralSet lam, |octRe (f q)| ≤ ‖f‖ := fun q ↦
    (Real.norm_eq_abs _).symm.trans_le ((norm_octRe_le _).trans (BoundedOctFun.norm_apply_le f q))
  have hs := summable_orth_sliceProj_mul hvPos_wao hvPos_slice
    (fun i ↦ octRe (f ⟨lam i, mem_spectralSet_apply lam i⟩)) (norm_nonneg f)
    (fun i ↦ hg _) x
  rw [funcCalcRealOp_apply, add_sub_cancel_left]
  exact hs.hasSum

private theorem norm_funcCalcRealOp_le {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (f : BoundedOctFun (spectralSet lam)) :
    ‖funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao f‖ ≤ ‖f‖ :=
  (funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao f).opNorm_le_bound
    (norm_nonneg f) fun x ↦ by
      have hg : ∀ q : spectralSet lam, |octRe (f q)| ≤ ‖f‖ := fun q ↦
        (Real.norm_eq_abs _).symm.trans_le
          ((norm_octRe_le _).trans (BoundedOctFun.norm_apply_le f q))
      obtain ⟨y, hy, hle⟩ :=
        hasSum_funcCalc_real_apply hvPos_slice hvKer_slice hbasis hvKer_wao
          (fun q ↦ octRe (f q)) (norm_nonneg f) hg x
      rw [funcCalcRealOp_apply, hy.tsum_eq]
      exact hle

private theorem funcCalcRealOp_add {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (f g : BoundedOctFun (spectralSet lam)) :
    funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao (f + g) =
      funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao f +
        funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao g := by
  ext x
  have h1 := hasSum_funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao f x
  have h2 := hasSum_funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao g x
  have h12 := hasSum_funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao (f + g) x
  have heq := (h1.add h2).unique (h12.congr_fun fun i ↦ by
    rw [lp.coeFn_add, Pi.add_apply, map_add, add_smul])
  rw [ContinuousRightParaLinearMap.add_apply]
  have h0 : octRe ((f + g) ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao x =
      octRe (f ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao x +
        octRe (g ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao x := by
    rw [lp.coeFn_add, Pi.add_apply, map_add, add_smul]
  rw [h0] at heq
  have heq' :
      funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao (f + g) x -
        (octRe (f ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao x +
          octRe (g ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao x) =
      (funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao f x -
          octRe (f ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao x) +
        (funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao g x -
          octRe (g ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao x) :=
    heq.symm
  have heq'' := eq_add_of_sub_eq heq'
  rw [heq'']
  abel

private theorem funcCalcRealOp_smul {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (r : ℝ) (f : BoundedOctFun (spectralSet lam)) :
    funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao (r • f) =
      r • funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao f := by
  ext x
  have h1 := hasSum_funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao f x
  have h1r := hasSum_funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao (r • f) x
  have heq := ((r • ContinuousLinearMap.id ℝ H).hasSum h1).unique (h1r.congr_fun fun i ↦ by
    simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, smul_eq_mul, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul, mul_comm])
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_sub] at heq
  rw [ContinuousRightParaLinearMap.smul_apply]
  have h0 : octRe ((r • f) ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao x =
      r • (octRe (f ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao x) := by
    rw [lp.coeFn_smul, Pi.smul_apply, map_smul, smul_eq_mul, smul_smul]
  rw [h0] at heq
  have heq' :
      funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao (r • f) x -
        r • (octRe (f ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao x) =
      r • funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao f x -
        r • (octRe (f ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao x) :=
    heq.symm
  exact sub_left_inj.mp heq'

/-- Definition 11.1 (`251103Oselfadjoint.tex:1969-1975`, `\label{def:functional_calculi}`):
the right functional calculus
`Φ : BoundedOctFun (spectralSet lam) →ₗ[ℝ] ContinuousRightParaLinearMap H H`
defined via `Φ(f) = ∑_{k=0}^7 Φ(f_{(k)}) ◃ e_k`, agreeing strongly with
`P_0 ◃ f(0) + ∑' i, P_{vPos i} ◃ f(λ_i)`. -/
noncomputable def rightFuncCalc {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective) :
    BoundedOctFun (spectralSet lam) →ₗ[ℝ] ContinuousRightParaLinearMap H H where
  toFun f := ∑ k : Fin 8,
    funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao (BoundedOctFun.coord f k) ◃
      octBasis k
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoord : BoundedOctFun.coord (f + g) k =
        BoundedOctFun.coord f k + BoundedOctFun.coord g k := by
      refine lp.ext (funext fun q ↦ ?_)
      rw [lp.coeFn_add, Pi.add_apply, BoundedOctFun.coe_coord, BoundedOctFun.coe_coord,
        BoundedOctFun.coe_coord, lp.coeFn_add, Pi.add_apply, add_mul, map_add, add_smul]
    rw [hcoord, funcCalcRealOp_add, octSMulRight_add_left]
  map_smul' r f := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoord : BoundedOctFun.coord (r • f) k = r • BoundedOctFun.coord f k := by
      refine lp.ext (funext fun q ↦ ?_)
      rw [lp.coeFn_smul, Pi.smul_apply, BoundedOctFun.coe_coord, BoundedOctFun.coe_coord,
        lp.coeFn_smul, Pi.smul_apply, smul_mul_assoc, map_smul, smul_eq_mul, smul_smul]
    rw [hcoord, funcCalcRealOp_smul, octSMulRight_smul_left]

/-- Definition 11.1 (`251103Oselfadjoint.tex:1977-1981`, `\label{def:functional_calculi}`):
the left functional calculus
`Ψ : BoundedOctFun (spectralSet lam) →ₗ[ℝ] ContinuousRightParaLinearMap H H`
defined via `Ψ(f) = ∑_{k=0}^7 e_k ▹ Ψ(f_{(k)})`, agreeing strongly with
`f(0) ▹ P_0 + ∑' i, f(λ_i) ▹ P_{vPos i}`. -/
noncomputable def leftFuncCalc {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective) :
    BoundedOctFun (spectralSet lam) →ₗ[ℝ] ContinuousRightParaLinearMap H H where
  toFun f := ∑ k : Fin 8,
    octBasis k ▹
      funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao (BoundedOctFun.coord f k)
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoord : BoundedOctFun.coord (f + g) k =
        BoundedOctFun.coord f k + BoundedOctFun.coord g k := by
      refine lp.ext (funext fun q ↦ ?_)
      rw [lp.coeFn_add, Pi.add_apply, BoundedOctFun.coe_coord, BoundedOctFun.coe_coord,
        BoundedOctFun.coe_coord, lp.coeFn_add, Pi.add_apply, add_mul, map_add, add_smul]
    rw [hcoord, funcCalcRealOp_add, octSMulLeft_add_right]
  map_smul' r f := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoord : BoundedOctFun.coord (r • f) k = r • BoundedOctFun.coord f k := by
      refine lp.ext (funext fun q ↦ ?_)
      rw [lp.coeFn_smul, Pi.smul_apply, BoundedOctFun.coe_coord, BoundedOctFun.coe_coord,
        lp.coeFn_smul, Pi.smul_apply, smul_mul_assoc, map_smul, smul_eq_mul, smul_smul]
    rw [hcoord, funcCalcRealOp_smul, octSMulLeft_smul_right]

private theorem funcCalcRealOp_eq_of_mem_reSubmodule {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    {f : BoundedOctFun (spectralSet lam)}
    (hf : f ∈ reSubmodule (BoundedOctFun (spectralSet lam))) :
    rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f =
      funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao f ∧
    leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f =
      funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao f := by
  have hcoord0 : BoundedOctFun.coord f 0 = f := by
    refine lp.ext (funext fun q ↦ ?_)
    rw [BoundedOctFun.coe_coord, octBasis_zero, star_one, mul_one,
      ← BoundedOctFun.apply_eq_octRe_smul_one_of_mem_reSubmodule hf q]
  have hcoord_succ : ∀ j : Fin 7, BoundedOctFun.coord f j.succ = 0 := fun j ↦ by
    refine lp.ext (funext fun q ↦ ?_)
    have h0 : (0 : BoundedOctFun (spectralSet lam)) q = 0 := by simp
    rw [h0, BoundedOctFun.coe_coord, BoundedOctFun.apply_eq_octRe_smul_one_of_mem_reSubmodule hf q,
      smul_mul_assoc, one_mul, map_smul, octRe_star, octRe_octBasis_succ, smul_zero, zero_smul]
  have hreal0 : funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao 0 = 0 := by
    ext x
    simp [funcCalcRealOp_apply]
  change (∑ k : Fin 8, funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao
      (BoundedOctFun.coord f k) ◃ octBasis k) = _ ∧
    (∑ k : Fin 8, octBasis k ▹ funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao
      (BoundedOctFun.coord f k)) = _
  constructor
  · rw [Fin.sum_univ_succ, hcoord0, octBasis_zero, octSMulRight_one]
    simp only [hcoord_succ, hreal0, octSMulRight_zero_left, Finset.sum_const_zero, add_zero]
  · rw [Fin.sum_univ_succ, hcoord0, octBasis_zero, octSMulLeft_one]
    simp only [hcoord_succ, hreal0, octSMulLeft_zero_right, Finset.sum_const_zero, add_zero]

private theorem hasSum_secondRightAssoc_coord {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (f : BoundedOctFun (spectralSet lam)) (k : Fin 8) (x : H) :
    HasSum
      (fun i : κPos ↦ octRe (f ⟨lam i, mem_spectralSet_apply lam i⟩ * star (octBasis k)) •
        secondRightAssoc (octBasis k)
          (sliceProj (vPos i) (hvPos_slice i)).toContinuousLinearMap.toLinearMap x)
      (secondRightAssoc (octBasis k)
          (funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao
            (BoundedOctFun.coord f k)).toContinuousLinearMap.toLinearMap x -
        octRe (f ⟨0, zero_mem_spectralSet lam⟩ * star (octBasis k)) •
          secondRightAssoc (octBasis k)
            (kerProj vKer hvKer_slice hvKer_wao).toContinuousLinearMap.toLinearMap x) := by
  have h1 := (octSMulRightCLM (octBasis k)).hasSum
    (hasSum_funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao
      (BoundedOctFun.coord f k) x)
  have h2 := hasSum_funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao
    (BoundedOctFun.coord f k) (x ◃ octBasis k)
  refine ((h1.sub h2).congr_fun fun i ↦ ?_).trans_eq ?_
  · simp only [octSMulRightCLM_apply, BoundedOctFun.coe_coord, octRe_smul_one,
      secondRightAssoc_def, ContinuousLinearMap.coe_coe,
      ContinuousRightParaLinearMap.coe_toContinuousLinearMap_apply]
    rw [octSMulRight_smul_left, smul_sub]
  · simp only [octSMulRightCLM_apply, BoundedOctFun.coe_coord, octRe_smul_one,
      secondRightAssoc_def, ContinuousLinearMap.coe_coe,
      ContinuousRightParaLinearMap.coe_toContinuousLinearMap_apply]
    rw [octSMulRight_sub_left, octSMulRight_smul_left, smul_sub]
    abel_nf

/-- Strong pointwise series representation of the right functional calculus
`Φ(f)(x) = (P_0 ◃ f(0)) x + ∑' i, (P_{vPos i} ◃ f(λ_i)) x` (`251103Oselfadjoint.tex:1972`). -/
theorem hasSum_rightFuncCalc {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (f : BoundedOctFun (spectralSet lam)) (x : H) :
    HasSum
      (fun i : κPos ↦
        (sliceProj (vPos i) (hvPos_slice i) ◃ f ⟨lam i, mem_spectralSet_apply lam i⟩) x)
      (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f x -
        (kerProj vKer hvKer_slice hvKer_wao ◃ f ⟨0, zero_mem_spectralSet lam⟩) x) := by
  have hsum_k : ∀ k : Fin 8, HasSum
      (fun i : κPos ↦
        ((octRe (f ⟨lam i, mem_spectralSet_apply lam i⟩ * star (octBasis k)) •
          sliceProj (vPos i) (hvPos_slice i)) ◃ octBasis k) x)
      ((funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao (BoundedOctFun.coord f k) ◃
          octBasis k) x -
        ((octRe (f ⟨0, zero_mem_spectralSet lam⟩ * star (octBasis k)) •
          kerProj vKer hvKer_slice hvKer_wao) ◃ octBasis k) x) := by
    intro k
    have hpart1 : HasSum
        (fun i : κPos ↦ octRe (f ⟨lam i, mem_spectralSet_apply lam i⟩ * star (octBasis k)) •
          sliceProj (vPos i) (hvPos_slice i) (octBasis k ▹ x))
        (funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao
            (BoundedOctFun.coord f k) (octBasis k ▹ x) -
          octRe (f ⟨0, zero_mem_spectralSet lam⟩ * star (octBasis k)) •
            kerProj vKer hvKer_slice hvKer_wao (octBasis k ▹ x)) := by
      simpa only [BoundedOctFun.coe_coord, octRe_smul_one] using
        hasSum_funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao
          (BoundedOctFun.coord f k) (octBasis k ▹ x)
    have hpart2 := hasSum_secondRightAssoc_coord hvPos_slice lam hvKer_slice hbasis hvKer_wao f k x
    refine ((hpart1.sub hpart2).congr_fun fun i ↦ ?_).trans_eq ?_
    · dsimp only
      rw [ContinuousRightParaLinearMap.octSMulRight_apply,
        ContinuousRightParaLinearMap.smul_apply,
        ContinuousRightParaLinearMap.toContinuousLinearMap_smul,
        ContinuousLinearMap.toLinearMap_smul, secondRightAssoc_smul_map]
    · rw [ContinuousRightParaLinearMap.octSMulRight_apply,
        ContinuousRightParaLinearMap.octSMulRight_apply,
        ContinuousRightParaLinearMap.smul_apply,
        ContinuousRightParaLinearMap.toContinuousLinearMap_smul,
        ContinuousLinearMap.toLinearMap_smul, secondRightAssoc_smul_map]
      abel_nf
  have hsum_fin := hasSum_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin 8))) ↦ hsum_k k
  have h_rhs :
      (∑ k : Fin 8,
        ((funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao
            (BoundedOctFun.coord f k) ◃ octBasis k) x -
          ((octRe (f ⟨0, zero_mem_spectralSet lam⟩ * star (octBasis k)) •
            kerProj vKer hvKer_slice hvKer_wao) ◃ octBasis k) x)) =
      rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f x -
        (kerProj vKer hvKer_slice hvKer_wao ◃ f ⟨0, zero_mem_spectralSet lam⟩) x := by
    rw [Finset.sum_sub_distrib]
    congr 1
    let ev : ContinuousRightParaLinearMap H H →+ H :=
      { toFun S := S x, map_zero' := rfl, map_add' _ _ := rfl }
    have hsm : (kerProj vKer hvKer_slice hvKer_wao ◃ f ⟨0, zero_mem_spectralSet lam⟩) =
        ∑ k : Fin 8, (octRe (f ⟨0, zero_mem_spectralSet lam⟩ * star (octBasis k)) •
          kerProj vKer hvKer_slice hvKer_wao) ◃ octBasis k := by
      conv_lhs => rw [oct_eq_sum_octBasis (f ⟨0, zero_mem_spectralSet lam⟩), map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [octSMulRight_smul_right, octSMulRight_smul_left]
    have hsum_ev : ev (kerProj vKer hvKer_slice hvKer_wao ◃ f ⟨0, zero_mem_spectralSet lam⟩) =
        ∑ k : Fin 8, ev ((octRe (f ⟨0, zero_mem_spectralSet lam⟩ * star (octBasis k)) •
          kerProj vKer hvKer_slice hvKer_wao) ◃ octBasis k) := by
      rw [hsm, map_sum]
    exact hsum_ev.symm
  rw [← h_rhs]
  refine hsum_fin.congr_fun fun i ↦ ?_
  dsimp only
  let ev : ContinuousRightParaLinearMap H H →+ H :=
    { toFun S := S x, map_zero' := rfl, map_add' _ _ := rfl }
  have hsm : (sliceProj (vPos i) (hvPos_slice i) ◃ f ⟨lam i, mem_spectralSet_apply lam i⟩) =
      ∑ k : Fin 8, (octRe (f ⟨lam i, mem_spectralSet_apply lam i⟩ * star (octBasis k)) •
        sliceProj (vPos i) (hvPos_slice i)) ◃ octBasis k := by
    conv_lhs => rw [oct_eq_sum_octBasis (f ⟨lam i, mem_spectralSet_apply lam i⟩), map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [octSMulRight_smul_right, octSMulRight_smul_left]
  have hsum_ev :
      ev (sliceProj (vPos i) (hvPos_slice i) ◃ f ⟨lam i, mem_spectralSet_apply lam i⟩) =
      ∑ k : Fin 8, ev ((octRe (f ⟨lam i, mem_spectralSet_apply lam i⟩ * star (octBasis k)) •
        sliceProj (vPos i) (hvPos_slice i)) ◃ octBasis k) := by
    rw [hsm, map_sum]
  exact hsum_ev

/-- Strong pointwise series representation of the left functional calculus
`Ψ(f)(x) = (f(0) ▹ P_0) x + ∑' i, (f(λ_i) ▹ P_{vPos i}) x` (`251103Oselfadjoint.tex:1980`). -/
theorem hasSum_leftFuncCalc {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (f : BoundedOctFun (spectralSet lam)) (x : H) :
    HasSum
      (fun i : κPos ↦
        (f ⟨lam i, mem_spectralSet_apply lam i⟩ ▹ sliceProj (vPos i) (hvPos_slice i)) x)
      (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f x -
        (f ⟨0, zero_mem_spectralSet lam⟩ ▹ kerProj vKer hvKer_slice hvKer_wao) x) := by
  have hsum_k : ∀ k : Fin 8, HasSum
      (fun i : κPos ↦
        (octBasis k ▹ (octRe (f ⟨lam i, mem_spectralSet_apply lam i⟩ * star (octBasis k)) •
          sliceProj (vPos i) (hvPos_slice i))) x)
      ((octBasis k ▹ funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao
          (BoundedOctFun.coord f k)) x -
        (octBasis k ▹ (octRe (f ⟨0, zero_mem_spectralSet lam⟩ * star (octBasis k)) •
          kerProj vKer hvKer_slice hvKer_wao)) x) := by
    intro k
    have hpart1 : HasSum
        (fun i : κPos ↦ octRe (f ⟨lam i, mem_spectralSet_apply lam i⟩ * star (octBasis k)) •
          sliceProj (vPos i) (hvPos_slice i) x)
        (funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao (BoundedOctFun.coord f k) x -
          octRe (f ⟨0, zero_mem_spectralSet lam⟩ * star (octBasis k)) •
            kerProj vKer hvKer_slice hvKer_wao x) := by
      simpa only [BoundedOctFun.coe_coord, octRe_smul_one] using
        hasSum_funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao
          (BoundedOctFun.coord f k) x
    have hpart1_L := (octSMulLeftCLM (octBasis k)).hasSum hpart1
    have hpart2 := hasSum_secondRightAssoc_coord hvPos_slice lam hvKer_slice hbasis hvKer_wao f k x
    refine ((hpart1_L.add hpart2).congr_fun fun i ↦ ?_).trans_eq ?_
    · dsimp only
      rw [ContinuousRightParaLinearMap.octSMulLeft_apply,
        ContinuousRightParaLinearMap.smul_apply,
        ContinuousRightParaLinearMap.toContinuousLinearMap_smul,
        ContinuousLinearMap.toLinearMap_smul, secondRightAssoc_smul_map, octSMulLeftCLM_apply,
        octSMulLeft_smul_right]
    · rw [ContinuousRightParaLinearMap.octSMulLeft_apply,
        ContinuousRightParaLinearMap.octSMulLeft_apply,
        ContinuousRightParaLinearMap.smul_apply,
        ContinuousRightParaLinearMap.toContinuousLinearMap_smul,
        ContinuousLinearMap.toLinearMap_smul, secondRightAssoc_smul_map, octSMulLeftCLM_apply,
        octSMulLeft_sub_right, octSMulLeft_smul_right]
      abel_nf
  have hsum_fin := hasSum_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin 8))) ↦ hsum_k k
  have h_rhs :
      (∑ k : Fin 8,
        ((octBasis k ▹ funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao
            (BoundedOctFun.coord f k)) x -
          (octBasis k ▹ (octRe (f ⟨0, zero_mem_spectralSet lam⟩ * star (octBasis k)) •
            kerProj vKer hvKer_slice hvKer_wao)) x)) =
      leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f x -
        (f ⟨0, zero_mem_spectralSet lam⟩ ▹ kerProj vKer hvKer_slice hvKer_wao) x := by
    rw [Finset.sum_sub_distrib]
    congr 1
    let ev : ContinuousRightParaLinearMap H H →+ H :=
      { toFun S := S x, map_zero' := rfl, map_add' _ _ := rfl }
    have hsm : (f ⟨0, zero_mem_spectralSet lam⟩ ▹ kerProj vKer hvKer_slice hvKer_wao) =
        ∑ k : Fin 8, octBasis k ▹
          (octRe (f ⟨0, zero_mem_spectralSet lam⟩ * star (octBasis k)) •
            kerProj vKer hvKer_slice hvKer_wao) := by
      conv_lhs => rw [oct_eq_sum_octBasis (f ⟨0, zero_mem_spectralSet lam⟩)]
      rw [Finset.sum_congr rfl fun k _ ↦ rfl]
      change (LinearMap.flip LeftOctModule.octSMulLeft (kerProj vKer hvKer_slice hvKer_wao))
          (∑ k : Fin 8, octRe (f ⟨0, zero_mem_spectralSet lam⟩ * star (octBasis k)) • octBasis k) =
        _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (octRe (f ⟨0, zero_mem_spectralSet lam⟩ * star (octBasis k)) • octBasis k) ▹
          kerProj vKer hvKer_slice hvKer_wao =
        octBasis k ▹ (octRe (f ⟨0, zero_mem_spectralSet lam⟩ * star (octBasis k)) •
          kerProj vKer hvKer_slice hvKer_wao)
      rw [octSMulLeft_smul_left, octSMulLeft_smul_right]
    have hsum_ev : ev (f ⟨0, zero_mem_spectralSet lam⟩ ▹ kerProj vKer hvKer_slice hvKer_wao) =
        ∑ k : Fin 8, ev (octBasis k ▹
          (octRe (f ⟨0, zero_mem_spectralSet lam⟩ * star (octBasis k)) •
            kerProj vKer hvKer_slice hvKer_wao)) := by
      rw [hsm, map_sum]
    exact hsum_ev.symm
  rw [← h_rhs]
  refine hsum_fin.congr_fun fun i ↦ ?_
  dsimp only
  let ev : ContinuousRightParaLinearMap H H →+ H :=
    { toFun S := S x, map_zero' := rfl, map_add' _ _ := rfl }
  have hsm : (f ⟨lam i, mem_spectralSet_apply lam i⟩ ▹ sliceProj (vPos i) (hvPos_slice i)) =
      ∑ k : Fin 8, octBasis k ▹
        (octRe (f ⟨lam i, mem_spectralSet_apply lam i⟩ * star (octBasis k)) •
          sliceProj (vPos i) (hvPos_slice i)) := by
    conv_lhs => rw [oct_eq_sum_octBasis (f ⟨lam i, mem_spectralSet_apply lam i⟩)]
    change (LinearMap.flip LeftOctModule.octSMulLeft (sliceProj (vPos i) (hvPos_slice i)))
        (∑ k : Fin 8,
          octRe (f ⟨lam i, mem_spectralSet_apply lam i⟩ * star (octBasis k)) • octBasis k) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (octRe (f ⟨lam i, mem_spectralSet_apply lam i⟩ * star (octBasis k)) • octBasis k) ▹
        sliceProj (vPos i) (hvPos_slice i) =
      octBasis k ▹ (octRe (f ⟨lam i, mem_spectralSet_apply lam i⟩ * star (octBasis k)) •
        sliceProj (vPos i) (hvPos_slice i))
    rw [octSMulLeft_smul_left, octSMulLeft_smul_right]
  have hsum_ev :
      ev (f ⟨lam i, mem_spectralSet_apply lam i⟩ ▹ sliceProj (vPos i) (hvPos_slice i)) =
      ∑ k : Fin 8, ev (octBasis k ▹
        (octRe (f ⟨lam i, mem_spectralSet_apply lam i⟩ * star (octBasis k)) •
          sliceProj (vPos i) (hvPos_slice i))) := by
    rw [hsm, map_sum]
  exact hsum_ev

/-- Real-valued functions `f ∈ Re ℛ` have the same image under `Φ` and `Ψ` (`Φ(f) = Ψ(f)`),
given pointwise by `octRe (f(0)) • P_0 x + ∑' i, octRe (f(λ_i)) • P_{vPos i} x`. -/
theorem rightFuncCalc_eq_leftFuncCalc_of_mem_reSubmodule {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    {f : BoundedOctFun (spectralSet lam)}
    (hf : f ∈ reSubmodule (BoundedOctFun (spectralSet lam))) :
    rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f =
      leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f := by
  have h := funcCalcRealOp_eq_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis hvKer_wao hf
  exact h.1.trans h.2.symm

/-- For real-valued `f ∈ Re ℛ`, `Φ(f)(x)` satisfies the real-scalar series `HasSum`
`octRe (f(λ_i)) • P_{vPos i} x` summing to `Φ(f)(x) - octRe (f(0)) • P_0 x`. -/
theorem hasSum_rightFuncCalc_of_mem_reSubmodule {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    {f : BoundedOctFun (spectralSet lam)}
    (hf : f ∈ reSubmodule (BoundedOctFun (spectralSet lam))) (x : H) :
    HasSum
      (fun i : κPos ↦ octRe (f ⟨lam i, mem_spectralSet_apply lam i⟩) •
        sliceProj (vPos i) (hvPos_slice i) x)
      (rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f x -
        octRe (f ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao x) := by
  rw [(funcCalcRealOp_eq_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis hvKer_wao hf).1]
  exact hasSum_funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao f x

/-- For real-valued `f ∈ Re ℛ`, `Ψ(f)(x)` satisfies the real-scalar series `HasSum`
`octRe (f(λ_i)) • P_{vPos i} x` summing to `Ψ(f)(x) - octRe (f(0)) • P_0 x`. -/
theorem hasSum_leftFuncCalc_of_mem_reSubmodule {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    {f : BoundedOctFun (spectralSet lam)}
    (hf : f ∈ reSubmodule (BoundedOctFun (spectralSet lam))) (x : H) :
    HasSum
      (fun i : κPos ↦ octRe (f ⟨lam i, mem_spectralSet_apply lam i⟩) •
        sliceProj (vPos i) (hvPos_slice i) x)
      (leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f x -
        octRe (f ⟨0, zero_mem_spectralSet lam⟩) • kerProj vKer hvKer_slice hvKer_wao x) := by
  rw [← rightFuncCalc_eq_leftFuncCalc_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis
    hvKer_wao hf]
  exact hasSum_rightFuncCalc_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis hvKer_wao hf x

/-- Coordinate expansion `Φ(f) = ∑ k : Fin 8, Φ(f_{(k)}) ◃ e_k`. -/
theorem rightFuncCalc_eq_sum_coord {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (f : BoundedOctFun (spectralSet lam)) :
    rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f =
      ∑ k : Fin 8,
        rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (BoundedOctFun.coord f k) ◃
          octBasis k := by
  change (∑ k : Fin 8, funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao
      (BoundedOctFun.coord f k) ◃ octBasis k) = _
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(funcCalcRealOp_eq_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis hvKer_wao
    (BoundedOctFun.mem_reSubmodule_coord f k)).1]

/-- Coordinate expansion `Ψ(f) = ∑ k : Fin 8, e_k ▹ Ψ(f_{(k)})`. -/
theorem leftFuncCalc_eq_sum_coord {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (f : BoundedOctFun (spectralSet lam)) :
    leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f =
      ∑ k : Fin 8,
        octBasis k ▹
          leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (BoundedOctFun.coord f k) := by
  change (∑ k : Fin 8, octBasis k ▹ funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao
      (BoundedOctFun.coord f k)) = _
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(funcCalcRealOp_eq_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis hvKer_wao
    (BoundedOctFun.mem_reSubmodule_coord f k)).2]

/-- **Theorem 11.2(5a)** (`251103Oselfadjoint.tex:2012,2074-2081`):
isometric contractivity `‖Φ(f)‖ ≤ ‖f‖` for real-valued functions `f ∈ Re ℛ`. -/
theorem norm_rightFuncCalc_le_of_mem_reSubmodule {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    {f : BoundedOctFun (spectralSet lam)}
    (hf : f ∈ reSubmodule (BoundedOctFun (spectralSet lam))) :
    ‖rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f‖ ≤ ‖f‖ := by
  rw [(funcCalcRealOp_eq_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis hvKer_wao hf).1]
  exact norm_funcCalcRealOp_le hvPos_slice lam hvKer_slice hbasis hvKer_wao f

/-- **Theorem 11.2(5a)** for `Ψ`: `‖Ψ(f)‖ ≤ ‖f‖` for real-valued functions `f ∈ Re ℛ`. -/
theorem norm_leftFuncCalc_le_of_mem_reSubmodule {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    {f : BoundedOctFun (spectralSet lam)}
    (hf : f ∈ reSubmodule (BoundedOctFun (spectralSet lam))) :
    ‖leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f‖ ≤ ‖f‖ := by
  rw [← rightFuncCalc_eq_leftFuncCalc_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis
    hvKer_wao hf]
  exact norm_rightFuncCalc_le_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis hvKer_wao hf

/-- **Theorem 11.2(5b)** (`251103Oselfadjoint.tex:2014,2083-2087`):
general operator-norm bound `‖Φ(f)‖ ≤ 8 * ‖f‖` for all `f ∈ ℛ`. -/
theorem norm_rightFuncCalc_le {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (f : BoundedOctFun (spectralSet lam)) :
    ‖rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f‖ ≤ 8 * ‖f‖ := by
  rw [rightFuncCalc_eq_sum_coord]
  calc ‖∑ k : Fin 8, rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
          (BoundedOctFun.coord f k) ◃ octBasis k‖
      ≤ ∑ k : Fin 8, ‖rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
          (BoundedOctFun.coord f k) ◃ octBasis k‖ := norm_sum_le _ _
    _ = ∑ k : Fin 8, ‖rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
          (BoundedOctFun.coord f k)‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_octSMulRight_op, norm_octBasis, one_mul]
    _ ≤ ∑ _k : Fin 8, ‖f‖ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact (norm_rightFuncCalc_le_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis
          hvKer_wao (BoundedOctFun.mem_reSubmodule_coord f k)).trans
          (BoundedOctFun.norm_coord_le f k)
    _ = 8 * ‖f‖ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num

/-- **Theorem 11.2(5b)** for `Ψ`: `‖Ψ(f)‖ ≤ 8 * ‖f‖` for all `f ∈ ℛ`. -/
theorem norm_leftFuncCalc_le {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (f : BoundedOctFun (spectralSet lam)) :
    ‖leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao f‖ ≤ 8 * ‖f‖ := by
  rw [leftFuncCalc_eq_sum_coord]
  calc ‖∑ k : Fin 8, octBasis k ▹ leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
          (BoundedOctFun.coord f k)‖
      ≤ ∑ k : Fin 8, ‖octBasis k ▹ leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
          (BoundedOctFun.coord f k)‖ := norm_sum_le _ _
    _ = ∑ k : Fin 8, ‖leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
          (BoundedOctFun.coord f k)‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_octSMulLeft_op, norm_octBasis, one_mul]
    _ ≤ ∑ _k : Fin 8, ‖f‖ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact (norm_leftFuncCalc_le_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis
          hvKer_wao (BoundedOctFun.mem_reSubmodule_coord f k)).trans
          (BoundedOctFun.norm_coord_le f k)
    _ = 8 * ‖f‖ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num

/-- Constant octonionic function `const p` maps under `Φ` to left multiplication
`leftMulCLM H p = id ◃ p = p ▹ id` (`251103Oselfadjoint.tex:2059`). -/
theorem rightFuncCalc_const {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (p : DivisionOctonionReal) :
    rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (BoundedOctFun.const p) =
      leftMulCLM H p := by
  have hone_mem : (BoundedOctFun.one : BoundedOctFun (spectralSet lam)) ∈
      reSubmodule (BoundedOctFun (spectralSet lam)) :=
    BoundedOctFun.mem_reSubmodule_iff.mpr fun q ↦ by
      rw [BoundedOctFun.coe_one]; exact one_mem_reSubmodule_oct
  have h1 : rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao BoundedOctFun.one =
      ContinuousRightParaLinearMap.id H := by
    ext x
    have hs := hasSum_rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
      BoundedOctFun.one x
    simp only [BoundedOctFun.coe_one, octSMulRight_one] at hs
    have hparseval : HasSum (fun i : κPos ↦ sliceProj (vPos i) (hvPos_slice i) x)
        (x - kerProj vKer hvKer_slice hvKer_wao x) := by
      have hvPos_wao : IsWeakAssocOrthonormal vPos :=
        hbasis.isWeakAssocOrthonormal.comp Sum.inl Sum.inl_injective
      have hcomp := kerProj_add_tsum_sliceProj hvPos_slice hvKer_slice hbasis hvKer_wao x
      obtain ⟨yPos, hyPos, _⟩ := hasSum_orth_sliceProj hvPos_wao hvPos_slice x
      have hy_eq : kerProj vKer hvKer_slice hvKer_wao x + yPos = x := by
        rwa [hyPos.tsum_eq] at hcomp
      have hy_eq' : yPos = x - kerProj vKer hvKer_slice hvKer_wao x :=
        eq_sub_of_add_eq' hy_eq
      rwa [hy_eq'] at hyPos
    have heq :
        rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao BoundedOctFun.one x -
          kerProj vKer hvKer_slice hvKer_wao x =
        ContinuousRightParaLinearMap.id H x - kerProj vKer hvKer_slice hvKer_wao x := by
      simpa only [ContinuousRightParaLinearMap.id_apply] using hs.unique hparseval
    exact sub_left_inj.mp heq
  have hconst_k : ∀ k : Fin 8,
      BoundedOctFun.coord (BoundedOctFun.const (S := spectralSet lam) p) k =
        octRe (p * star (octBasis k)) • BoundedOctFun.one := fun k ↦ by
    refine lp.ext (funext fun q ↦ ?_)
    simp only [BoundedOctFun.coe_coord, BoundedOctFun.coe_const, lp.coeFn_smul, Pi.smul_apply,
      BoundedOctFun.coe_one]
  calc rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (BoundedOctFun.const p)
      = ∑ k : Fin 8, funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao
          (BoundedOctFun.coord (BoundedOctFun.const p) k) ◃ octBasis k := rfl
    _ = ∑ k : Fin 8, funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao
          (octRe (p * star (octBasis k)) • BoundedOctFun.one) ◃ octBasis k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hconst_k k]
    _ = ∑ k : Fin 8, octRe (p * star (octBasis k)) •
          (funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao
            BoundedOctFun.one ◃ octBasis k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [funcCalcRealOp_smul, octSMulRight_smul_left]
    _ = ∑ k : Fin 8, octRe (p * star (octBasis k)) •
          (ContinuousRightParaLinearMap.id H ◃ octBasis k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← (funcCalcRealOp_eq_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis
          hvKer_wao hone_mem).1, h1]
    _ = ContinuousRightParaLinearMap.id H ◃
          (∑ k : Fin 8, octRe (p * star (octBasis k)) • octBasis k) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [octSMulRight_smul_right]
    _ = ContinuousRightParaLinearMap.id H ◃ p := by rw [← oct_eq_sum_octBasis p]
    _ = leftMulCLM H p := octSMulRight_id_eq_leftMulCLM p

/-- Constant octonionic function `const p` maps under `Ψ` to left multiplication
`leftMulCLM H p = id ◃ p = p ▹ id` (`251103Oselfadjoint.tex:2059`). -/
theorem leftFuncCalc_const {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective)
    (p : DivisionOctonionReal) :
    leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (BoundedOctFun.const p) =
      leftMulCLM H p := by
  have hone_mem : (BoundedOctFun.one : BoundedOctFun (spectralSet lam)) ∈
      reSubmodule (BoundedOctFun (spectralSet lam)) :=
    BoundedOctFun.mem_reSubmodule_iff.mpr fun q ↦ by
      rw [BoundedOctFun.coe_one]; exact one_mem_reSubmodule_oct
  have h1 : leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao BoundedOctFun.one =
      ContinuousRightParaLinearMap.id H := by
    ext x
    have hs := hasSum_leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao
      BoundedOctFun.one x
    simp only [BoundedOctFun.coe_one, octSMulLeft_one] at hs
    have hparseval : HasSum (fun i : κPos ↦ sliceProj (vPos i) (hvPos_slice i) x)
        (x - kerProj vKer hvKer_slice hvKer_wao x) := by
      have hvPos_wao : IsWeakAssocOrthonormal vPos :=
        hbasis.isWeakAssocOrthonormal.comp Sum.inl Sum.inl_injective
      have hcomp := kerProj_add_tsum_sliceProj hvPos_slice hvKer_slice hbasis hvKer_wao x
      obtain ⟨yPos, hyPos, _⟩ := hasSum_orth_sliceProj hvPos_wao hvPos_slice x
      have hy_eq : kerProj vKer hvKer_slice hvKer_wao x + yPos = x := by
        rwa [hyPos.tsum_eq] at hcomp
      have hy_eq' : yPos = x - kerProj vKer hvKer_slice hvKer_wao x :=
        eq_sub_of_add_eq' hy_eq
      rwa [hy_eq'] at hyPos
    have heq :
        leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao BoundedOctFun.one x -
          kerProj vKer hvKer_slice hvKer_wao x =
        ContinuousRightParaLinearMap.id H x - kerProj vKer hvKer_slice hvKer_wao x := by
      simpa only [ContinuousRightParaLinearMap.id_apply] using hs.unique hparseval
    exact sub_left_inj.mp heq
  have hconst_k : ∀ k : Fin 8,
      BoundedOctFun.coord (BoundedOctFun.const (S := spectralSet lam) p) k =
        octRe (p * star (octBasis k)) • BoundedOctFun.one := fun k ↦ by
    refine lp.ext (funext fun q ↦ ?_)
    simp only [BoundedOctFun.coe_coord, BoundedOctFun.coe_const, lp.coeFn_smul, Pi.smul_apply,
      BoundedOctFun.coe_one]
  calc leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao (BoundedOctFun.const p)
      = ∑ k : Fin 8, octBasis k ▹ funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao
          (BoundedOctFun.coord (BoundedOctFun.const p) k) := rfl
    _ = ∑ k : Fin 8, octBasis k ▹ funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao
          (octRe (p * star (octBasis k)) • BoundedOctFun.one) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hconst_k k]
    _ = ∑ k : Fin 8, octRe (p * star (octBasis k)) •
          (octBasis k ▹ funcCalcRealOp hvPos_slice lam hvKer_slice hbasis hvKer_wao
            BoundedOctFun.one) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [funcCalcRealOp_smul, octSMulLeft_smul_right]
    _ = ∑ k : Fin 8, octRe (p * star (octBasis k)) •
          (octBasis k ▹ ContinuousRightParaLinearMap.id H) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← (funcCalcRealOp_eq_of_mem_reSubmodule hvPos_slice lam hvKer_slice hbasis
          hvKer_wao hone_mem).2, h1]
    _ = (∑ k : Fin 8, octRe (p * star (octBasis k)) • octBasis k) ▹
          ContinuousRightParaLinearMap.id H := by
        have hleft_sum :
            ((∑ k : Fin 8, octRe (p * star (octBasis k)) • octBasis k) ▹
              ContinuousRightParaLinearMap.id H) =
            ∑ k : Fin 8,
              (octRe (p * star (octBasis k)) • octBasis k) ▹
                ContinuousRightParaLinearMap.id H :=
          map_sum (LinearMap.flip LeftOctModule.octSMulLeft (ContinuousRightParaLinearMap.id H))
            (fun k ↦ octRe (p * star (octBasis k)) • octBasis k) Finset.univ
        rw [hleft_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [octSMulLeft_smul_left]
    _ = p ▹ ContinuousRightParaLinearMap.id H := by rw [← oct_eq_sum_octBasis p]
    _ = leftMulCLM H p := octSMulLeft_id_eq_leftMulCLM p

theorem rightFuncCalc_one {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective) :
    rightFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao BoundedOctFun.one =
      ContinuousRightParaLinearMap.id H := by
  have hone : (BoundedOctFun.one : BoundedOctFun (spectralSet lam)) = BoundedOctFun.const 1 :=
    lp.ext (funext fun q ↦ by rw [BoundedOctFun.coe_one, BoundedOctFun.coe_const])
  rw [hone, rightFuncCalc_const, ← octSMulRight_id_eq_leftMulCLM, octSMulRight_one]

theorem leftFuncCalc_one {κPos κKer : Type*}
    {vPos : κPos → H} (hvPos_slice : ∀ i, vPos i ∈ sliceCone H) (lam : κPos → ℝ)
    {vKer : κKer → H} (hvKer_slice : ∀ α, vKer α ∈ sliceCone H)
    (hbasis : IsWeakAssocOrthonormalBasis (Sum.elim vPos vKer))
    (hvKer_wao : IsWeakAssocOrthonormal vKer :=
      hbasis.isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective) :
    leftFuncCalc hvPos_slice lam hvKer_slice hbasis hvKer_wao BoundedOctFun.one =
      ContinuousRightParaLinearMap.id H := by
  have hone : (BoundedOctFun.one : BoundedOctFun (spectralSet lam)) = BoundedOctFun.const 1 :=
    lp.ext (funext fun q ↦ by rw [BoundedOctFun.coe_one, BoundedOctFun.coe_const])
  rw [hone, leftFuncCalc_const, ← octSMulLeft_id_eq_leftMulCLM, octSMulLeft_one]

end FuncCalcDefs

end Papers.arxiv_2512_04707
