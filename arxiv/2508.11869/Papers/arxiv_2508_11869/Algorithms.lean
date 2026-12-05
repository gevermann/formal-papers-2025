module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinxin Xiong, Xi Gao, Linxin Yang, Jiang
   Xue, Xiaodong Luo, Akang Wang, "Solving Quadratic Programs via Deep Unrolled Douglas-Rachford
   Splitting", arXiv:2508.11869v1, https://arxiv.org/abs/2508.11869. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11869.ConicQP

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Classical Douglas–Rachford Splitting, DR-GD Algorithm, and Operator Reformulation

Formalization of Section 3.2 (Algorithm 1), Section 4.1 (least-squares subproblem and
Algorithm 2), and Appendix A (Lemmas 1 and 2, plus operator norm bounds for $I + M$) of
Xiong et al., *Solving Quadratic Programs via Deep Unrolled Douglas-Rachford Splitting*
(`arXiv:2508.11869v1`), built on `Papers.arxiv_2508_11869.Defs` and
`Papers.arxiv_2508_11869.ConicQP`:

1. **Classical Douglas–Rachford splitting (`alg:dr`)**: exact linear solve via
   $(I + M)^{-1}(w^k - q)$, equivalence with `MonotoneOperator.douglasRachfordOp`, and
   fixed-point correspondence with KKT solutions (`main.tex:237-254`).
2. **DR-GD algorithm (`alg:replaced`) & least-squares subproblem (`eq:least_square`)**:
   objective $f(\tilde{u}) = \frac{1}{2}\|(I + M)\tilde{u} - (w^k - q)\|^2$, exact gradient
   $\nabla f(\tilde{u}) = (I + M)^\top ((I + M)\tilde{u} - (w^k - q))$, equivalence with
   $(I + M)^{-1}(w^k - q)$, and pre-iteration initialization equivalence (`main.tex:279-318`).
3. **Projection & Cayley operator reformulation (Lemmas `lem:proj` and `lem:T_k`)**:
   equivalence $\Pi_C(x) = (I + N_C)^{-1}(x) = \frac{1}{2}(I + C_{N_C})(x)$ in Hilbert
   spaces, reformulation of the DR-GD iteration as
   $w^{k+1} = T_k(w^k) = \frac{1}{2}(I + C_{N_{\mathcal{C}}}(2\Phi_k - I))w^k$, and operator
   norm upper bound $L_{\mathrm{op}} = \max(1, \|I + M\|)$ (`main.tex:755-819, 853`).

## Main declarations

- `Papers.arxiv_2508_11869.resolvent_kktAffineOp_eq_invIdAdd`,
  `Papers.arxiv_2508_11869.drStep_w_eq_douglasRachfordOp`,
  `Papers.arxiv_2508_11869.drStep_fixedPoint_iff_kkt`.
- `Papers.arxiv_2508_11869.inner_transposeIdAdd_left`,
  `Papers.arxiv_2508_11869.hasFDerivAt_leastSquaresObj`,
  `Papers.arxiv_2508_11869.leastSquaresObj_eq_zero_iff`,
  `Papers.arxiv_2508_11869.leastSquaresObj_isMin_iff`,
  `Papers.arxiv_2508_11869.leastSquaresGrad_eq_zero_iff`,
  `Papers.arxiv_2508_11869.drgdStep_preIteration_eq_drgdNetInitState`.
- `Papers.arxiv_2508_11869.lemma1_proj`,
  `Papers.arxiv_2508_11869.proj_eq_half_id_add_cayleyOp`,
  `Papers.arxiv_2508_11869.drgdPhi_eq_expanded`,
  `Papers.arxiv_2508_11869.lemma2_drgdStep_eq_T_k`,
  `Papers.arxiv_2508_11869.lemma2_drgdStep_w_eq`,
  `Papers.arxiv_2508_11869.idAddKktLinOpNormBound`,
  `Papers.arxiv_2508_11869.norm_idAddKktLinOp_le`,
  `Papers.arxiv_2508_11869.norm_transposeIdAdd_le`.

## Source correspondence

- `main.tex`, Algorithm 1 (`\label{alg:dr}`, lines 237–256).
- `main.tex`, Algorithm 2 (`\label{alg:replaced}`, lines 279–318).
- `main.tex`, Appendix A, Lemma 1 (`\label{lem:proj}`, lines 755–776)
  and Lemma 2 (`\label{lem:T_k}`, lines 778–819).

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped InnerProductSpace

namespace Papers.arxiv_2508_11869

/-! ### Classical Douglas–Rachford Splitting (`alg:dr`) -/

section ClassicalDR

/-- Resolvent of the affine KKT operator $F(u) = M u + q$ at step size $\gamma = 1$ equals
$(I + M)^{-1}(w - q)$. -/
theorem resolvent_kktAffineOp_eq_invIdAdd {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    MonotoneOperator.resolvent
        (MonotoneOperator.shiftValOp (MonotoneOperator.ofFun (fun u ↦ kktLinOp P A u))
          (kktVec c b)) 1 w =
      invIdAddKktLinOp P A (w - kktVec c b) := by
  symm
  rw [(isMaximalMonotone_kktAffineOp hP A (kktVec c b)).eq_resolvent_iff zero_lt_one]
  refine ⟨kktLinOp P A (invIdAddKktLinOp P A (w - kktVec c b)) + kktVec c b, ?_, ?_⟩
  · rw [MonotoneOperator.mem_shiftValOp_iff]
    exact ⟨kktLinOp P A (invIdAddKktLinOp P A (w - kktVec c b)),
      MonotoneOperator.mem_ofFun_iff.mpr rfl, rfl⟩
  · rw [one_smul, ← add_assoc]
    have hinv := id_add_kktLinOp_invIdAddKktLinOp hP A (w - kktVec c b)
    rw [idAddKktLinOp_apply] at hinv
    rw [hinv, sub_add_cancel]

/-- Exact equivalence between the $w$-update in Algorithm 1 (`alg:dr`) and the canonical
Douglas–Rachford operator `MonotoneOperator.douglasRachfordOp`. -/
theorem drStep_w_eq_douglasRachfordOp {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (st : DRState n m) :
    (drStep P A c b st).w =
      MonotoneOperator.douglasRachfordOp
        (VariationalAnalysis.convexNormalCone (kktCone n m))
        (MonotoneOperator.shiftValOp (MonotoneOperator.ofFun (fun u ↦ kktLinOp P A u))
          (kktVec c b))
        1 st.w := by
  rw [drStep_w, MonotoneOperator.douglasRachfordOp_apply,
    resolvent_kktAffineOp_eq_invIdAdd hP A c b st.w, resolvent_normalCone_kktCone]
  abel_nf
  norm_num [two_smul]

/-- Fixed-point characterization of Algorithm 1 (`main.tex:254`): $w$ is fixed by `drStep`
iff $u' = \tilde{u}'$ solves the monotone inclusion (`eq:inclusion`), equivalently the KKT
system for (`eq:qcp`). -/
theorem drStep_fixedPoint_iff_kkt {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (st : DRState n m) :
    (drStep P A c b st).w = st.w ↔
      IsConicQPKKT P c A b (kktPrimal (drStep P A c b st).uTilde)
        (b - Matrix.toEuclideanLin A (kktPrimal (drStep P A c b st).uTilde))
        (kktDual (drStep P A c b st).uTilde) := by
  rw [drStep_w_eq_douglasRachfordOp hP, ← mem_kktInclusion_iff_isConicQPKKT]
  have hnorm : VariationalAnalysis.convexNormalCone (kktCone n m)
      (drStep P A c b st).uTilde =
      Optimization.normalCone (kktCone n m) (drStep P A c b st).uTilde := by
    ext v; rw [VariationalAnalysis.mem_convexNormalCone_iff, Optimization.mem_normalCone_iff]
  rw [← hnorm]
  have huT : (drStep P A c b st).uTilde =
      MonotoneOperator.resolvent
        (MonotoneOperator.shiftValOp (MonotoneOperator.ofFun (fun u ↦ kktLinOp P A u))
          (kktVec c b)) 1 st.w :=
    (resolvent_kktAffineOp_eq_invIdAdd hP A c b st.w).symm
  rw [huT]
  let Aop := VariationalAnalysis.convexNormalCone (kktCone n m)
  let Bop := MonotoneOperator.shiftValOp
    (MonotoneOperator.ofFun (fun u ↦ kktLinOp P A u)) (kktVec c b)
  have hdr_eq : MonotoneOperator.drOperator Aop Bop 1 1 st.w =
      MonotoneOperator.douglasRachfordOp Aop Bop 1 st.w := by
    rw [MonotoneOperator.drOperator_eq_add_smul_sub, MonotoneOperator.douglasRachfordOp_apply,
      one_smul]
    abel
  constructor
  · intro hfix
    have hfp : st.w ∈ Function.fixedPoints (MonotoneOperator.drOperator Aop Bop 1 1) := by
      rw [Function.mem_fixedPoints_iff, hdr_eq]
      exact hfix
    have hmem := MonotoneOperator.resolvent_mem_zeroSet_opAdd_of_mem_fixedPoints_drOperator
      (isMaximalMonotone_convexNormalCone_kktCone n m)
      (isMaximalMonotone_kktAffineOp hP A (kktVec c b)) zero_lt_one one_ne_zero hfp
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff] at hmem
    rcases hmem with ⟨v₁, hv₁, v₂, hv₂, hsum⟩
    rw [MonotoneOperator.mem_shiftValOp_iff] at hv₂
    rcases hv₂ with ⟨v₀, hv₀, hv₂_eq⟩
    rw [MonotoneOperator.mem_ofFun_iff] at hv₀
    have hv₁' : v₁ = -(kktLinOp P A (MonotoneOperator.resolvent Bop 1 st.w) + kktVec c b) := by
      rw [← hv₂_eq, hv₀] at hsum
      exact eq_neg_of_add_eq_zero_left hsum
    rwa [← hv₁']
  · intro hmem
    have hzero : MonotoneOperator.resolvent Bop 1 st.w ∈
        MonotoneOperator.zeroSet (MonotoneOperator.opAdd Aop Bop) := by
      rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
      refine ⟨-(kktLinOp P A (MonotoneOperator.resolvent Bop 1 st.w) + kktVec c b), hmem,
        kktLinOp P A (MonotoneOperator.resolvent Bop 1 st.w) + kktVec c b, ?_,
        neg_add_cancel _⟩
      rw [MonotoneOperator.mem_shiftValOp_iff]
      exact ⟨kktLinOp P A (MonotoneOperator.resolvent Bop 1 st.w),
        MonotoneOperator.mem_ofFun_iff.mpr rfl, rfl⟩
    have hfix := (MonotoneOperator.mem_zeroSet_opAdd_iff_exists_fixedPoint_drOperator
      (isMaximalMonotone_convexNormalCone_kktCone n m)
      (isMaximalMonotone_kktAffineOp hP A (kktVec c b)) zero_lt_one one_ne_zero).mp hzero
    rcases hfix with ⟨w₀, hw₀, hres⟩
    dsimp only [Bop] at hres
    have hw_eq : w₀ = st.w := by
      have hspec := (isMaximalMonotone_kktAffineOp hP A (kktVec c b)).resolvent_spec
        zero_lt_one w₀
      rcases hspec with ⟨v, hv, heq⟩
      rw [MonotoneOperator.mem_shiftValOp_iff] at hv
      rcases hv with ⟨v₀, hv₀, hv_eq⟩
      rw [MonotoneOperator.mem_ofFun_iff] at hv₀
      have hspec2 := (isMaximalMonotone_kktAffineOp hP A (kktVec c b)).resolvent_spec
        zero_lt_one st.w
      rcases hspec2 with ⟨v₂, hv₂, heq2⟩
      rw [MonotoneOperator.mem_shiftValOp_iff] at hv₂
      rcases hv₂ with ⟨v₂₀, hv₂₀, hv₂_eq⟩
      rw [MonotoneOperator.mem_ofFun_iff] at hv₂₀
      rw [← hres] at heq hv₀
      rw [← hv_eq, hv₀] at heq
      rw [← hv₂_eq, hv₂₀] at heq2
      simp only [one_smul] at heq heq2
      exact heq.symm.trans heq2
    subst hw_eq
    rw [Function.mem_fixedPoints_iff, hdr_eq] at hw₀
    exact hw₀
where
  isMaximalMonotone_convexNormalCone_kktCone (n m : ℕ) :
      MonotoneOperator.IsMaximalMonotone
        (VariationalAnalysis.convexNormalCone (kktCone n m)) :=
    MonotoneOperator.isMaximalMonotone_convexNormalCone (nonempty_kktCone n m)
      (isClosed_kktCone n m) (convex_kktCone n m)

end ClassicalDR

/-! ### Least-Squares Subproblem (`eq:least_square`) and DR-GD Algorithm (`alg:replaced`) -/

section DRGDAlgorithm

/-- Adjoint identity $\langle (I + M)^\top v, h \rangle = \langle v, (I + M)h \rangle$. -/
theorem inner_transposeIdAdd_left {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (v h : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    ⟪Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) v, h⟫_ℝ =
      ⟪v, idAddKktLinOp P A h⟫_ℝ := by
  have h1 : Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) =
      LinearMap.adjoint (idAddKktLinOp P A :
        EuclideanSpace ℝ (Fin n ⊕ Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin m)) := by
    ext u i
    have hM : Matrix.toEuclideanLin (kktMatrix P A)ᵀ =
        LinearMap.adjoint (Matrix.toEuclideanLin (kktMatrix P A)) := by
      simpa using Matrix.toEuclideanLin_conjTranspose_eq_adjoint (kktMatrix P A)
    have hone : (Matrix.toEuclideanLin (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)) u = u := by
      ext j
      change ((1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) *ᵥ u.ofLp) j = u.ofLp j
      simp [Matrix.one_mulVec]
    have hcoe : (idAddKktLinOp P A :
        EuclideanSpace ℝ (Fin n ⊕ Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin m)) =
        LinearMap.id + Matrix.toEuclideanLin (kktMatrix P A) := by
      ext x j
      simp [idAddKktLinOp_def, kktLinOp_def]
    simp only [map_add, hone, LinearMap.add_apply, hcoe, hM, LinearMap.adjoint_id,
      LinearMap.id_apply]
  rw [h1]
  exact LinearMap.adjoint_inner_left _ h v

/-- Exact Fréchet derivative of $f_w(\tilde{u}) = \frac{1}{2}\|(I + M)\tilde{u} - (w - q)\|^2$
is $h \mapsto \langle \nabla f_w(\tilde{u}), h \rangle$ (`main.tex:316` & `922`). -/
theorem hasFDerivAt_leastSquaresObj {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m))
    (w uTilde : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    HasFDerivAt (leastSquaresObj P A c b w)
      (innerSL ℝ (leastSquaresGrad P A c b w uTilde)) uTilde := by
  let L : EuclideanSpace ℝ (Fin n ⊕ Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
    idAddKktLinOp P A
  let r : EuclideanSpace ℝ (Fin n ⊕ Fin m) := w - kktVec c b
  have haff : HasFDerivAt (fun z ↦ L z - r) L uTilde :=
    (L.hasFDerivAt).sub_const r
  have hhalf := (haff.inner ℝ haff).const_mul (1 / 2 : ℝ)
  convert hhalf using 1
  · ext z
    dsimp only [L, r]
    rw [leastSquaresObj_apply, real_inner_self_eq_norm_sq]
  · ext h
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, innerSL_apply_apply, smul_eq_mul,
      L, r, leastSquaresGrad_apply, inner_transposeIdAdd_left]
    rw [real_inner_comm (y := idAddKktLinOp P A h)]
    ring

/-- Equivalence between minimizing the least-squares subproblem (`eq:least_square`,
`main.tex:308-312`) to zero and solving Step 4 of Algorithm 1:
$f_w(\tilde{u}) = 0 \iff \tilde{u} = (I + M)^{-1}(w - q)$. -/
theorem leastSquaresObj_eq_zero_iff {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (w uTilde : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    leastSquaresObj P A c b w uTilde = 0 ↔
      uTilde = invIdAddKktLinOp P A (w - kktVec c b) := by
  rw [leastSquaresObj_apply, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · norm_num at h
    · rw [← h, invIdAddKktLinOp_id_add_kktLinOp hP]
  · intro h
    right
    rw [h, id_add_kktLinOp_invIdAddKktLinOp hP]

/-- Global minimization characterization of the unconstrained least-squares subproblem
(`eq:least_square`, `main.tex:310-311`): $\tilde{u}$ minimizes $f_w$ iff
$\tilde{u} = (I + M)^{-1}(w - q)$. -/
theorem leastSquaresObj_isMin_iff {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (w uTilde : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    (∀ v : EuclideanSpace ℝ (Fin n ⊕ Fin m),
        leastSquaresObj P A c b w uTilde ≤ leastSquaresObj P A c b w v) ↔
      uTilde = invIdAddKktLinOp P A (w - kktVec c b) := by
  rw [← leastSquaresObj_eq_zero_iff hP A c b w uTilde]
  constructor
  · intro hmin
    have hle := hmin (invIdAddKktLinOp P A (w - kktVec c b))
    have h0 : leastSquaresObj P A c b w (invIdAddKktLinOp P A (w - kktVec c b)) = 0 :=
      (leastSquaresObj_eq_zero_iff hP A c b w _).mpr rfl
    have hnn : 0 ≤ leastSquaresObj P A c b w uTilde := by
      rw [leastSquaresObj_apply]; positivity
    linarith
  · intro hz v
    rw [hz, leastSquaresObj_apply]
    positivity

/-- First-order optimality characterization of the least-squares subproblem (`eq:least_square`):
$\nabla f_w(\tilde{u}) = 0 \iff \tilde{u} = (I + M)^{-1}(w - q)$. -/
theorem leastSquaresGrad_eq_zero_iff {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (w uTilde : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    leastSquaresGrad P A c b w uTilde = 0 ↔
      uTilde = invIdAddKktLinOp P A (w - kktVec c b) := by
  rw [leastSquaresGrad_apply]
  constructor
  · intro h
    let r := idAddKktLinOp P A uTilde - (w - kktVec c b)
    have hr0 : ⟪Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) r, r⟫_ℝ = 0 := by
      rw [h, inner_zero_left]
    rw [inner_transposeIdAdd_left, idAddKktLinOp_apply, inner_add_right,
      real_inner_self_eq_norm_sq] at hr0
    have hr_norm : ‖r‖ ^ 2 ≤ 0 := by linarith [inner_kktLinOp_nonneg hP A r]
    have hr_eq0 : r = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hr_norm (sq_nonneg _)))
    have hid : idAddKktLinOp P A uTilde = w - kktVec c b := sub_eq_zero.mp hr_eq0
    rw [← hid, invIdAddKktLinOp_id_add_kktLinOp hP]
  · intro h
    rw [h, id_add_kktLinOp_invIdAddKktLinOp hP, sub_self, map_zero]

/-- Pre-iteration equivalence (`main.tex:363`): taking one step from $\tilde{u}^{-1} = 0$,
$w^{-1} = q$ with any step size $\eta : \mathbb{R}$ produces `drgdNetInitState c b`
(since $w^{-1} - q = 0$ and $\tilde{u}^{-1} = 0$, the gradient is $0$). -/
theorem drgdStep_preIteration_eq_drgdNetInitState {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    drgdStep P A c b η ⟨0, 0, kktVec c b⟩ = drgdNetInitState c b := by
  have hgrad : leastSquaresGrad P A c b (kktVec c b) 0 = 0 := by
    rw [leastSquaresGrad_apply, map_zero, sub_self, sub_zero, map_zero]
  ext idx <;> simp [hgrad]

end DRGDAlgorithm

/-! ### Operator Reformulation: Lemma 1 (`lem:proj`), Lemma 2 (`lem:T_k`),
  and Operator Norm Bound -/

section OperatorReformulation

/-- **Lemma 1** (`\label{lem:proj}`, `main.tex:755-776`): for any nonempty closed convex subset
$C$ of a Hilbert space $H$ and any $x, p \in H$,
$$p = \Pi_C(x) \iff p = (I + N_C)^{-1}(x).$$ -/
theorem lemma1_proj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (x p : H) :
    p = Metric.nearestPointProj C x ↔
      p = MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone C) 1 x := by
  rw [Optimization.nearestPointProj_eq_resolvent_convexNormalCone hC_ne hC_closed hC_conv x]

/-- Cayley-operator representation of projection (`main.tex:792`):
$\Pi_C(x) = \frac{1}{2}(x + C_{N_C}(x))$. -/
theorem proj_eq_half_id_add_cayleyOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (x : H) :
    Metric.nearestPointProj C x =
      (1 / 2 : ℝ) •
        (x + MonotoneOperator.cayleyOp (VariationalAnalysis.convexNormalCone C) 1 x) :=
  Optimization.nearestPointProj_eq_half_id_add_cayleyOp hC_ne hC_closed hC_conv x

/-- Expanded affine form of $\Phi_k(w)$ matching `main.tex:786`. -/
theorem drgdPhi_eq_expanded {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (η : ℝ)
    (uTildePrev w : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    drgdPhi P A c b η uTildePrev w =
      (uTildePrev - η • Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ)
        (idAddKktLinOp P A uTildePrev)) +
        η • Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) (w - kktVec c b) := by
  simp only [drgdPhi_apply, leastSquaresGrad_apply, map_sub, smul_sub]
  abel

/-- **Lemma 2** (`\label{lem:T_k}`, `main.tex:778-819`): a single iteration of Algorithm 2
satisfies $w^{k+1} = T_k(w^k) = w^k + \left[\frac{1}{2}(Id + C_{N_{\mathcal{C}}}(2\Phi_k - Id))w^k
- w^k\right]$. -/
theorem lemma2_drgdStep_eq_T_k {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (η : ℝ) (st : DRGDState n m) :
    (drgdStep P A c b η st).w =
      st.w + (drgdStepOp P A c b η st.uTilde st.w - st.w) := by
  have hproj : projKktCone (2 • drgdPhi P A c b η st.uTilde st.w - st.w) =
      (1 / 2 : ℝ) •
        ((2 • drgdPhi P A c b η st.uTilde st.w - st.w) +
          MonotoneOperator.cayleyOp (VariationalAnalysis.convexNormalCone (kktCone n m)) 1
            (2 • drgdPhi P A c b η st.uTilde st.w - st.w)) := by
    rw [← nearestPointProj_kktCone]
    exact proj_eq_half_id_add_cayleyOp (nonempty_kktCone n m) (isClosed_kktCone n m)
      (convex_kktCone n m) _
  rw [drgdStep_w, ← drgdPhi_apply, hproj, drgdStepOp_apply]
  module

/-- Direct equality $(drgdStep\ P\ A\ c\ b\ \eta\ st).w = T_k(w^k)$ from Lemma 2. -/
theorem lemma2_drgdStep_w_eq {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (η : ℝ) (st : DRGDState n m) :
    (drgdStep P A c b η st).w = drgdStepOp P A c b η st.uTilde st.w := by
  rw [lemma2_drgdStep_eq_T_k, add_sub_cancel]

/-- Positive upper bound $L_{\mathrm{op}} = \max(1, \|I + M\|) \ge 1$ on the operator norm of
$I + M$ (`main.tex:853` & `939`). -/
@[expose] noncomputable def idAddKktLinOpNormBound {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  max 1 ‖idAddKktLinOp P A‖

theorem one_le_idAddKktLinOpNormBound {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    1 ≤ idAddKktLinOpNormBound P A :=
  le_max_left 1 _

theorem pos_idAddKktLinOpNormBound {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    0 < idAddKktLinOpNormBound P A :=
  lt_of_lt_of_le zero_lt_one (one_le_idAddKktLinOpNormBound P A)

/-- Operator-norm bound $\|(I + M)v\| \le L_{\mathrm{op}} \|v\|$. -/
theorem norm_idAddKktLinOp_le {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    ‖idAddKktLinOp P A v‖ ≤ idAddKktLinOpNormBound P A * ‖v‖ := by
  have h1 : ‖idAddKktLinOp P A v‖ ≤ ‖idAddKktLinOp P A‖ * ‖v‖ :=
    ContinuousLinearMap.le_opNorm _ v
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg v))

/-- Dual operator-norm bound $\|(I + M)^\top v\| \le L_{\mathrm{op}} \|v\|$. -/
theorem norm_transposeIdAdd_le {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    ‖Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) v‖ ≤
      idAddKktLinOpNormBound P A * ‖v‖ := by
  rcases eq_or_ne (Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) v) 0 with hz | hnz
  · rw [hz, norm_zero]
    exact mul_nonneg (pos_idAddKktLinOpNormBound P A).le (norm_nonneg v)
  · have hpos : 0 < ‖Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) v‖ := norm_pos_iff.mpr hnz
    have hsq : ‖Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) v‖ ^ 2 ≤
        (idAddKktLinOpNormBound P A * ‖v‖) *
          ‖Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) v‖ := by
      calc ‖Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) v‖ ^ 2
          = ⟪Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) v,
              Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) v⟫_ℝ :=
            (real_inner_self_eq_norm_sq _).symm
        _ = ⟪v, idAddKktLinOp P A (Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) v)⟫_ℝ :=
            inner_transposeIdAdd_left P A v _
        _ ≤ ‖v‖ * ‖idAddKktLinOp P A (Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) v)‖ :=
            real_inner_le_norm _ _
        _ ≤ ‖v‖ * (idAddKktLinOpNormBound P A *
              ‖Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) v‖) :=
            mul_le_mul_of_nonneg_left (norm_idAddKktLinOp_le P A _) (norm_nonneg v)
        _ = (idAddKktLinOpNormBound P A * ‖v‖) *
              ‖Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) v‖ := by ring
    rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq hpos

end OperatorReformulation

end Papers.arxiv_2508_11869

end
