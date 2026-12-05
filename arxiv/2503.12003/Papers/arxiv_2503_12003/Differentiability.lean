module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Usevitch, Jackson Sahleen, "Safety
   for Time-Varying Parameterized Sets Using Control Barrier Function Methods",
   arXiv:2503.12003, https://arxiv.org/abs/2503.12003v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12003.KKTImplicit

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Section III-B (Part 2): End-to-End Theorem 2 and Corollary 1

This module formalizes the end-to-end statements of **Theorem 2**
(`\label{thm:jacobian_inverse}`, `root.tex:356-412`) and **Corollary 1** (`root.tex:414-421`) of
James Usevitch and Jackson Sahleen, *"Safety for Time-Varying Parameterized Sets Using Control
Barrier Function Methods"* (`arXiv:2503.12003v1`), directly from Definition 2
(`SatisfiesStandardConditions`), Assumption 3 (`HasFullColumnRank`), $\epsilon > 0$, and disjoint
overapproximated sets:

1. **Joint $C^1$ regularity of the LSE constraint, its spatial gradient, and the KKT residual map**:
   `contDiff_egoLseConstraint_joint`, `contDiff_grad_egoLseConstraint_joint`, and
   `contDiff_lseDistKKTMap`.
2. **End-to-end Theorem 2**:
   `fderiv_lseDistKKTMap_nu_eq_matrix` (identifying the actual Fréchet partial derivative
   $D_\nu \mathcal{G}$ of `lseDistKKTMap` with `kktJacobianNu` built from `Optimization.hessianMat`
   and `gradient`), `isInvertible_fderiv_lseDistKKTMap_of_standardConditions`, and the literal
   Theorem 2 counterexample `not_invertible_fderiv_lseDistKKTMap_of_disjoint_orig_only`.
3. **End-to-end Corollary 1 (`root.tex:414-421`)**:
   `exists_contDiff_kkt_localization_lseDist`, `contDiffAt_lseMinSqDist_of_standardConditions`
   ($C^1$ on the disjoint-overapproximation locus),
   `hasFDerivAt_lseMinSqDist_zero_of_not_disjoint` (zero Fréchet derivative on the overlapping
   locus), unconditional `differentiableAt_lseMinSqDist_of_standardConditions`, and unconditional
   `hasFDerivAt_setCbf_of_standardConditions` (expressing $D h_j$ in terms of the actual partial
   gradients `setCbfGradE` and `setCbfGradj`).
-/

public section

namespace Papers.arxiv_2503_12003

open ContDiff Filter Matrix Metric Set Topology
open scoped RealInnerProductSpace

/-! ## 1. Joint Regularity of the LSE Constraint, Its Gradient, and `lseDistKKTMap` -/

/-- Under `SatisfiesStandardConditions S F`, the constraint function
$(z, \lambda) \mapsto LSE_\epsilon^+(\bm F(z, \lambda)) - \frac{\log(n_F + 1)}{\epsilon}$ is
jointly $C^1$ (`root.tex:199`). -/
theorem contDiff_egoLseConstraint_joint {N M' nF : ℕ}
    {S : EuclideanSpace ℝ (Fin M') → Set (EuclideanSpace ℝ (Fin N))}
    {F : Fin nF → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M') → ℝ}
    (ε : ℝ) (hStd : SatisfiesStandardConditions S F) :
    ContDiff ℝ (1 : ℕ∞ω)
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M') ↦
        egoLseConstraint F ε p.1 p.2) := by
  let e : (Fin nF → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin nF) :=
    (EuclideanSpace.equiv (Fin nF) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hfun : (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M') ↦
      egoLseConstraint F ε p.1 p.2) =
      fun p ↦ (fun y : EuclideanSpace ℝ (Fin nF) ↦ lseEpsPlus ε y.ofLp)
        (e (fun i ↦ F i p.1 p.2)) - Real.log ((nF : ℝ) + 1) / ε := by
    ext p; exact egoLseConstraint_def F ε p.1 p.2
  rw [hfun]
  exact (((contDiff_lseEpsPlus_euclidean ε).of_le (by simp)).comp
    (e.contDiff.comp (contDiff_pi.mpr hStd.contDiff_fun))).sub contDiff_const

private lemma contDiff_egoLseConstraint_x_two {N M' nF : ℕ}
    {S : EuclideanSpace ℝ (Fin M') → Set (EuclideanSpace ℝ (Fin N))}
    {F : Fin nF → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M') → ℝ}
    (ε : ℝ) (lam' : EuclideanSpace ℝ (Fin M')) (hStd : SatisfiesStandardConditions S F) :
    ContDiff ℝ (2 : ℕ∞ω)
      (fun z : EuclideanSpace ℝ (Fin N) ↦ egoLseConstraint F ε z lam') := by
  let e : (Fin nF → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin nF) :=
    (EuclideanSpace.equiv (Fin nF) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hfun : (fun z : EuclideanSpace ℝ (Fin N) ↦ egoLseConstraint F ε z lam') =
      fun z ↦ (fun y : EuclideanSpace ℝ (Fin nF) ↦ lseEpsPlus ε y.ofLp)
        (e (fun i ↦ F i z lam')) - Real.log ((nF : ℝ) + 1) / ε := by
    ext z; exact egoLseConstraint_def F ε z lam'
  rw [hfun]
  exact (((contDiff_lseEpsPlus_euclidean ε).of_le (by simp)).comp
    (e.contDiff.comp (contDiff_pi.mpr fun i ↦ hStd.contDiff_x_two i lam'))).sub contDiff_const

/-- Under `SatisfiesStandardConditions S F`, the spatial gradient
$(z, \lambda) \mapsto \nabla_z (\mathrm{egoLseConstraint}\ F\ \epsilon\ z\ \lambda)$ is jointly
$C^1$ (`root.tex:199`, `335`), using only $C^1$ joint regularity of $F$ and $C^1$ joint regularity
of $\partial F / \partial \bm x$. -/
theorem contDiff_grad_egoLseConstraint_joint {N M' nF : ℕ}
    {S : EuclideanSpace ℝ (Fin M') → Set (EuclideanSpace ℝ (Fin N))}
    {F : Fin nF → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M') → ℝ}
    (ε : ℝ) (hStd : SatisfiesStandardConditions S F) :
    ContDiff ℝ (1 : ℕ∞ω)
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M') ↦
        gradient (fun z ↦ egoLseConstraint F ε z p.2) p.1) := by
  let φ : EuclideanSpace ℝ (Fin nF) → ℝ := fun y ↦ lseEpsPlus ε y.ofLp
  let e : (Fin nF → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin nF) :=
    (EuclideanSpace.equiv (Fin nF) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let dualInv : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearMap
  have hφ_cd : ContDiff ℝ (∞ : ℕ∞ω) φ := contDiff_lseEpsPlus_euclidean ε
  have hφ_diff : ∀ y, DifferentiableAt ℝ φ y :=
    fun y ↦ (hφ_cd.differentiable (by decide)).differentiableAt
  have hF_vec : ContDiff ℝ (1 : ℕ∞ω)
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M') ↦
        e (fun i ↦ F i p.1 p.2)) :=
    e.contDiff.comp (contDiff_pi.mpr hStd.contDiff_fun)
  have hfun : (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M') ↦
      gradient (fun z ↦ egoLseConstraint F ε z p.2) p.1) =
      fun p ↦ dualInv (∑ k : Fin nF,
        (fderiv ℝ φ (e (fun i ↦ F i p.1 p.2)) (EuclideanSpace.single k (1 : ℝ))) •
          fderiv ℝ (fun z ↦ F k z p.2) p.1) := by
    funext p
    have hFz_diff : ∀ k : Fin nF, DifferentiableAt ℝ (fun z ↦ F k z p.2) p.1 := fun k ↦
      (((hStd.contDiff_fun k).comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by decide)).differentiableAt
    have hcomp_fd : HasFDerivAt (fun z ↦ egoLseConstraint F ε z p.2)
        ((fderiv ℝ φ (e (fun i ↦ F i p.1 p.2))).comp
          (e.comp (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (fun z ↦ F k z p.2) p.1))) p.1 := by
      have harg : HasFDerivAt (fun z ↦ e (fun k ↦ F k z p.2))
          (e.comp (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (fun z ↦ F k z p.2) p.1)) p.1 :=
        e.hasFDerivAt.comp p.1 (hasFDerivAt_pi.mpr fun k ↦ (hFz_diff k).hasFDerivAt)
      have hsub := ((hφ_diff (e (fun i ↦ F i p.1 p.2))).hasFDerivAt.comp p.1 harg).sub_const
        (Real.log ((nF : ℝ) + 1) / ε)
      have hEq : (fun x ↦ (φ ∘ fun z ↦ e (fun k ↦ F k z p.2)) x - Real.log ((nF : ℝ) + 1) / ε) =
          fun z ↦ egoLseConstraint F ε z p.2 := by
        ext z; exact (egoLseConstraint_def F ε z p.2).symm
      rwa [hEq] at hsub
    have hclm_eq :
        (fderiv ℝ φ (e (fun i ↦ F i p.1 p.2))).comp
            (e.comp (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (fun z ↦ F k z p.2) p.1)) =
          ∑ k : Fin nF,
            (fderiv ℝ φ (e (fun i ↦ F i p.1 p.2)) (EuclideanSpace.single k (1 : ℝ))) •
              fderiv ℝ (fun z ↦ F k z p.2) p.1 := by
      apply ContinuousLinearMap.ext
      intro v
      have hexp : e (fun k ↦ fderiv ℝ (fun z ↦ F k z p.2) p.1 v) =
          ∑ k : Fin nF, (fderiv ℝ (fun z ↦ F k z p.2) p.1 v) • EuclideanSpace.single k (1 : ℝ) := by
        ext i; simp [e, Finset.sum_apply, Pi.single_apply]
      have hpi : (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (fun z ↦ F k z p.2) p.1) v =
          fun k ↦ fderiv ℝ (fun z ↦ F k z p.2) p.1 v := rfl
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [hpi, hexp, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [gradient, hcomp_fd.fderiv, hclm_eq]
    rfl
  rw [hfun]
  refine dualInv.contDiff.comp (ContDiff.sum fun k _ ↦ ?_)
  have hcoeff : ContDiff ℝ (1 : ℕ∞ω)
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M') ↦
        fderiv ℝ φ (e (fun i ↦ F i p.1 p.2)) (EuclideanSpace.single k (1 : ℝ))) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp
      ((hφ_cd.fderiv_right (m := 1) (by decide)).comp hF_vec)
  exact hcoeff.smul (hStd.contDiff_fderiv_x k)

/-- Under Definition 2 (`SatisfiesStandardConditions`) for both the ego and unsafe set families,
the actual KKT residual map `lseDistKKTMap FE Fj ε` is $C^1$ everywhere (`root.tex:335-345`). -/
theorem contDiff_lseDistKKTMap {N ME Mj nFE nFj : ℕ}
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {Sbarj : EuclideanSpace ℝ (Fin Mj) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    (ε : ℝ) (hStdE : SatisfiesStandardConditions SE FE)
    (hStdj : SatisfiesStandardConditions Sbarj Fj) :
    ContDiff ℝ (1 : ℕ∞ω) (lseDistKKTMap FE Fj ε) := by
  let P := (EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj)) ×
    ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (Fin 2 → ℝ))
  have hlamE : ContDiff ℝ (1 : ℕ∞ω) (fun p : P ↦ p.1.1) := contDiff_fst.comp contDiff_fst
  have hlamj : ContDiff ℝ (1 : ℕ∞ω) (fun p : P ↦ p.1.2) := contDiff_snd.comp contDiff_fst
  have hzE : ContDiff ℝ (1 : ℕ∞ω) (fun p : P ↦ p.2.1.1) :=
    contDiff_fst.comp (contDiff_fst.comp contDiff_snd)
  have hzj : ContDiff ℝ (1 : ℕ∞ω) (fun p : P ↦ p.2.1.2) :=
    contDiff_snd.comp (contDiff_fst.comp contDiff_snd)
  have hmu0 : ContDiff ℝ (1 : ℕ∞ω) (fun p : P ↦ p.2.2 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff.comp
      (contDiff_snd.comp contDiff_snd)
  have hmu1 : ContDiff ℝ (1 : ℕ∞ω) (fun p : P ↦ p.2.2 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff.comp
      (contDiff_snd.comp contDiff_snd)
  have hgradE : ContDiff ℝ (1 : ℕ∞ω)
      (fun p : P ↦ gradient (fun z ↦ egoLseConstraint FE ε z p.1.1) p.2.1.1) :=
    (contDiff_grad_egoLseConstraint_joint ε hStdE).comp (hzE.prodMk hlamE)
  have hgradj : ContDiff ℝ (1 : ℕ∞ω)
      (fun p : P ↦ gradient (fun z ↦ unsafeLseConstraint Fj ε z p.1.2) p.2.1.2) := by
    have hEq : (fun p : P ↦ gradient (fun z ↦ unsafeLseConstraint Fj ε z p.1.2) p.2.1.2) =
        fun p : P ↦ gradient (fun z ↦ egoLseConstraint Fj ε z p.1.2) p.2.1.2 := by
      ext p i; simp [unsafeLseConstraint_eq_egoLseConstraint]
    rw [hEq]
    exact (contDiff_grad_egoLseConstraint_joint ε hStdj).comp (hzj.prodMk hlamj)
  have hconE : ContDiff ℝ (1 : ℕ∞ω) (fun p : P ↦ egoLseConstraint FE ε p.2.1.1 p.1.1) :=
    (contDiff_egoLseConstraint_joint ε hStdE).comp (hzE.prodMk hlamE)
  have hconj : ContDiff ℝ (1 : ℕ∞ω) (fun p : P ↦ unsafeLseConstraint Fj ε p.2.1.2 p.1.2) := by
    have hEq : (fun p : P ↦ unsafeLseConstraint Fj ε p.2.1.2 p.1.2) =
        fun p : P ↦ egoLseConstraint Fj ε p.2.1.2 p.1.2 := by
      ext p; exact unsafeLseConstraint_eq_egoLseConstraint Fj ε p.2.1.2 p.1.2
    rw [hEq]
    exact (contDiff_egoLseConstraint_joint ε hStdj).comp (hzj.prodMk hlamj)
  have hcomp1 : ContDiff ℝ (1 : ℕ∞ω)
      (fun p : P ↦ p.2.1.1 - p.2.1.2 + p.2.2 0 •
        gradient (fun z ↦ egoLseConstraint FE ε z p.1.1) p.2.1.1) :=
    (hzE.sub hzj).add (hmu0.smul hgradE)
  have hcomp2 : ContDiff ℝ (1 : ℕ∞ω)
      (fun p : P ↦ p.2.1.2 - p.2.1.1 + p.2.2 1 •
        gradient (fun z ↦ unsafeLseConstraint Fj ε z p.1.2) p.2.1.2) :=
    (hzj.sub hzE).add (hmu1.smul hgradj)
  have hcomp3 : ContDiff ℝ (1 : ℕ∞ω)
      (fun p : P ↦ ![p.2.2 0 * egoLseConstraint FE ε p.2.1.1 p.1.1,
        p.2.2 1 * unsafeLseConstraint Fj ε p.2.1.2 p.1.2]) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hmu0.mul hconE
    · exact hmu1.mul hconj
  have hfun : lseDistKKTMap FE Fj ε = fun p : P ↦
      ((p.2.1.1 - p.2.1.2 + p.2.2 0 •
          gradient (fun z ↦ egoLseConstraint FE ε z p.1.1) p.2.1.1,
        p.2.1.2 - p.2.1.1 + p.2.2 1 •
          gradient (fun z ↦ unsafeLseConstraint Fj ε z p.1.2) p.2.1.2),
       ![p.2.2 0 * egoLseConstraint FE ε p.2.1.1 p.1.1,
         p.2.2 1 * unsafeLseConstraint Fj ε p.2.1.2 p.1.2]) := by
    funext ⟨⟨lE, lj⟩, ⟨⟨zE, zj⟩, mu⟩⟩
    exact lseDistKKTMap_def FE Fj ε lE lj zE zj mu
  rw [hfun]
  exact (hcomp1.prodMk hcomp2).prodMk hcomp3

/-! ## 2. End-to-End Theorem 2: Invertibility of $D_\nu \mathcal{G}$ (`root.tex:356-412`) -/

private lemma fderiv_gradient_apply_ofLp {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : ContDiff ℝ (2 : ℕ∞ω) g) (x v : EuclideanSpace ℝ (Fin N)) (a : Fin N) :
    (fderiv ℝ (gradient g) x v).ofLp a = (Optimization.hessianMat g x *ᵥ v.ofLp) a := by
  let dualInv : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearMap
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ g) x :=
    ((hg.fderiv_right (m := 1) (by decide)).differentiable (by decide)).differentiableAt
  have hgrad_fd : HasFDerivAt (gradient g) (dualInv.comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    dualInv.hasFDerivAt.comp x hfd_diff.hasFDerivAt
  rw [hgrad_fd.fderiv, ContinuousLinearMap.comp_apply]
  have hcoord : (dualInv (fderiv ℝ (fderiv ℝ g) x v)).ofLp a =
      fderiv ℝ (fderiv ℝ g) x v (EuclideanSpace.single a (1 : ℝ)) := by
    have hinner : ⟪dualInv (fderiv ℝ (fderiv ℝ g) x v), EuclideanSpace.single a (1 : ℝ)⟫ =
        fderiv ℝ (fderiv ℝ g) x v (EuclideanSpace.single a (1 : ℝ)) :=
      InnerProductSpace.toDual_symm_apply
    rw [← hinner]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [hcoord]
  have hv_sum : v = ∑ b : Fin N, v.ofLp b • EuclideanSpace.single b (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv_sum]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Optimization.hessianMat_apply]
  exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

/-- Canonical coordinate equivalence identifying the primal-dual variable
$\bm \nu = ((\bm z_E, \bm z_j), \bm \mu)$ with $\mathbb{R}^{(N+N) + 2}$. -/
def lseDistNuEquiv (N : ℕ) :
    ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (Fin 2 → ℝ)) ≃L[ℝ]
      (Fin (N + N) ⊕ Fin 2 → ℝ) where
  toFun nu := Sum.elim (fun k ↦ Sum.elim nu.1.1.ofLp nu.1.2.ofLp (finSumFinEquiv.symm k)) nu.2
  invFun v :=
    ((WithLp.toLp 2 (fun i ↦ v (Sum.inl (finSumFinEquiv (Sum.inl i)))),
      WithLp.toLp 2 (fun i ↦ v (Sum.inl (finSumFinEquiv (Sum.inr i))))),
     fun i ↦ v (Sum.inr i))
  map_add' x y := by
    ext (k | i)
    · cases h : finSumFinEquiv.symm k <;> simp [h]
    · rfl
  map_smul' c x := by
    ext (k | i)
    · cases h : finSumFinEquiv.symm k <;> simp [h]
    · rfl
  left_inv nu := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · ext i; simp only [Sum.elim_inl, Equiv.symm_apply_apply]
    · ext i; simp only [Sum.elim_inl, Equiv.symm_apply_apply, Sum.elim_inr]
    · ext i; rfl
  right_inv v := by
    ext (k | i)
    · cases h : finSumFinEquiv.symm k with
      | inl i =>
        have hk : finSumFinEquiv (Sum.inl i) = k := by
          rw [← h]; exact finSumFinEquiv.apply_symm_apply k
        simp only [Sum.elim_inl, h, hk]
      | inr i =>
        have hk : finSumFinEquiv (Sum.inr i) = k := by
          rw [← h]; exact finSumFinEquiv.apply_symm_apply k
        simp only [Sum.elim_inl, h, Sum.elim_inr, hk]
    · rfl
  continuous_toFun := by
    refine continuous_pi fun s ↦ ?_
    cases s with
    | inl k =>
      cases h : finSumFinEquiv.symm k with
      | inl i =>
        simp only [Sum.elim_inl, h]
        exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp
          (continuous_fst.comp continuous_fst)
      | inr i =>
        simp only [Sum.elim_inl, h, Sum.elim_inr]
        exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp
          (continuous_snd.comp continuous_fst)
    | inr i =>
      exact (continuous_apply i).comp continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.prodMk ?_ ?_) (continuous_pi fun i ↦ continuous_apply _)
    · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_apply _)
    · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_apply _)

/-- Matrix representation of the partial Fréchet derivative
$D_\nu \mathcal{G}(\bm \theta, \bm \nu)$ of `lseDistKKTMap`: under `lseDistNuEquiv N`, it equals
multiplication by the block KKT Jacobian matrix `kktJacobianNu` built from the actual Hessians
`Optimization.hessianMat` and gradients `gradient` (`root.tex:365-387`). -/
theorem fderiv_lseDistKKTMap_nu_eq_matrix {N ME Mj nFE nFj : ℕ}
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {Sbarj : EuclideanSpace ℝ (Fin Mj) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    (ε : ℝ) (lamE : EuclideanSpace ℝ (Fin ME)) (lamj : EuclideanSpace ℝ (Fin Mj))
    (zE zj : EuclideanSpace ℝ (Fin N)) (mu : Fin 2 → ℝ)
    (hStdE : SatisfiesStandardConditions SE FE)
    (hStdj : SatisfiesStandardConditions Sbarj Fj)
    (dnu : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (Fin 2 → ℝ)) :
    lseDistNuEquiv N
        ((fderiv ℝ (lseDistKKTMap FE Fj ε) ((lamE, lamj), ((zE, zj), mu)) ∘L
          ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj))
            ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (Fin 2 → ℝ))) dnu) =
      kktJacobianNu
        ((lseDistKKTBlockA
          (Optimization.hessianMat (fun w ↦ egoLseConstraint FE ε w lamE) zE)
          (Optimization.hessianMat (fun w ↦ unsafeLseConstraint Fj ε w lamj) zj)
          (mu 0) (mu 1)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
        ((lseDistKKTBlockB
          (gradient (fun w ↦ egoLseConstraint FE ε w lamE) zE).ofLp
          (gradient (fun w ↦ unsafeLseConstraint Fj ε w lamj) zj).ofLp).submatrix
            id finSumFinEquiv.symm)
        mu ![egoLseConstraint FE ε zE lamE, unsafeLseConstraint Fj ε zj lamj] *ᵥ
      lseDistNuEquiv N dnu := by
  let gE : EuclideanSpace ℝ (Fin N) → ℝ := fun w ↦ egoLseConstraint FE ε w lamE
  let gj : EuclideanSpace ℝ (Fin N) → ℝ := fun w ↦ unsafeLseConstraint Fj ε w lamj
  have hgE_cd : ContDiff ℝ (2 : ℕ∞ω) gE := contDiff_egoLseConstraint_x_two ε lamE hStdE
  have hgj_cd : ContDiff ℝ (2 : ℕ∞ω) gj := by
    have hEq : gj = fun w ↦ egoLseConstraint Fj ε w lamj := by
      ext w; exact unsafeLseConstraint_eq_egoLseConstraint Fj ε w lamj
    rw [hEq]
    exact contDiff_egoLseConstraint_x_two ε lamj hStdj
  have hG_diff : DifferentiableAt ℝ (lseDistKKTMap FE Fj ε) ((lamE, lamj), ((zE, zj), mu)) :=
    ((contDiff_lseDistKKTMap ε hStdE hStdj).differentiable (by decide)).differentiableAt
  let Nu := (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (Fin 2 → ℝ)
  have hslice_fd : HasFDerivAt (fun nu : Nu ↦ lseDistKKTMap FE Fj ε ((lamE, lamj), nu))
      (fderiv ℝ (lseDistKKTMap FE Fj ε) ((lamE, lamj), ((zE, zj), mu)) ∘L
        ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj)) Nu)
      ((zE, zj), mu) := by
    have hinj : HasFDerivAt (fun nu : Nu ↦ ((lamE, lamj), nu))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj)) Nu)
        ((zE, zj), mu) := (hasFDerivAt_const (lamE, lamj) _).prodMk (hasFDerivAt_id _)
    exact hG_diff.hasFDerivAt.comp ((zE, zj), mu) hinj
  let pzE : Nu →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let pzj : Nu →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let pmu0 : Nu →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
    (ContinuousLinearMap.snd ℝ _ _)
  let pmu1 : Nu →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
    (ContinuousLinearMap.snd ℝ _ _)
  have hgradE_diff : DifferentiableAt ℝ (gradient gE) zE := by
    let dualInv : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearMap
    exact dualInv.differentiableAt.comp zE
      (((hgE_cd.fderiv_right (m := 1) (by decide)).differentiable (by decide)).differentiableAt)
  have hgradj_diff : DifferentiableAt ℝ (gradient gj) zj := by
    let dualInv : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearMap
    exact dualInv.differentiableAt.comp zj
      (((hgj_cd.fderiv_right (m := 1) (by decide)).differentiable (by decide)).differentiableAt)
  have hgE_diff : DifferentiableAt ℝ gE zE := (hgE_cd.differentiable (by decide)).differentiableAt
  have hgj_diff : DifferentiableAt ℝ gj zj := (hgj_cd.differentiable (by decide)).differentiableAt
  have hc1 : HasFDerivAt
      (fun nu : Nu ↦ nu.1.1 - nu.1.2 + nu.2 0 • gradient gE nu.1.1)
      ((pzE - pzj) +
        (mu 0 • ((fderiv ℝ (gradient gE) zE).comp pzE) + pmu0.smulRight (gradient gE zE)))
      ((zE, zj), mu) := by
    have h1 := pzE.hasFDerivAt (x := ((zE, zj), mu)) |>.sub (pzj.hasFDerivAt (x := ((zE, zj), mu)))
    have h2 := (pmu0.hasFDerivAt (x := ((zE, zj), mu))).smul
      (hgradE_diff.hasFDerivAt.comp ((zE, zj), mu) (pzE.hasFDerivAt (x := ((zE, zj), mu))))
    exact h1.add h2
  have hc2 : HasFDerivAt
      (fun nu : Nu ↦ nu.1.2 - nu.1.1 + nu.2 1 • gradient gj nu.1.2)
      ((pzj - pzE) +
        (mu 1 • ((fderiv ℝ (gradient gj) zj).comp pzj) + pmu1.smulRight (gradient gj zj)))
      ((zE, zj), mu) := by
    have h1 := pzj.hasFDerivAt (x := ((zE, zj), mu)) |>.sub (pzE.hasFDerivAt (x := ((zE, zj), mu)))
    have h2 := (pmu1.hasFDerivAt (x := ((zE, zj), mu))).smul
      (hgradj_diff.hasFDerivAt.comp ((zE, zj), mu) (pzj.hasFDerivAt (x := ((zE, zj), mu))))
    exact h1.add h2
  have hc30 : HasFDerivAt (fun nu : Nu ↦ nu.2 0 * gE nu.1.1)
      (mu 0 • ((fderiv ℝ gE zE).comp pzE) + gE zE • pmu0) ((zE, zj), mu) := by
    have hp : HasFDerivAt (fun nu : Nu ↦ nu.2 0) pmu0 ((zE, zj), mu) := pmu0.hasFDerivAt
    have hg : HasFDerivAt (fun nu : Nu ↦ gE nu.1.1) ((fderiv ℝ gE zE).comp pzE) ((zE, zj), mu) :=
      (show HasFDerivAt gE (fderiv ℝ gE zE) (pzE ((zE, zj), mu)) from hgE_diff.hasFDerivAt).comp
        ((zE, zj), mu) (pzE.hasFDerivAt (x := ((zE, zj), mu)))
    exact hp.mul hg
  have hc31 : HasFDerivAt (fun nu : Nu ↦ nu.2 1 * gj nu.1.2)
      (mu 1 • ((fderiv ℝ gj zj).comp pzj) + gj zj • pmu1) ((zE, zj), mu) := by
    have hp : HasFDerivAt (fun nu : Nu ↦ nu.2 1) pmu1 ((zE, zj), mu) := pmu1.hasFDerivAt
    have hg : HasFDerivAt (fun nu : Nu ↦ gj nu.1.2) ((fderiv ℝ gj zj).comp pzj) ((zE, zj), mu) :=
      (show HasFDerivAt gj (fderiv ℝ gj zj) (pzj ((zE, zj), mu)) from hgj_diff.hasFDerivAt).comp
        ((zE, zj), mu) (pzj.hasFDerivAt (x := ((zE, zj), mu)))
    exact hp.mul hg
  let df3 : Fin 2 → Nu →L[ℝ] ℝ :=
    ![mu 0 • ((fderiv ℝ gE zE).comp pzE) + gE zE • pmu0,
      mu 1 • ((fderiv ℝ gj zj).comp pzj) + gj zj • pmu1]
  have hc3 : HasFDerivAt (fun nu : Nu ↦ ![nu.2 0 * gE nu.1.1, nu.2 1 * gj nu.1.2])
      (ContinuousLinearMap.pi df3) ((zE, zj), mu) := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · simpa [df3] using hc30
    · simpa [df3] using hc31
  have hDirect : HasFDerivAt (fun nu : Nu ↦ lseDistKKTMap FE Fj ε ((lamE, lamj), nu))
      ((((pzE - pzj) +
          (mu 0 • ((fderiv ℝ (gradient gE) zE).comp pzE) +
            pmu0.smulRight (gradient gE zE))).prod
        ((pzj - pzE) +
          (mu 1 • ((fderiv ℝ (gradient gj) zj).comp pzj) +
            pmu1.smulRight (gradient gj zj)))).prod
      (ContinuousLinearMap.pi df3))
      ((zE, zj), mu) := by
    have hfun : (fun nu : Nu ↦ lseDistKKTMap FE Fj ε ((lamE, lamj), nu)) =
        fun nu ↦ ((nu.1.1 - nu.1.2 + nu.2 0 • gradient gE nu.1.1,
          nu.1.2 - nu.1.1 + nu.2 1 • gradient gj nu.1.2),
          ![nu.2 0 * gE nu.1.1, nu.2 1 * gj nu.1.2]) := by
      funext nu; exact lseDistKKTMap_def FE Fj ε lamE lamj nu.1.1 nu.1.2 nu.2
    rw [hfun]
    exact (hc1.prodMk hc2).prodMk hc3
  have hEqCLM := hslice_fd.unique hDirect
  rw [hEqCLM]
  set HE := Optimization.hessianMat gE zE
  set Hj := Optimization.hessianMat gj zj
  have hpzE : pzE dnu = dnu.1.1 := rfl
  have hpzj : pzj dnu = dnu.1.2 := rfl
  have hpmu0 : pmu0 dnu = dnu.2 0 := rfl
  have hpmu1 : pmu1 dnu = dnu.2 1 := rfl
  ext (k | i)
  · cases hk : finSumFinEquiv.symm k with
    | inl a =>
      have hLHS : lseDistNuEquiv N
          ((((pzE - pzj) + (mu 0 • ((fderiv ℝ (gradient gE) zE).comp pzE) +
              pmu0.smulRight (gradient gE zE))).prod
            ((pzj - pzE) + (mu 1 • ((fderiv ℝ (gradient gj) zj).comp pzj) +
              pmu1.smulRight (gradient gj zj)))).prod
          (ContinuousLinearMap.pi df3) dnu) (Sum.inl k) =
          dnu.1.1.ofLp a - dnu.1.2.ofLp a +
            mu 0 * (HE *ᵥ dnu.1.1.ofLp) a + dnu.2 0 * (gradient gE zE).ofLp a := by
        simp only [lseDistNuEquiv, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, hk, ContinuousLinearMap.prod_apply,
          add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.smulRight_apply, hpzE, hpzj, hpmu0, PiLp.add_apply,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, fderiv_gradient_apply_ofLp hgE_cd, HE]
        ring
      have hsum1 : ∑ x : Fin (N + N),
          lseDistKKTBlockA HE Hj (mu 0) (mu 1) (Sum.inl a) (finSumFinEquiv.symm x) *
            Sum.elim dnu.1.1.ofLp dnu.1.2.ofLp (finSumFinEquiv.symm x) =
          dnu.1.1.ofLp a - dnu.1.2.ofLp a + mu 0 * (HE *ᵥ dnu.1.1.ofLp) a := by
        rw [Equiv.sum_comp finSumFinEquiv.symm
          (fun s : Fin N ⊕ Fin N ↦ lseDistKKTBlockA HE Hj (mu 0) (mu 1) (Sum.inl a) s *
            Sum.elim dnu.1.1.ofLp dnu.1.2.ofLp s)]
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, lseDistKKTBlockA_def,
          distDiffHessianBlock_def, Matrix.add_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.one_apply, Matrix.neg_apply, Matrix.zero_apply,
          Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
          ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Finset.sum_neg_distrib, Finset.sum_const_zero, add_zero, Matrix.mulVec, dotProduct,
          Finset.mul_sum]
        have hmul : ∑ b : Fin N, mu 0 * HE a b * dnu.1.1.ofLp b =
            ∑ b : Fin N, mu 0 * (HE a b * dnu.1.1.ofLp b) :=
          Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hmul]; ring
      have hsum2 : ∑ x : Fin 2,
          lseDistKKTBlockB (gradient gE zE).ofLp (gradient gj zj).ofLp x (Sum.inl a) * dnu.2 x =
          dnu.2 0 * (gradient gE zE).ofLp a := by
        simp [Fin.sum_univ_two, mul_comm]
      rw [hLHS, kktJacobianNu_def, Matrix.fromBlocks_mulVec]
      simp only [lseDistNuEquiv, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.add_apply, Function.comp_apply,
        Sum.elim_inr, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.transpose_apply,
        id_eq, hk]
      change dnu.1.1.ofLp a - dnu.1.2.ofLp a + mu 0 * (HE *ᵥ dnu.1.1.ofLp) a +
          dnu.2 0 * (gradient gE zE).ofLp a =
        (∑ x : Fin (N + N),
          lseDistKKTBlockA HE Hj (mu 0) (mu 1) (Sum.inl a) (finSumFinEquiv.symm x) *
            Sum.elim dnu.1.1.ofLp dnu.1.2.ofLp (finSumFinEquiv.symm x)) +
        (∑ x : Fin 2,
          lseDistKKTBlockB (gradient gE zE).ofLp (gradient gj zj).ofLp x (Sum.inl a) * dnu.2 x)
      rw [hsum1, hsum2]
    | inr a =>
      have hLHS : lseDistNuEquiv N
          ((((pzE - pzj) + (mu 0 • ((fderiv ℝ (gradient gE) zE).comp pzE) +
              pmu0.smulRight (gradient gE zE))).prod
            ((pzj - pzE) + (mu 1 • ((fderiv ℝ (gradient gj) zj).comp pzj) +
              pmu1.smulRight (gradient gj zj)))).prod
          (ContinuousLinearMap.pi df3) dnu) (Sum.inl k) =
          dnu.1.2.ofLp a - dnu.1.1.ofLp a +
            mu 1 * (Hj *ᵥ dnu.1.2.ofLp) a + dnu.2 1 * (gradient gj zj).ofLp a := by
        simp only [lseDistNuEquiv, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr, hk,
          ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, hpzE, hpzj, hpmu1,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          fderiv_gradient_apply_ofLp hgj_cd, Hj]
        ring
      have hsum1 : ∑ x : Fin (N + N),
          lseDistKKTBlockA HE Hj (mu 0) (mu 1) (Sum.inr a) (finSumFinEquiv.symm x) *
            Sum.elim dnu.1.1.ofLp dnu.1.2.ofLp (finSumFinEquiv.symm x) =
          dnu.1.2.ofLp a - dnu.1.1.ofLp a + mu 1 * (Hj *ᵥ dnu.1.2.ofLp) a := by
        rw [Equiv.sum_comp finSumFinEquiv.symm
          (fun s : Fin N ⊕ Fin N ↦ lseDistKKTBlockA HE Hj (mu 0) (mu 1) (Sum.inr a) s *
            Sum.elim dnu.1.1.ofLp dnu.1.2.ofLp s)]
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, lseDistKKTBlockA_def,
          distDiffHessianBlock_def, Matrix.add_apply, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.neg_apply, Matrix.zero_apply,
          Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
          ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Finset.sum_neg_distrib, Finset.sum_const_zero, Matrix.mulVec, dotProduct,
          Finset.mul_sum]
        have hmul : ∑ b : Fin N, mu 1 * Hj a b * dnu.1.2.ofLp b =
            ∑ b : Fin N, mu 1 * (Hj a b * dnu.1.2.ofLp b) :=
          Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hmul]; ring
      have hsum2 : ∑ x : Fin 2,
          lseDistKKTBlockB (gradient gE zE).ofLp (gradient gj zj).ofLp x (Sum.inr a) * dnu.2 x =
          dnu.2 1 * (gradient gj zj).ofLp a := by
        simp [Fin.sum_univ_two, mul_comm]
      rw [hLHS, kktJacobianNu_def, Matrix.fromBlocks_mulVec]
      simp only [lseDistNuEquiv, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.add_apply, Function.comp_apply,
        Sum.elim_inr, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.transpose_apply,
        id_eq, hk]
      change dnu.1.2.ofLp a - dnu.1.1.ofLp a + mu 1 * (Hj *ᵥ dnu.1.2.ofLp) a +
          dnu.2 1 * (gradient gj zj).ofLp a =
        (∑ x : Fin (N + N),
          lseDistKKTBlockA HE Hj (mu 0) (mu 1) (Sum.inr a) (finSumFinEquiv.symm x) *
            Sum.elim dnu.1.1.ofLp dnu.1.2.ofLp (finSumFinEquiv.symm x)) +
        (∑ x : Fin 2,
          lseDistKKTBlockB (gradient gE zE).ofLp (gradient gj zj).ofLp x (Sum.inr a) * dnu.2 x)
      rw [hsum1, hsum2]
  · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · have hinnerE : fderiv ℝ gE zE dnu.1.1 =
          ∑ b : Fin N, (gradient gE zE).ofLp b * dnu.1.1.ofLp b := by
        have h : ⟪gradient gE zE, dnu.1.1⟫ = fderiv ℝ gE zE dnu.1.1 :=
          InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin N))
            (y := fderiv ℝ gE zE) (x := dnu.1.1)
        rw [← h, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        exact Finset.sum_congr rfl fun b _ ↦ by simp [mul_comm]
      rw [kktJacobianNu_def, Matrix.fromBlocks_mulVec]
      simp only [lseDistNuEquiv, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, Function.comp_apply, Sum.elim_inl,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, df3, Matrix.cons_val_zero,
        add_apply, smul_apply, ContinuousLinearMap.comp_apply, hpzE, hpmu0,
        smul_eq_mul, hinnerE, Pi.add_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Matrix.submatrix_apply, id_eq]
      change mu 0 * ∑ b : Fin N, (gradient gE zE).ofLp b * dnu.1.1.ofLp b + gE zE * dnu.2 0 =
        (∑ x : Fin (N + N),
          mu 0 * lseDistKKTBlockB (gradient gE zE).ofLp (gradient gj zj).ofLp 0
            (finSumFinEquiv.symm x) *
            Sum.elim dnu.1.1.ofLp dnu.1.2.ofLp (finSumFinEquiv.symm x)) +
        gE zE * dnu.2 0
      rw [Equiv.sum_comp finSumFinEquiv.symm
        (fun s : Fin N ⊕ Fin N ↦
          mu 0 * lseDistKKTBlockB (gradient gE zE).ofLp (gradient gj zj).ofLp 0 s *
            Sum.elim dnu.1.1.ofLp dnu.1.2.ofLp s)]
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, lseDistKKTBlockB_zero_inl,
        lseDistKKTBlockB_zero_inr, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    · have hinnerj : fderiv ℝ gj zj dnu.1.2 =
          ∑ b : Fin N, (gradient gj zj).ofLp b * dnu.1.2.ofLp b := by
        have h : ⟪gradient gj zj, dnu.1.2⟫ = fderiv ℝ gj zj dnu.1.2 :=
          InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin N))
            (y := fderiv ℝ gj zj) (x := dnu.1.2)
        rw [← h, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        exact Finset.sum_congr rfl fun b _ ↦ by simp [mul_comm]
      rw [kktJacobianNu_def, Matrix.fromBlocks_mulVec]
      simp only [lseDistNuEquiv, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, Function.comp_apply, Sum.elim_inl,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, df3, Matrix.cons_val_one,
        Matrix.cons_val_zero, add_apply, smul_apply, ContinuousLinearMap.comp_apply, hpzj, hpmu1,
        smul_eq_mul, hinnerj, Pi.add_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Matrix.submatrix_apply, id_eq]
      change mu 1 * ∑ b : Fin N, (gradient gj zj).ofLp b * dnu.1.2.ofLp b + gj zj * dnu.2 1 =
        (∑ x : Fin (N + N),
          mu 1 * lseDistKKTBlockB (gradient gE zE).ofLp (gradient gj zj).ofLp 1
            (finSumFinEquiv.symm x) *
            Sum.elim dnu.1.1.ofLp dnu.1.2.ofLp (finSumFinEquiv.symm x)) +
        gj zj * dnu.2 1
      rw [Equiv.sum_comp finSumFinEquiv.symm
        (fun s : Fin N ⊕ Fin N ↦
          mu 1 * lseDistKKTBlockB (gradient gE zE).ofLp (gradient gj zj).ofLp 1 s *
            Sum.elim dnu.1.1.ofLp dnu.1.2.ofLp s)]
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, lseDistKKTBlockB_one_inl,
        lseDistKKTBlockB_one_inr, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- **End-to-End Theorem 2** (`\label{thm:jacobian_inverse}`, `root.tex:356-412`): under
Definition 2 (`SatisfiesStandardConditions`), Assumption 3 (`HasFullColumnRank`), $\epsilon > 0$,
and disjoint overapproximated sets
$(S_E)_\epsilon^+(\bm \lambda_E) \cap (\overline{S}_j)_\epsilon^+(\bm \lambda_j) = \emptyset$,
there exist a unique optimal pair $(\bm z_E^*, \bm z_j^*)$ and positive Lagrange multipliers
$\mu_1^*, \mu_2^* > 0$ such that `lseDistKKTMap` vanishes at
$((\bm \lambda_E, \bm \lambda_j), ((\bm z_E^*, \bm z_j^*), [\mu_1^*, \mu_2^*]))$ and the partial
Fréchet derivative $D_\nu \mathcal{G}$ of `lseDistKKTMap` is invertible (`IsInvertible`). -/
theorem isInvertible_fderiv_lseDistKKTMap_of_standardConditions {N ME Mj nFE nFj : ℕ}
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {Sbarj : EuclideanSpace ℝ (Fin Mj) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} (hε : 0 < ε)
    {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    (hStdE : SatisfiesStandardConditions SE FE)
    (hStdj : SatisfiesStandardConditions Sbarj Fj)
    (hRankE : ∀ x : EuclideanSpace ℝ (Fin N), HasFullColumnRank (spatialJacobianMatrix FE x lamE))
    (hRankj : ∀ x : EuclideanSpace ℝ (Fin N), HasFullColumnRank (spatialJacobianMatrix Fj x lamj))
    (hDisj : Disjoint (lseOverapproxSet FE ε lamE) (lseOverapproxSet Fj ε lamj)) :
    ∃ (zEStar zjStar : EuclideanSpace ℝ (Fin N)) (mu1 mu2 : ℝ),
      IsLseDistOptimalPair FE Fj ε lamE lamj zEStar zjStar ∧
      0 < mu1 ∧ 0 < mu2 ∧
      egoLseConstraint FE ε zEStar lamE = 0 ∧
      unsafeLseConstraint Fj ε zjStar lamj = 0 ∧
      lseDistKKTMap FE Fj ε ((lamE, lamj), ((zEStar, zjStar), ![mu1, mu2])) = 0 ∧
      (fderiv ℝ (lseDistKKTMap FE Fj ε) ((lamE, lamj), ((zEStar, zjStar), ![mu1, mu2])) ∘L
        ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj))
          ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (Fin 2 → ℝ))).IsInvertible := by
  obtain ⟨zEStar, zjStar, hOpt⟩ :=
    exists_isLseDistOptimalPair_of_standardConditions hε lamE lamj hStdE hStdj
  obtain ⟨mu1, mu2, hmu1, hmu2, hActE, hActj, hZero, _⟩ :=
    exists_kkt_strictComplementarity_of_standardConditions hε hStdE hStdj hRankE hRankj hDisj hOpt
  refine ⟨zEStar, zjStar, mu1, mu2, hOpt, hmu1, hmu2, hActE, hActj, hZero, ?_⟩
  have hHE : (Optimization.hessianMat (fun w ↦ egoLseConstraint FE ε w lamE) zEStar).PosDef :=
    posDef_hessianMat_egoLseConstraint_of_standardConditions hε zEStar lamE hStdE (hRankE zEStar)
  have hHj : (Optimization.hessianMat (fun w ↦ unsafeLseConstraint Fj ε w lamj) zjStar).PosDef := by
    have hEq :
        (fun w ↦ unsafeLseConstraint Fj ε w lamj) = fun w ↦ egoLseConstraint Fj ε w lamj := by
      ext w; exact unsafeLseConstraint_eq_egoLseConstraint Fj ε w lamj
    rw [hEq]
    exact posDef_hessianMat_egoLseConstraint_of_standardConditions hε zjStar lamj hStdj
      (hRankj zjStar)
  have hStat1 : (zEStar - zjStar) +
      mu1 • gradient (fun w ↦ egoLseConstraint FE ε w lamE) zEStar = 0 := by
    simpa [lseDistKKTMap_def] using congr_arg (fun x ↦ x.1.1) hZero
  have hStat2 : (zjStar - zEStar) +
      mu2 • gradient (fun w ↦ unsafeLseConstraint Fj ε w lamj) zjStar = 0 := by
    simpa [lseDistKKTMap_def] using congr_arg (fun x ↦ x.1.2) hZero
  rcases mem_lseDistFeasibleSet_iff.mp (isLseDistOptimalPair_iff.mp hOpt).1 with ⟨hzE, hzj⟩
  obtain ⟨_, _, _, hgE_ne, hgj_ne⟩ :=
    mu_pos_and_grad_ne_zero_of_kkt_disjoint hzE hzj hDisj hmu1.le hmu2.le hStat1 hStat2
  have hgE_ofLp : (gradient (fun w ↦ egoLseConstraint FE ε w lamE) zEStar).ofLp ≠ 0 := by
    intro h0; apply hgE_ne; ext i; exact congr_fun h0 i
  have hgj_ofLp : (gradient (fun w ↦ unsafeLseConstraint Fj ε w lamj) zjStar).ofLp ≠ 0 := by
    intro h0; apply hgj_ne; ext i; exact congr_fun h0 i
  set M := kktJacobianNu
    ((lseDistKKTBlockA
      (Optimization.hessianMat (fun w ↦ egoLseConstraint FE ε w lamE) zEStar)
      (Optimization.hessianMat (fun w ↦ unsafeLseConstraint Fj ε w lamj) zjStar)
      mu1 mu2).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
    ((lseDistKKTBlockB
      (gradient (fun w ↦ egoLseConstraint FE ε w lamE) zEStar).ofLp
      (gradient (fun w ↦ unsafeLseConstraint Fj ε w lamj) zjStar).ofLp).submatrix
        id finSumFinEquiv.symm)
    ![mu1, mu2] 0
  have hM_unit : IsUnit M := isUnit_kktJacobianNu_lseDist hHE hHj hmu1 hmu2 hgE_ofLp hgj_ofLp
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_unit
  let ML : (Fin (N + N) ⊕ Fin 2 → ℝ) ≃ₗ[ℝ] (Fin (N + N) ⊕ Fin 2 → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' M) (Matrix.toLin' M⁻¹)
      (LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_det, Matrix.one_mulVec])
      (LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply]
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_det, Matrix.one_mulVec])
  let eNu := lseDistNuEquiv N
  let LEquiv : ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (Fin 2 → ℝ)) ≃L[ℝ]
      ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (Fin 2 → ℝ)) :=
    eNu.trans (ML.toContinuousLinearEquiv.trans eNu.symm)
  refine ⟨LEquiv, ?_⟩
  apply ContinuousLinearMap.ext
  intro dnu
  apply eNu.injective
  have hFval :
      ![egoLseConstraint FE ε zEStar lamE, unsafeLseConstraint Fj ε zjStar lamj] = 0 := by
    ext i; fin_cases i <;> simp [hActE, hActj]
  have hmat := fderiv_lseDistKKTMap_nu_eq_matrix ε lamE lamj zEStar zjStar ![mu1, mu2]
    hStdE hStdj dnu
  rw [hFval] at hmat
  change eNu (LEquiv dnu) = _
  rw [hmat]
  simp [LEquiv, ML, eNu, Matrix.toLin'_apply, M]

/-- **Counterexample to Literal Theorem 2** (`\label{thm:jacobian_inverse}`, `root.tex:356-412`,
`README.md#formalization-notes` §2): when only the unapproximated sets $S_E(\bm \lambda_E)$ and
$\overline{S}_j(\bm \lambda_j)$ are disjoint (while their $\epsilon$-overapproximations overlap),
there exists an optimal pair $(\bm z^*, \bm z^*)$ for Problem `\eqref{eq:LSE_min_dist_func}` with
$\mathcal{G}((\bm \lambda_E, \bm \lambda_j), ((\bm z^*, \bm z^*), [0, 0])) = 0$ such that for
every KKT multiplier $\bm \mu$ solving `lseDistKKTMap = 0` at $(\bm z^*, \bm z^*)$, the partial
Fréchet derivative $D_\nu \mathcal{G}$ is **not** invertible. -/
theorem not_invertible_fderiv_lseDistKKTMap_of_disjoint_orig_only :
    ∃ (FE : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (Fj : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (lamE lamj : EuclideanSpace ℝ (Fin 1)) (ε : ℝ)
      (zStar : EuclideanSpace ℝ (Fin 1)),
      0 < ε ∧
      SatisfiesStandardConditions (paramSublevelSet FE) FE ∧
      SatisfiesStandardConditions (paramSublevelSet Fj) Fj ∧
      (∀ x lam, HasFullColumnRank (spatialJacobianMatrix FE x lam)) ∧
      (∀ x lam, HasFullColumnRank (spatialJacobianMatrix Fj x lam)) ∧
      Disjoint (paramSublevelSet FE lamE) (paramSublevelSet Fj lamj) ∧
      IsLseDistOptimalPair FE Fj ε lamE lamj zStar zStar ∧
      lseDistKKTMap FE Fj ε ((lamE, lamj), ((zStar, zStar), ![0, 0])) = 0 ∧
      ∀ mu : Fin 2 → ℝ,
        lseDistKKTMap FE Fj ε ((lamE, lamj), ((zStar, zStar), mu)) = 0 →
          ¬ (fderiv ℝ (lseDistKKTMap FE Fj ε) ((lamE, lamj), ((zStar, zStar), mu)) ∘L
            ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
              ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
                (Fin 2 → ℝ))).IsInvertible := by
  obtain ⟨FE, Fj, lamE, lamj, ε, zStar, hε, hStdE, hStdj, hRankE, hRankj, hDisjOrig, hOpt,
    hZero0, _⟩ := not_strictComplementarity_of_disjoint_orig_only
  refine ⟨FE, Fj, lamE, lamj, ε, zStar, hε, hStdE, hStdj, hRankE, hRankj, hDisjOrig, hOpt,
    hZero0, fun mu hmu hInv ↦ ?_⟩
  have hmu0 : mu 0 = 0 := by
    by_contra hne
    have hComp0 : mu 0 * egoLseConstraint FE ε zStar lamE = 0 := by
      simpa [lseDistKKTMap_def] using congr_fun (congr_arg Prod.snd hmu) 0
    have hActE : egoLseConstraint FE ε zStar lamE = 0 := (mul_eq_zero.mp hComp0).resolve_left hne
    have hStat1 : mu 0 • gradient (fun z ↦ egoLseConstraint FE ε z lamE) zStar = 0 := by
      simpa [lseDistKKTMap_def] using congr_arg (fun p ↦ p.1.1) hmu
    obtain ⟨xE0, hxE0⟩ := exists_lseEpsPlus_lt_log_succ_div_eps_of_standard
      Nat.zero_lt_one hε lamE hStdE (fun x ↦ hRankE x lamE)
    have hgradE_ne : gradient (fun z ↦ egoLseConstraint FE ε z lamE) zStar ≠ 0 := by
      intro h0
      have hfd0 : fderiv ℝ (fun z ↦ egoLseConstraint FE ε z lamE) zStar = 0 := by
        simpa [gradient] using
          congr_arg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))) h0
      have hdiffE : DifferentiableAt ℝ (fun z ↦ egoLseConstraint FE ε z lamE) zStar :=
        ((contDiff_egoLseConstraint_x_two ε lamE hStdE).differentiable (by decide)).differentiableAt
      have hineq := fderiv_apply_sub_le_sub_of_convexOn (y := xE0)
        (convexOn_egoLseConstraint hε (fun i ↦ hStdE.convex_fun i lamE)) hdiffE
      rw [hfd0, zero_apply, hActE, sub_zero, egoLseConstraint_def] at hineq
      linarith
    exact hne ((smul_eq_zero.mp hStat1).resolve_right hgradE_ne)
  have hmu1 : mu 1 = 0 := by
    by_contra hne
    have hComp1 : mu 1 * unsafeLseConstraint Fj ε zStar lamj = 0 := by
      simpa [lseDistKKTMap_def] using congr_fun (congr_arg Prod.snd hmu) 1
    have hActj : unsafeLseConstraint Fj ε zStar lamj = 0 := (mul_eq_zero.mp hComp1).resolve_left hne
    have hStat2 : mu 1 • gradient (fun z ↦ unsafeLseConstraint Fj ε z lamj) zStar = 0 := by
      simpa [lseDistKKTMap_def] using congr_arg (fun p ↦ p.1.2) hmu
    obtain ⟨xj0, hxj0⟩ := exists_lseEpsPlus_lt_log_succ_div_eps_of_standard
      Nat.zero_lt_one hε lamj hStdj (fun x ↦ hRankj x lamj)
    have hgradj_ne : gradient (fun z ↦ unsafeLseConstraint Fj ε z lamj) zStar ≠ 0 := by
      intro h0
      have hfd0 : fderiv ℝ (fun z ↦ unsafeLseConstraint Fj ε z lamj) zStar = 0 := by
        simpa [gradient] using
          congr_arg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))) h0
      have hdiffj : DifferentiableAt ℝ (fun z ↦ unsafeLseConstraint Fj ε z lamj) zStar := by
        have hEq : (fun z ↦ unsafeLseConstraint Fj ε z lamj) =
            fun z ↦ egoLseConstraint Fj ε z lamj := by
          ext z; exact unsafeLseConstraint_eq_egoLseConstraint Fj ε z lamj
        rw [hEq]
        exact ((contDiff_egoLseConstraint_x_two ε lamj hStdj).differentiable
          (by decide)).differentiableAt
      have hineq := fderiv_apply_sub_le_sub_of_convexOn (y := xj0)
        (convexOn_unsafeLseConstraint hε (fun i ↦ hStdj.convex_fun i lamj)) hdiffj
      rw [hfd0, zero_apply, hActj, sub_zero, unsafeLseConstraint_def] at hineq
      linarith
    exact hne ((smul_eq_zero.mp hStat2).resolve_right hgradj_ne)
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let Nu := (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × (Fin 2 → ℝ)
  let v : Nu := ((e1, e1), 0)
  let γ : ℝ → Nu := fun s ↦ ((zStar + s • e1, zStar + s • e1), mu)
  have hγ_zero : γ 0 = ((zStar, zStar), mu) := by simp [γ]
  have hγ_deriv : HasDerivAt γ v 0 := by
    have hz : HasDerivAt (fun s : ℝ ↦ zStar + s • e1) e1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e1).const_add zStar
    exact (hz.prodMk hz).prodMk (hasDerivAt_const (0 : ℝ) mu)
  have hG_zero_ray : (fun s : ℝ ↦ lseDistKKTMap FE Fj ε ((lamE, lamj), γ s)) = fun _ ↦ 0 := by
    funext s
    rw [lseDistKKTMap_def]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp [hmu0]
    · simp [hmu1]
    · ext i; fin_cases i <;> simp [hmu0, hmu1]
  have hG_diff : DifferentiableAt ℝ (lseDistKKTMap FE Fj ε) ((lamE, lamj), ((zStar, zStar), mu)) :=
    ((contDiff_lseDistKKTMap ε hStdE hStdj).differentiable (by decide)).differentiableAt
  have hpair_deriv : HasDerivAt (fun s : ℝ ↦ ((lamE, lamj), γ s))
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) Nu v) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (lamE, lamj)).prodMk hγ_deriv
    exact h
  have hcomp_deriv : HasDerivAt (fun s : ℝ ↦ lseDistKKTMap FE Fj ε ((lamE, lamj), γ s))
      ((fderiv ℝ (lseDistKKTMap FE Fj ε) ((lamE, lamj), ((zStar, zStar), mu)) ∘L
        ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) Nu) v)
      0 := by
    have hfd : HasFDerivAt (lseDistKKTMap FE Fj ε)
        (fderiv ℝ (lseDistKKTMap FE Fj ε) ((lamE, lamj), ((zStar, zStar), mu)))
        ((lamE, lamj), γ 0) := by
      simpa [hγ_zero] using hG_diff.hasFDerivAt
    have hc := (hfd.comp (0 : ℝ) hpair_deriv.hasFDerivAt).hasDerivAt
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hc
  rw [hG_zero_ray] at hcomp_deriv
  have hker : (fderiv ℝ (lseDistKKTMap FE Fj ε) ((lamE, lamj), ((zStar, zStar), mu)) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) Nu) v = 0 :=
    hcomp_deriv.unique (hasDerivAt_const (0 : ℝ) 0)
  have hv_zero : v = 0 := by
    have h := congr_arg (fun T ↦ T v) hInv.inverse_comp_self
    rw [ContinuousLinearMap.comp_apply, hker, map_zero, ContinuousLinearMap.id_apply] at h
    exact h.symm
  have h := congr_arg (fun p : Nu ↦ p.1.1.ofLp 0) hv_zero
  simp [v, e1] at h

/-! ## 3. End-to-End Corollary 1: Differentiability of $d_\epsilon^+$ (`root.tex:414-421`) -/

private def pairSumEquivDiff (N : ℕ) :
    EuclideanSpace ℝ (Fin N ⊕ Fin N) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) where
  toFun z := (WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i)),
    WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inr i)))
  invFun p := WithLp.toLp 2 (Sum.elim p.1.ofLp p.2.ofLp)
  map_add' _ _ := by ext i <;> rfl
  map_smul' _ _ := by ext i <;> rfl
  left_inv z := by ext (i | i) <;> rfl
  right_inv p := by ext i <;> rfl
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl i)).continuous)
    · exact (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr i)).continuous)
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
    cases k with
    | inl i => exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp continuous_fst
    | inr i => exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp continuous_snd

private lemma isLseDistOptimalPair_of_kkt_zero {N ME Mj nFE nFj : ℕ}
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {Sbarj : EuclideanSpace ℝ (Fin Mj) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} (hε : 0 < ε)
    {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    {zE zj : EuclideanSpace ℝ (Fin N)} {mu : Fin 2 → ℝ}
    (hStdE : SatisfiesStandardConditions SE FE)
    (hStdj : SatisfiesStandardConditions Sbarj Fj)
    (hmu0 : 0 < mu 0) (hmu1 : 0 < mu 1)
    (hZero : lseDistKKTMap FE Fj ε ((lamE, lamj), ((zE, zj), mu)) = 0) :
    IsLseDistOptimalPair FE Fj ε lamE lamj zE zj := by
  have hStat1 : zE - zj + mu 0 • gradient (fun w ↦ egoLseConstraint FE ε w lamE) zE = 0 := by
    simpa [lseDistKKTMap_def] using congr_arg (fun x ↦ x.1.1) hZero
  have hStat2 : zj - zE + mu 1 • gradient (fun w ↦ unsafeLseConstraint Fj ε w lamj) zj = 0 := by
    simpa [lseDistKKTMap_def] using congr_arg (fun x ↦ x.1.2) hZero
  have hComp0 : mu 0 * egoLseConstraint FE ε zE lamE = 0 := by
    simpa [lseDistKKTMap_def] using congr_fun (congr_arg Prod.snd hZero) 0
  have hComp1 : mu 1 * unsafeLseConstraint Fj ε zj lamj = 0 := by
    simpa [lseDistKKTMap_def] using congr_fun (congr_arg Prod.snd hZero) 1
  have hActE : egoLseConstraint FE ε zE lamE = 0 := (mul_eq_zero.mp hComp0).resolve_left hmu0.ne'
  have hActj : unsafeLseConstraint Fj ε zj lamj = 0 := (mul_eq_zero.mp hComp1).resolve_left hmu1.ne'
  let e := pairSumEquivDiff N
  let fObj : EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ := fun z ↦ halfNormSubSq (e z).1 (e z).2
  let gCon : Fin 2 → EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ :=
    ![fun z ↦ egoLseConstraint FE ε (e z).1 lamE,
      fun z ↦ unsafeLseConstraint Fj ε (e z).2 lamj]
  let zStar : EuclideanSpace ℝ (Fin N ⊕ Fin N) := e.symm (zE, zj)
  have hzStar_e : e zStar = (zE, zj) := e.apply_symm_apply (zE, zj)
  have hinner_split : ∀ x y : EuclideanSpace ℝ (Fin N ⊕ Fin N),
      ⟪x, y⟫ = ⟪(e x).1, (e y).1⟫ + ⟪(e x).2, (e y).2⟫ := fun x y ↦ by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, e,
      pairSumEquivDiff]
  have hfObj_conv : ConvexOn ℝ Set.univ fObj := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hmap : e (a • x + b • y) = a • e x + b • e y := by simp
    change halfNormSubSq (e (a • x + b • y)).1 (e (a • x + b • y)).2 ≤ _
    rw [hmap]
    exact (convexOn_halfNormSubSq N).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hgCon_conv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (gCon i) := by
    intro i; fin_cases i
    · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have h1 : (e (a • x + b • y)).1 = a • (e x).1 + b • (e y).1 := by simp
      change egoLseConstraint FE ε (e (a • x + b • y)).1 lamE ≤ _
      rw [h1]
      exact (convexOn_egoLseConstraint hε (fun k ↦ hStdE.convex_fun k lamE)).2
        (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have h2 : (e (a • x + b • y)).2 = a • (e x).2 + b • (e y).2 := by simp
      change unsafeLseConstraint Fj ε (e (a • x + b • y)).2 lamj ≤ _
      rw [h2]
      exact (convexOn_unsafeLseConstraint hε (fun k ↦ hStdj.convex_fun k lamj)).2
        (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  let p1 : EuclideanSpace ℝ (Fin N ⊕ Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))).comp
      e.toContinuousLinearMap
  let p2 : EuclideanSpace ℝ (Fin N ⊕ Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))).comp
      e.toContinuousLinearMap
  let D : EuclideanSpace ℝ (Fin N ⊕ Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) := p1 - p2
  have hfObj_fderiv : HasFDerivAt fObj ((innerSL ℝ (zE - zj)).comp D) zStar := by
    have hD : HasFDerivAt (fun z ↦ (e z).1 - (e z).2) D zStar := D.hasFDerivAt
    have hinner := (hD.inner ℝ hD).const_smul (2 : ℝ)⁻¹
    have hfun : ((2 : ℝ)⁻¹ • fun t ↦ ⟪(e t).1 - (e t).2, (e t).1 - (e t).2⟫) = fObj := by
      ext z; simp [fObj]
    rw [hfun] at hinner
    refine hinner.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, innerSL_apply_apply, D, p1, p2, sub_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
      hzStar_e, real_inner_comm (zE - zj), smul_eq_mul]
    ring
  have hfObj_grad : gradient fObj zStar = e.symm (zE - zj, zj - zE) := by
    apply ext_inner_right ℝ
    intro v
    rw [gradient, InnerProductSpace.toDual_symm_apply, hfObj_fderiv.fderiv, hinner_split]
    simp only [ContinuousLinearMap.comp_apply, sub_apply, D, p1, p2,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
      innerSL_apply_apply, e.apply_symm_apply, inner_sub_right,
      show zj - zE = -(zE - zj) by abel, inner_neg_left]
    ring
  have hDiffE : DifferentiableAt ℝ (fun w ↦ egoLseConstraint FE ε w lamE) zE :=
    (((contDiff_egoLseConstraint_joint ε hStdE).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by decide)).differentiableAt
  have hDiffj : DifferentiableAt ℝ (fun w ↦ unsafeLseConstraint Fj ε w lamj) zj := by
    have hEq :
        (fun w ↦ unsafeLseConstraint Fj ε w lamj) = fun w ↦ egoLseConstraint Fj ε w lamj := by
      ext w; exact unsafeLseConstraint_eq_egoLseConstraint Fj ε w lamj
    rw [hEq]
    exact (((contDiff_egoLseConstraint_joint ε hStdj).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by decide)).differentiableAt
  have hg0_fderiv : HasFDerivAt (gCon 0)
      ((fderiv ℝ (fun w ↦ egoLseConstraint FE ε w lamE) zE).comp p1) zStar :=
    (show HasFDerivAt (fun w ↦ egoLseConstraint FE ε w lamE)
        (fderiv ℝ (fun w ↦ egoLseConstraint FE ε w lamE) zE) (p1 zStar) from by
        simpa [p1, hzStar_e] using hDiffE.hasFDerivAt).comp zStar (p1.hasFDerivAt (x := zStar))
  have hg1_fderiv : HasFDerivAt (gCon 1)
      ((fderiv ℝ (fun w ↦ unsafeLseConstraint Fj ε w lamj) zj).comp p2) zStar :=
    (show HasFDerivAt (fun w ↦ unsafeLseConstraint Fj ε w lamj)
        (fderiv ℝ (fun w ↦ unsafeLseConstraint Fj ε w lamj) zj) (p2 zStar) from by
        simpa [p2, hzStar_e] using hDiffj.hasFDerivAt).comp zStar (p2.hasFDerivAt (x := zStar))
  have hg0_grad : gradient (gCon 0) zStar =
      e.symm (gradient (fun w ↦ egoLseConstraint FE ε w lamE) zE, 0) := by
    apply ext_inner_right ℝ
    intro v
    rw [gradient, InnerProductSpace.toDual_symm_apply, hg0_fderiv.fderiv, hinner_split]
    simp only [e.apply_symm_apply, inner_zero_left, add_zero, ContinuousLinearMap.comp_apply, p1,
      ContinuousLinearMap.coe_fst', ContinuousLinearEquiv.coe_coe]
    rw [← InnerProductSpace.toDual_symm_apply, ← gradient]
  have hg1_grad : gradient (gCon 1) zStar =
      e.symm (0, gradient (fun w ↦ unsafeLseConstraint Fj ε w lamj) zj) := by
    apply ext_inner_right ℝ
    intro v
    rw [gradient, InnerProductSpace.toDual_symm_apply, hg1_fderiv.fderiv, hinner_split]
    simp only [e.apply_symm_apply, inner_zero_left, zero_add, ContinuousLinearMap.comp_apply, p2,
      ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe]
    rw [← InnerProductSpace.toDual_symm_apply, ← gradient]
  have hkkt : Optimization.IsStdKKT Set.univ fObj gCon
      (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N) →L[ℝ] EuclideanSpace ℝ (Fin 0)) 0 zStar mu 0 := by
    rw [Optimization.isStdKKT_iff]
    refine ⟨Set.mem_univ _, by simp, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i
      · simp [gCon, hzStar_e, hActE]
      · simp [gCon, hzStar_e, hActj]
    · fin_cases i
      · exact hmu0.le
      · exact hmu1.le
    · fin_cases i
      · simp [gCon, hzStar_e, hActE]
      · simp [gCon, hzStar_e, hActj]
    · apply e.injective
      simp only [Fin.sum_univ_two, hfObj_grad, hg0_grad, hg1_grad, map_zero, map_add, map_smul,
        e.apply_symm_apply]
      refine Prod.ext ?_ ?_ <;> simp [hStat1, hStat2]
  have hmin := hkkt.isMinOn hfObj_conv hgCon_conv hfObj_fderiv.differentiableAt (fun i ↦ by
    fin_cases i
    · exact hg0_fderiv.differentiableAt
    · exact hg1_fderiv.differentiableAt)
  rw [isLseDistOptimalPair_iff, mem_lseDistFeasibleSet_iff]
  refine ⟨⟨egoLseConstraint_nonpos_iff.mp hActE.le,
      unsafeLseConstraint_nonpos_iff.mp hActj.le⟩, fun p hp ↦ ?_⟩
  rcases mem_lseDistFeasibleSet_iff.mp hp with ⟨hpE, hpj⟩
  have hy_mem : e.symm p ∈ Optimization.stdConvexFeasibleSet Set.univ gCon
      (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N) →L[ℝ] EuclideanSpace ℝ (Fin 0)) 0 := by
    rw [Optimization.mem_stdConvexFeasibleSet_iff, Optimization.isStdConvexFeasible_iff]
    refine ⟨Set.mem_univ _, fun i ↦ ?_, by simp⟩
    fin_cases i
    · simpa [gCon, e.apply_symm_apply, egoLseConstraint_nonpos_iff] using hpE
    · simpa [gCon, e.apply_symm_apply, unsafeLseConstraint_nonpos_iff] using hpj
  have hle := hmin hy_mem
  simpa [fObj, hzStar_e, e.apply_symm_apply] using hle

/-- **Local $C^1$ KKT Solution Map for Problem `\eqref{eq:LSE_min_dist_func}`**
(combining Theorem 1 and Theorem 2, `root.tex:335-421`): under Definition 2, Assumption 3,
$\epsilon > 0$, and disjoint overapproximations at $(\bm \lambda_E, \bm \lambda_j)$, there exist
an open neighborhood $Q$ of $(\bm \lambda_E, \bm \lambda_j)$ and a $C^1$ localization
$\bm \nu(\bm \theta) = ((\bm z_E(\bm \theta), \bm z_j(\bm \theta)), \bm \mu(\bm \theta))$ such
that for every $\bm \theta = (\bm \lambda_E', \bm \lambda_j') \in Q$, $(\bm z_E(\bm \theta),
\bm z_j(\bm \theta))$ is an optimal pair and
$d_\epsilon^+(\bm \lambda_E', \bm \lambda_j') = \frac{1}{2} \|\bm z_E(\bm \theta) -
\bm z_j(\bm \theta)\|_2^2$. -/
theorem exists_contDiff_kkt_localization_lseDist {N ME Mj nFE nFj : ℕ}
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {Sbarj : EuclideanSpace ℝ (Fin Mj) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} (hε : 0 < ε)
    {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    (hStdE : SatisfiesStandardConditions SE FE)
    (hStdj : SatisfiesStandardConditions Sbarj Fj)
    (hRankE : ∀ x : EuclideanSpace ℝ (Fin N), HasFullColumnRank (spatialJacobianMatrix FE x lamE))
    (hRankj : ∀ x : EuclideanSpace ℝ (Fin N), HasFullColumnRank (spatialJacobianMatrix Fj x lamj))
    (hDisj : Disjoint (lseOverapproxSet FE ε lamE) (lseOverapproxSet Fj ε lamj)) :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj)))
      (nu : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) →
        (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (Fin 2 → ℝ)),
      IsOpen Q ∧ (lamE, lamj) ∈ Q ∧ ContDiffAt ℝ (1 : ℕ∞ω) nu (lamE, lamj) ∧
      ∀ p ∈ Q,
        IsLseDistOptimalPair FE Fj ε p.1 p.2 (nu p).1.1 (nu p).1.2 ∧
        lseMinSqDist FE Fj ε p.1 p.2 = halfNormSubSq (nu p).1.1 (nu p).1.2 := by
  obtain ⟨zEStar, zjStar, mu1, mu2, _, hmu1, hmu2, _, _, hZero, hInv⟩ :=
    isInvertible_fderiv_lseDistKKTMap_of_standardConditions hε hStdE hStdj hRankE hRankj hDisj
  have hG_cd : ContDiffAt ℝ (1 : ℕ∞ω) (lseDistKKTMap FE Fj ε)
      ((lamE, lamj), ((zEStar, zjStar), ![mu1, mu2])) :=
    (contDiff_lseDistKKTMap ε hStdE hStdj).contDiffAt
  obtain ⟨Q0, _, nu, hQ0_open, _, hmem_Q0, _, hnu0, _, _, hG0, _, hnu_cd, _, _⟩ :=
    exists_implicit_kkt_localization hG_cd (by decide) hZero hInv
  have hnu_cont : ContinuousAt nu (lamE, lamj) := hnu_cd.continuousAt
  have hmu0_pos : ∀ᶠ p in 𝓝 (lamE, lamj), 0 < (nu p).2 0 :=
    ((continuous_apply 0).continuousAt.comp (continuous_snd.continuousAt.comp hnu_cont)).eventually
      (isOpen_Ioi.mem_nhds (by simpa [hnu0] using hmu1))
  have hmu1_pos : ∀ᶠ p in 𝓝 (lamE, lamj), 0 < (nu p).2 1 :=
    ((continuous_apply 1).continuousAt.comp (continuous_snd.continuousAt.comp hnu_cont)).eventually
      (isOpen_Ioi.mem_nhds (by simpa [hnu0] using hmu2))
  have hEv : ∀ᶠ p in 𝓝 (lamE, lamj),
      lseDistKKTMap FE Fj ε (p, nu p) = 0 ∧ 0 < (nu p).2 0 ∧ 0 < (nu p).2 1 := by
    filter_upwards [hQ0_open.mem_nhds hmem_Q0 |> Filter.eventually_of_mem <| hG0,
      hmu0_pos, hmu1_pos] with p hGp h0 h1
    exact ⟨hGp, h0, h1⟩
  rcases _root_.eventually_nhds_iff.mp hEv with ⟨Q, hQ_prop, hQ_open, hmem_Q⟩
  refine ⟨Q, nu, hQ_open, hmem_Q, hnu_cd, fun p hp ↦ ?_⟩
  rcases hQ_prop p hp with ⟨hGp, h0, h1⟩
  have hOpt_p : IsLseDistOptimalPair FE Fj ε p.1 p.2 (nu p).1.1 (nu p).1.2 :=
    isLseDistOptimalPair_of_kkt_zero hε hStdE hStdj h0 h1 hGp
  exact ⟨hOpt_p, hOpt_p.lseMinSqDist_eq⟩

/-- **End-to-End Corollary 1 ($C^1$ Regularity on the Disjoint Locus)** (`root.tex:414-421`): under
Definition 2 (`SatisfiesStandardConditions`), Assumption 3 (`HasFullColumnRank`), $\epsilon > 0$,
and disjoint overapproximated sets
$(S_E)_\epsilon^+(\bm \lambda_E) \cap (\overline{S}_j)_\epsilon^+(\bm \lambda_j) = \emptyset$,
the overapproximated squared minimum distance function $d_\epsilon^+(\bm \lambda_E, \bm \lambda_j)$
is $C^1$ (`ContDiffAt ℝ 1`) at $(\bm \lambda_E, \bm \lambda_j)$. -/
theorem contDiffAt_lseMinSqDist_of_standardConditions {N ME Mj nFE nFj : ℕ}
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {Sbarj : EuclideanSpace ℝ (Fin Mj) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} (hε : 0 < ε)
    {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    (hStdE : SatisfiesStandardConditions SE FE)
    (hStdj : SatisfiesStandardConditions Sbarj Fj)
    (hRankE : ∀ x : EuclideanSpace ℝ (Fin N), HasFullColumnRank (spatialJacobianMatrix FE x lamE))
    (hRankj : ∀ x : EuclideanSpace ℝ (Fin N), HasFullColumnRank (spatialJacobianMatrix Fj x lamj))
    (hDisj : Disjoint (lseOverapproxSet FE ε lamE) (lseOverapproxSet Fj ε lamj)) :
    ContDiffAt ℝ (1 : ℕ∞ω)
      (fun p : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) ↦
        lseMinSqDist FE Fj ε p.1 p.2) (lamE, lamj) := by
  obtain ⟨Q, nu, hQ_open, hmem_Q, hnu_cd, hQ_eq⟩ :=
    exists_contDiff_kkt_localization_lseDist hε hStdE hStdj hRankE hRankj hDisj
  have hcomp_cd : ContDiffAt ℝ (1 : ℕ∞ω)
      (fun p : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) ↦
        halfNormSubSq (nu p).1.1 (nu p).1.2) (lamE, lamj) := by
    have hdiff : ContDiffAt ℝ (1 : ℕ∞ω) (fun p ↦ (nu p).1.1 - (nu p).1.2) (lamE, lamj) :=
      (contDiffAt_fst.comp (lamE, lamj) (contDiffAt_fst.comp (lamE, lamj) hnu_cd)).sub
        (contDiffAt_snd.comp (lamE, lamj) (contDiffAt_fst.comp (lamE, lamj) hnu_cd))
    have hfun : (fun p ↦ halfNormSubSq (nu p).1.1 (nu p).1.2) =
        fun p ↦ (2 : ℝ)⁻¹ * ⟪(nu p).1.1 - (nu p).1.2, (nu p).1.1 - (nu p).1.2⟫ := by
      ext p; simp
    rw [hfun]
    exact contDiffAt_const.mul (hdiff.inner ℝ hdiff)
  refine hcomp_cd.congr_of_eventuallyEq ?_
  filter_upwards [hQ_open.mem_nhds hmem_Q] with p hp
  exact (hQ_eq p hp).2

private lemma exists_differentiable_feasible_curve {N M' nF : ℕ}
    {S : EuclideanSpace ℝ (Fin M') → Set (EuclideanSpace ℝ (Fin N))}
    {F : Fin nF → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M') → ℝ}
    {ε : ℝ} (hε : 0 < ε)
    {lam0 : EuclideanSpace ℝ (Fin M')} {zStar : EuclideanSpace ℝ (Fin N)}
    (hStd : SatisfiesStandardConditions S F)
    (hRank : ∀ x : EuclideanSpace ℝ (Fin N), HasFullColumnRank (spatialJacobianMatrix F x lam0))
    (hzStar : zStar ∈ lseOverapproxSet F ε lam0) :
    ∃ z : EuclideanSpace ℝ (Fin M') → EuclideanSpace ℝ (Fin N),
      z lam0 = zStar ∧ DifferentiableAt ℝ z lam0 ∧
      ∀ᶠ lam in 𝓝 lam0, z lam ∈ lseOverapproxSet F ε lam := by
  by_cases hN : N = 0
  · subst hN
    refine ⟨fun _ ↦ zStar, rfl, differentiableAt_const zStar,
      Filter.Eventually.of_forall fun lam ↦ ?_⟩
    obtain ⟨x, hx⟩ := hStd.interior_nonempty lam
    have hEq : zStar = x := by ext i; exact Fin.elim0 i
    rw [hEq]
    exact paramSublevelSet_subset_lseOverapproxSet F hε lam
      (by rw [← hStd.set_eq lam]; exact interior_subset hx)
  · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
    rcases (egoLseConstraint_nonpos_iff.mpr hzStar).lt_or_eq with hlt | heq
    · refine ⟨fun _ ↦ zStar, rfl, differentiableAt_const zStar, ?_⟩
      have hcont : Continuous (fun lam : EuclideanSpace ℝ (Fin M') ↦
          egoLseConstraint F ε zStar lam) :=
        ((contDiff_egoLseConstraint_joint ε hStd).comp
          (contDiff_const.prodMk contDiff_id)).continuous
      filter_upwards [(isOpen_Iio.preimage hcont).mem_nhds hlt] with lam hlam
      exact egoLseConstraint_nonpos_iff.mp hlam.le
    · obtain ⟨x0, hx0⟩ := exists_lseEpsPlus_lt_log_succ_div_eps_of_standard
        hN_pos hε lam0 hStd hRank
      let d : EuclideanSpace ℝ (Fin N) := x0 - zStar
      let Φ : EuclideanSpace ℝ (Fin M') × ℝ → ℝ :=
        fun p ↦ egoLseConstraint F ε (zStar + p.2 • d) p.1
      have hΦ_cd : ContDiff ℝ (1 : ℕ∞ω) Φ :=
        (contDiff_egoLseConstraint_joint ε hStd).comp
          ((contDiff_const.add (contDiff_snd.smul contDiff_const)).prodMk contDiff_fst)
      have hΦ_zero : Φ (lam0, 0) = 0 := by simpa [Φ] using heq
      let g0 : EuclideanSpace ℝ (Fin N) → ℝ := fun w ↦ egoLseConstraint F ε w lam0
      have hg0_diff : DifferentiableAt ℝ g0 zStar :=
        ((contDiff_egoLseConstraint_x_two ε lam0 hStd).differentiable (by decide)).differentiableAt
      let c : ℝ := fderiv ℝ g0 zStar d
      have hc_neg : c < 0 := by
        have hineq := fderiv_apply_sub_le_sub_of_convexOn (y := x0)
          (convexOn_egoLseConstraint hε (fun k ↦ hStd.convex_fun k lam0)) hg0_diff
        have hlt0 : g0 x0 < 0 := by dsimp only [g0]; rw [egoLseConstraint_def]; linarith
        change c ≤ g0 x0 - g0 zStar at hineq
        have hg0z : g0 zStar = 0 := heq
        linarith
      have hslice_fd : fderiv ℝ Φ (lam0, 0) ∘L
          ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin M')) ℝ =
          c • ContinuousLinearMap.id ℝ ℝ := by
        have h1 : HasFDerivAt (fun t : ℝ ↦ Φ (lam0, t))
            (fderiv ℝ Φ (lam0, 0) ∘L
              ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin M')) ℝ) 0 := by
          have hinj : HasFDerivAt (fun t : ℝ ↦ (lam0, t))
              (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin M')) ℝ) 0 :=
            (hasFDerivAt_const lam0 (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))
          exact ((hΦ_cd.differentiable (by decide)).differentiableAt).hasFDerivAt.comp (0 : ℝ) hinj
        have h2 : HasFDerivAt (fun t : ℝ ↦ Φ (lam0, t)) (c • ContinuousLinearMap.id ℝ ℝ) 0 := by
          have hray : HasDerivAt (fun t : ℝ ↦ zStar + t • d) d 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add zStar
          have hfd0 : HasFDerivAt g0 (fderiv ℝ g0 zStar) (zStar + (0 : ℝ) • d) := by
            simpa using hg0_diff.hasFDerivAt
          have hcomp := (hfd0.comp (0 : ℝ) hray.hasFDerivAt).hasDerivAt
          have hcomp' : HasDerivAt (fun t : ℝ ↦ Φ (lam0, t)) c 0 := by
            simpa only [Φ, g0, c, Function.comp_def, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hcomp
          refine hcomp'.hasFDerivAt.congr_fderiv ?_
          apply ContinuousLinearMap.ext; intro t; simp [mul_comm]
        exact h1.unique h2
      have hInv : (fderiv ℝ Φ (lam0, 0) ∘L
          ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin M')) ℝ).IsInvertible := by
        rw [hslice_fd]
        refine ContinuousLinearMap.IsInvertible.of_inverse
          (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
        · apply ContinuousLinearMap.ext; intro t
          simp [smul_eq_mul, inv_mul_cancel_left₀ hc_neg.ne]
        · apply ContinuousLinearMap.ext; intro t
          simp [smul_eq_mul, mul_inv_cancel_left₀ hc_neg.ne]
      obtain ⟨Q, _, s, hQ_open, _, hmem_Q, _, hs0, _, _, hΦs, _, hs_cd, _, _⟩ :=
        exists_implicit_kkt_localization hΦ_cd.contDiffAt (by decide) hΦ_zero hInv
      refine ⟨fun lam ↦ zStar + s lam • d, by simp [hs0],
        (differentiableAt_const zStar).add ((hs_cd.differentiableAt (by decide)).smul
          (differentiableAt_const d)), ?_⟩
      filter_upwards [hQ_open.mem_nhds hmem_Q] with lam hlam
      exact egoLseConstraint_nonpos_iff.mp (hΦs lam hlam).le

/-- **Zero Fréchet Derivative on Overlapping Overapproximations**: when
$(S_E)_\epsilon^+(\bm \lambda_E) \cap (\overline{S}_j)_\epsilon^+(\bm \lambda_j) \neq \emptyset$,
under Definition 2 (`SatisfiesStandardConditions`), Assumption 3 (`HasFullColumnRank`), and
$\epsilon > 0$, the squared distance $d_\epsilon^+(\bm \lambda_E, \bm \lambda_j)$ is still
differentiable at $(\bm \lambda_E, \bm \lambda_j)$ with Fréchet derivative $0$ (by constructing
differentiable feasible curves through a common point $\bm z^*$ and squeezing $0 \le d_\epsilon^+
\le \frac{1}{2}\|\bm z_E(\bm \lambda_E') - \bm z_j(\bm \lambda_j')\|_2^2$). -/
theorem hasFDerivAt_lseMinSqDist_zero_of_not_disjoint {N ME Mj nFE nFj : ℕ}
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {Sbarj : EuclideanSpace ℝ (Fin Mj) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} (hε : 0 < ε)
    {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    (hStdE : SatisfiesStandardConditions SE FE)
    (hStdj : SatisfiesStandardConditions Sbarj Fj)
    (hRankE : ∀ x : EuclideanSpace ℝ (Fin N), HasFullColumnRank (spatialJacobianMatrix FE x lamE))
    (hRankj : ∀ x : EuclideanSpace ℝ (Fin N), HasFullColumnRank (spatialJacobianMatrix Fj x lamj))
    (hNotDisj : ¬ Disjoint (lseOverapproxSet FE ε lamE) (lseOverapproxSet Fj ε lamj)) :
    HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) ↦
        lseMinSqDist FE Fj ε p.1 p.2)
      (0 : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) →L[ℝ] ℝ) (lamE, lamj) := by
  obtain ⟨zStar, hzE_mem, hzj_mem⟩ := Set.not_disjoint_iff.mp hNotDisj
  obtain ⟨zE, hzE0, hzE_diff, hzE_ev⟩ :=
    exists_differentiable_feasible_curve hε hStdE hRankE hzE_mem
  obtain ⟨zj, hzj0, hzj_diff, hzj_ev⟩ :=
    exists_differentiable_feasible_curve hε hStdj hRankj hzj_mem
  let f : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) → ℝ :=
    fun p ↦ lseMinSqDist FE Fj ε p.1 p.2
  let g : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) → ℝ :=
    fun p ↦ halfNormSubSq (zE p.1) (zj p.2)
  have hf0 : f (lamE, lamj) = 0 := by
    have hOpt0 : IsLseDistOptimalPair FE Fj ε lamE lamj zStar zStar :=
      isLseDistOptimalPair_self_of_mem_inter hzE_mem hzj_mem
    simpa [f, halfNormSubSq_self] using hOpt0.lseMinSqDist_eq
  have hg0 : g (lamE, lamj) = 0 := by simp [g, hzE0, hzj0]
  have hg_fd : HasFDerivAt g
      (0 : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) →L[ℝ] ℝ) (lamE, lamj) := by
    have hdiff : DifferentiableAt ℝ
        (fun p : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) ↦ zE p.1 - zj p.2)
        (lamE, lamj) :=
      (hzE_diff.comp (lamE, lamj) differentiableAt_fst).sub
        (hzj_diff.comp (lamE, lamj) differentiableAt_snd)
    have hinner := (hdiff.hasFDerivAt.inner ℝ hdiff.hasFDerivAt).const_smul (2 : ℝ)⁻¹
    have hfun : ((2 : ℝ)⁻¹ • fun p : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) ↦
        ⟪zE p.1 - zj p.2, zE p.1 - zj p.2⟫) = g := by
      ext p; simp [g]
    rw [hfun] at hinner
    refine hinner.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp [hzE0, hzj0]
  have hEv_bounds : ∀ᶠ p in 𝓝 (lamE, lamj), 0 ≤ f p ∧ f p ≤ g p := by
    have hE_pull : ∀ᶠ p : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) in 𝓝 (lamE, lamj),
        zE p.1 ∈ lseOverapproxSet FE ε p.1 :=
      (continuous_fst.continuousAt (x := (lamE, lamj))).eventually hzE_ev
    have hj_pull : ∀ᶠ p : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) in 𝓝 (lamE, lamj),
        zj p.2 ∈ lseOverapproxSet Fj ε p.2 :=
      (continuous_snd.continuousAt (x := (lamE, lamj))).eventually hzj_ev
    filter_upwards [hE_pull, hj_pull] with p hEp hjp
    obtain ⟨wE, wj, hOpt⟩ :=
      exists_isLseDistOptimalPair_of_standardConditions hε p.1 p.2 hStdE hStdj
    refine ⟨?_, ?_⟩
    · rw [show f p = halfNormSubSq wE wj from hOpt.lseMinSqDist_eq]
      exact halfNormSubSq_nonneg wE wj
    · rw [show f p = halfNormSubSq wE wj from hOpt.lseMinSqDist_eq]
      exact (isLseDistOptimalPair_iff.mp hOpt).2 (zE p.1, zj p.2)
        (mem_lseDistFeasibleSet_iff.mpr ⟨hEp, hjp⟩)
  change HasFDerivAt f
    (0 : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) →L[ℝ] ℝ) (lamE, lamj)
  rw [hasFDerivAt_iff_isLittleO]
  have hg_o := hasFDerivAt_iff_isLittleO.mp hg_fd
  rw [Asymptotics.isLittleO_iff] at hg_o ⊢
  intro c hc
  filter_upwards [hg_o hc, hEv_bounds] with p hgp ⟨hf_nn, hf_le⟩
  have hg_nn : 0 ≤ g p := hf_nn.trans hf_le
  simp only [hf0, hg0, sub_zero, zero_apply, Real.norm_eq_abs, abs_of_nonneg hf_nn,
    abs_of_nonneg hg_nn] at hgp ⊢
  exact hf_le.trans hgp

/-- On the overlapping overapproximation locus, $h_j(\bm \lambda_E, \bm \lambda_j) = -R$ and both
partial gradients `setCbfGradE` and `setCbfGradj` vanish (`root.tex:414-486`). -/
theorem setCbf_and_grads_of_not_disjoint {N ME Mj nFE nFj : ℕ}
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {Sbarj : EuclideanSpace ℝ (Fin Mj) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} (R : ℝ) (hε : 0 < ε)
    {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    (hStdE : SatisfiesStandardConditions SE FE)
    (hStdj : SatisfiesStandardConditions Sbarj Fj)
    (hRankE : ∀ x : EuclideanSpace ℝ (Fin N), HasFullColumnRank (spatialJacobianMatrix FE x lamE))
    (hRankj : ∀ x : EuclideanSpace ℝ (Fin N), HasFullColumnRank (spatialJacobianMatrix Fj x lamj))
    (hNotDisj : ¬ Disjoint (lseOverapproxSet FE ε lamE) (lseOverapproxSet Fj ε lamj)) :
    setCbf FE Fj ε R lamE lamj = -R ∧
      setCbfGradE FE Fj ε R lamE lamj = 0 ∧
      setCbfGradj FE Fj ε R lamE lamj = 0 := by
  obtain ⟨zStar, hzE_mem, hzj_mem⟩ := Set.not_disjoint_iff.mp hNotDisj
  have hdist0 : lseMinSqDist FE Fj ε lamE lamj = 0 := by
    have hOpt0 : IsLseDistOptimalPair FE Fj ε lamE lamj zStar zStar :=
      isLseDistOptimalPair_self_of_mem_inter hzE_mem hzj_mem
    simpa [halfNormSubSq_self] using hOpt0.lseMinSqDist_eq
  have hfd_dist :=
    hasFDerivAt_lseMinSqDist_zero_of_not_disjoint hε hStdE hStdj hRankE hRankj hNotDisj
  have hfd_cbf : HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) ↦
        setCbf FE Fj ε R p.1 p.2)
      (0 : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) →L[ℝ] ℝ) (lamE, lamj) := by
    have hfun : (fun p : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) ↦
        setCbf FE Fj ε R p.1 p.2) = fun p ↦ lseMinSqDist FE Fj ε p.1 p.2 - R := by
      funext p; exact setCbf_def FE Fj ε R p.1 p.2
    rw [hfun]
    exact hfd_dist.sub_const R
  have hinl : HasFDerivAt (fun lE : EuclideanSpace ℝ (Fin ME) ↦ (lE, lamj))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin ME)) (EuclideanSpace ℝ (Fin Mj))) lamE :=
    ((hasFDerivAt_id lamE).prodMk (hasFDerivAt_const lamj lamE)).congr_fderiv
      (by apply ContinuousLinearMap.ext; intro v; rfl)
  have hinr : HasFDerivAt (fun lj : EuclideanSpace ℝ (Fin Mj) ↦ (lamE, lj))
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin ME)) (EuclideanSpace ℝ (Fin Mj))) lamj :=
    ((hasFDerivAt_const lamE lamj).prodMk (hasFDerivAt_id lamj)).congr_fderiv
      (by apply ContinuousLinearMap.ext; intro v; rfl)
  have hE : HasFDerivAt (fun lE ↦ setCbf FE Fj ε R lE lamj)
      (0 : EuclideanSpace ℝ (Fin ME) →L[ℝ] ℝ) lamE := by
    have h := hfd_cbf.comp lamE hinl
    rw [ContinuousLinearMap.zero_comp] at h
    exact h
  have hj : HasFDerivAt (fun lj ↦ setCbf FE Fj ε R lamE lj)
      (0 : EuclideanSpace ℝ (Fin Mj) →L[ℝ] ℝ) lamj := by
    have h := hfd_cbf.comp lamj hinr
    rw [ContinuousLinearMap.zero_comp] at h
    exact h
  refine ⟨by rw [setCbf_def, hdist0, zero_sub], ?_, ?_⟩
  · rw [setCbfGradE_def, gradient, hE.fderiv, map_zero]
  · rw [setCbfGradj_def, gradient, hj.fderiv, map_zero]

/-- **End-to-End Corollary 1 (Unconditional Differentiability)** (`root.tex:414-421`): under
Definition 2 (`SatisfiesStandardConditions`), Assumption 3 (`HasFullColumnRank`), and
$\epsilon > 0$, the overapproximated squared minimum distance function
$d_\epsilon^+(\bm \lambda_E, \bm \lambda_j)$ is differentiable at **every**
$(\bm \lambda_E, \bm \lambda_j)$ (whether or not the $\epsilon$-overapproximations are disjoint). -/
theorem differentiableAt_lseMinSqDist_of_standardConditions {N ME Mj nFE nFj : ℕ}
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {Sbarj : EuclideanSpace ℝ (Fin Mj) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} (hε : 0 < ε)
    {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    (hStdE : SatisfiesStandardConditions SE FE)
    (hStdj : SatisfiesStandardConditions Sbarj Fj)
    (hRankE : ∀ x : EuclideanSpace ℝ (Fin N), HasFullColumnRank (spatialJacobianMatrix FE x lamE))
    (hRankj : ∀ x : EuclideanSpace ℝ (Fin N), HasFullColumnRank (spatialJacobianMatrix Fj x lamj)) :
    DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) ↦
        lseMinSqDist FE Fj ε p.1 p.2) (lamE, lamj) := by
  by_cases hDisj : Disjoint (lseOverapproxSet FE ε lamE) (lseOverapproxSet Fj ε lamj)
  · exact (contDiffAt_lseMinSqDist_of_standardConditions
      hε hStdE hStdj hRankE hRankj hDisj).differentiableAt (by decide)
  · exact (hasFDerivAt_lseMinSqDist_zero_of_not_disjoint
      hε hStdE hStdj hRankE hRankj hDisj).differentiableAt

/-- Unconditional Fréchet derivative of the candidate CBF $h_j(\bm \lambda_E, \bm \lambda_j) =
d_\epsilon^+(\bm \lambda_E, \bm \lambda_j) - R$ expressed directly in terms of its actual partial
gradients `setCbfGradE` and `setCbfGradj` (`root.tex:414-445`). -/
theorem hasFDerivAt_setCbf_of_standardConditions {N ME Mj nFE nFj : ℕ}
    {SE : EuclideanSpace ℝ (Fin ME) → Set (EuclideanSpace ℝ (Fin N))}
    {Sbarj : EuclideanSpace ℝ (Fin Mj) → Set (EuclideanSpace ℝ (Fin N))}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : Fin nFj → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin Mj) → ℝ}
    {ε : ℝ} (R : ℝ) (hε : 0 < ε)
    {lamE : EuclideanSpace ℝ (Fin ME)} {lamj : EuclideanSpace ℝ (Fin Mj)}
    (hStdE : SatisfiesStandardConditions SE FE)
    (hStdj : SatisfiesStandardConditions Sbarj Fj)
    (hRankE : ∀ x : EuclideanSpace ℝ (Fin N), HasFullColumnRank (spatialJacobianMatrix FE x lamE))
    (hRankj : ∀ x : EuclideanSpace ℝ (Fin N), HasFullColumnRank (spatialJacobianMatrix Fj x lamj)) :
    HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) ↦
        setCbf FE Fj ε R p.1 p.2)
      ((innerSL ℝ (setCbfGradE FE Fj ε R lamE lamj)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin ME)) (EuclideanSpace ℝ (Fin Mj))) +
        (innerSL ℝ (setCbfGradj FE Fj ε R lamE lamj)).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin ME)) (EuclideanSpace ℝ (Fin Mj))))
      (lamE, lamj) := by
  have hDiffDist :=
    differentiableAt_lseMinSqDist_of_standardConditions hε hStdE hStdj hRankE hRankj
  have hDiff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) ↦
        setCbf FE Fj ε R p.1 p.2) (lamE, lamj) := by
    have hfun : (fun p : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) ↦
        setCbf FE Fj ε R p.1 p.2) = fun p ↦ lseMinSqDist FE Fj ε p.1 p.2 - R := by
      funext p; exact setCbf_def FE Fj ε R p.1 p.2
    rw [hfun]
    exact hDiffDist.sub (differentiableAt_const R)
  refine hDiff.hasFDerivAt.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨vE, vj⟩
  have hinl : HasFDerivAt (fun lE : EuclideanSpace ℝ (Fin ME) ↦ (lE, lamj))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin ME)) (EuclideanSpace ℝ (Fin Mj))) lamE :=
    ((hasFDerivAt_id lamE).prodMk (hasFDerivAt_const lamj lamE)).congr_fderiv
      (by apply ContinuousLinearMap.ext; intro v; rfl)
  have hinr : HasFDerivAt (fun lj : EuclideanSpace ℝ (Fin Mj) ↦ (lamE, lj))
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin ME)) (EuclideanSpace ℝ (Fin Mj))) lamj :=
    ((hasFDerivAt_const lamE lamj).prodMk (hasFDerivAt_id lamj)).congr_fderiv
      (by apply ContinuousLinearMap.ext; intro v; rfl)
  have hE : HasFDerivAt (fun lE ↦ setCbf FE Fj ε R lE lamj)
      ((fderiv ℝ (fun p : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) ↦
        setCbf FE Fj ε R p.1 p.2) (lamE, lamj)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin ME)) (EuclideanSpace ℝ (Fin Mj))))
      lamE := by
    have h := hDiff.hasFDerivAt.comp lamE hinl
    exact h
  have hj : HasFDerivAt (fun lj ↦ setCbf FE Fj ε R lamE lj)
      ((fderiv ℝ (fun p : EuclideanSpace ℝ (Fin ME) × EuclideanSpace ℝ (Fin Mj) ↦
        setCbf FE Fj ε R p.1 p.2) (lamE, lamj)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin ME)) (EuclideanSpace ℝ (Fin Mj))))
      lamj := by
    have h := hDiff.hasFDerivAt.comp lamj hinr
    exact h
  have hsplit : (vE, vj) = (vE, 0) + (0, vj) := by simp
  rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
    innerSL_apply_apply, setCbfGradE_def, setCbfGradj_def, gradient, gradient,
    InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply,
    hE.fderiv, hj.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add, ← hsplit]

end Papers.arxiv_2503_12003
