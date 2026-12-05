module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phoebus Rosakis, "Uniqueness for Some Mixed
   Problems of Nonlinear Elastostatics", arXiv:2504.09600, https://arxiv.org/abs/2504.09600.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Phoebus Rosakis,
"Uniqueness for Some Mixed Problems of Nonlinear Elastostatics", arXiv:2504.09600 (v1),
https://arxiv.org/abs/2504.09600. Original paper copyright (c) 2025 Phoebus Rosakis,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv-2504.09600/README.md.
-/

public import Papers.arxiv_2504_09600.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The Eshelby Energy-Momentum Tensor and Green's Identity

This module defines the Eshelby energy-momentum tensor
$P = W(\nabla y) I - (\nabla y)^{\mathsf{T}} S(\nabla y)$ of nonlinear elastostatics, proves that
its row-wise divergence vanishes on the interior of the reference region for every classical
equilibrium of a $C^2$ stored-energy function, and derives Green's identity (both shifted around an
arbitrary origin $x_0 \in \mathbb{R}^N$ and centered at the origin) on admissible mixed boundary
regions via the Gauss--Green divergence theorem.

## Main declarations

- `Papers.«arxiv-2504.09600».eshelbyTensor`: the Eshelby energy-momentum tensor
  $P(x) = W(\nabla y(x)) I - \nabla y(x)^{\mathsf{T}} S(\nabla y(x))$ on $\Omega$.
- `Papers.«arxiv-2504.09600».matrixDiv_eshelbyTensor_eq_zero`: vanishing row-wise divergence
  $\mathrm{div}\, P = 0$ on $\mathrm{int}\,\Omega$ for classical elastostatic equilibria.
- `Papers.«arxiv-2504.09600».greens_identity_sub_origin`: shifted Green's identity around an
arbitrary origin
  $x_0 \in \mathbb{R}^N$ on an admissible mixed boundary region.
- `Papers.«arxiv-2504.09600».greens_identity`: Green's identity centered at the origin on an
admissible mixed
  boundary region.

## Source correspondence

Corresponds to `UniquenessMixed.tex`:
- Section 2 (`\label{s2}`), `\label{l2}`, `\label{gi}`, `\label{et}`:
  `Papers.«arxiv-2504.09600».eshelbyTensor`,
  `Papers.«arxiv-2504.09600».matrixDiv_eshelbyTensor_eq_zero`,
  `Papers.«arxiv-2504.09600».greens_identity_sub_origin`,
  `Papers.«arxiv-2504.09600».greens_identity`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2504_09600

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.Frobenius ContDiff ENNReal RealInnerProductSpace Topology

/-- The Eshelby energy-momentum tensor
$P(x) = W(\nabla y(x)) I - \nabla y(x)^{\mathsf{T}} S(\nabla y(x))$ associated with a stored-energy
function $W$ and a deformation $y$ on a reference set $\Omega \subseteq \mathbb{R}^N$. -/
noncomputable def eshelbyTensor {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  W (deformationGradOn Ω y x) • 1 -
    (deformationGradOn Ω y x)ᵀ * piolaStress W (deformationGradOn Ω y x)

theorem eshelbyTensor_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    eshelbyTensor W Ω y x =
      W (deformationGradOn Ω y x) • 1 -
        (deformationGradOn Ω y x)ᵀ * piolaStress W (deformationGradOn Ω y x) := by rfl

@[simp, grind =]
theorem eshelbyTensor_apply {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    eshelbyTensor W Ω y x i j =
      W (deformationGradOn Ω y x) * (1 : Matrix (Fin N) (Fin N) ℝ) i j -
        ∑ k : Fin N,
          deformationGradOn Ω y x k i * piolaStress W (deformationGradOn Ω y x) k j := by
  simp [eshelbyTensor_def, Matrix.mul_apply]

/-! ### Smoothness and Divergence Helpers -/

private noncomputable def entryCLM {N : ℕ} (i j : Fin N) :
    Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private noncomputable def transposeCLM (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := fun _ _ ↦ Matrix.transpose_add _ _
      map_smul' := fun _ _ ↦ Matrix.transpose_smul _ _ }

private noncomputable def clmToMatrixCLM (N : ℕ) :
    (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L ↦ Matrix.toEuclideanLin.symm L.toLinearMap
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }

private lemma contDiffOn_deformationGradOn_interior {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hy : ContDiffOn ℝ 2 y (interior Ω)) :
    ContDiffOn ℝ 1 (deformationGradOn Ω y) (interior Ω) := by
  have hf : ContDiffOn ℝ 1 (fderivWithin ℝ y (interior Ω)) (interior Ω) :=
    hy.fderivWithin isOpen_interior.uniqueDiffOn (m := 1) (by norm_num)
  have hcomp : ContDiffOn ℝ 1
      (fun x ↦ clmToMatrixCLM N (fderivWithin ℝ y (interior Ω) x)) (interior Ω) :=
    (clmToMatrixCLM N).contDiff.comp_contDiffOn hf
  refine hcomp.congr fun x hx ↦ ?_
  rw [deformationGradOn_def, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx),
    fderivWithin_of_isOpen isOpen_interior hx]
  rfl

private lemma deformationGradOn_apply_of_mem_interior {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ interior Ω) (k j : Fin N) :
    deformationGradOn Ω y x k j =
      (fderiv ℝ y x (EuclideanSpace.single j 1)) k := by
  have hv := congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u k)
    (deformationGradOn_toEuclideanLin_apply Ω y x (EuclideanSpace.single j 1))
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)] at hv
  have hlhs : ((deformationGradOn Ω y x).toEuclideanLin (EuclideanSpace.single j 1)) k =
      deformationGradOn Ω y x k j := by
    change (deformationGradOn Ω y x *ᵥ Pi.single j (1 : ℝ)) k = deformationGradOn Ω y x k j
    simp
  exact hlhs.symm.trans hv

private lemma fderiv_deformationGradOn_comm {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hy : ContDiffOn ℝ 2 y (interior Ω))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ interior Ω) (k j m : Fin N) :
    fderiv ℝ (fun z ↦ deformationGradOn Ω y z k j) x (EuclideanSpace.single m 1) =
      fderiv ℝ (fun z ↦ deformationGradOn Ω y z k m) x (EuclideanSpace.single j 1) := by
  let pk : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj k
  let yk : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ pk (y z)
  have hy_at : ContDiffAt ℝ 2 y x := hy.contDiffAt (isOpen_interior.mem_nhds hx)
  have hyk_at : ContDiffAt ℝ 2 yk x := pk.contDiff.contDiffAt.comp x hy_at
  have hsymm : IsSymmSndFDerivAt ℝ yk x := hyk_at.isSymmSndFDerivAt (by simp)
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ yk) x :=
    (hyk_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heq : ∀ l : Fin N,
      (fun z ↦ deformationGradOn Ω y z k l) =ᶠ[𝓝 x]
        fun z ↦ fderiv ℝ yk z (EuclideanSpace.single l 1) := by
    intro l
    filter_upwards [isOpen_interior.mem_nhds hx] with z hz
    have hyz : DifferentiableAt ℝ y z :=
      (hy.contDiffAt (isOpen_interior.mem_nhds hz)).differentiableAt two_ne_zero
    have hpk : fderiv ℝ yk z = pk.comp (fderiv ℝ y z) :=
      (pk.hasFDerivAt.comp z hyz.hasFDerivAt).fderiv
    rw [deformationGradOn_apply_of_mem_interior hz, hpk]
    rfl
  have hcalc : ∀ a b : Fin N,
      fderiv ℝ (fun z ↦ deformationGradOn Ω y z k a) x (EuclideanSpace.single b 1) =
        fderiv ℝ (fderiv ℝ yk) x (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) := by
    intro a b
    let ev : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a 1)
    have hfd_ev : HasFDerivAt (fun z ↦ fderiv ℝ yk z (EuclideanSpace.single a 1))
        (ev.comp (fderiv ℝ (fderiv ℝ yk) x)) x :=
      ev.hasFDerivAt.comp x hdiff_fd.hasFDerivAt
    rw [(hfd_ev.congr_of_eventuallyEq (heq a)).fderiv]
    rfl
  rw [hcalc j m, hcalc m j]
  exact hsymm (EuclideanSpace.single m 1) (EuclideanSpace.single j 1)

/-- For any $C^2$ stored-energy function $W$ on $\mathrm{Lin}_+$ and classical elastostatic
equilibrium $y$ on $\Omega$, the Eshelby tensor $P = W(\nabla y) I - (\nabla y)^{\mathsf{T}}
S(\nabla y)$ has vanishing row-wise divergence throughout $\mathrm{int}\,\Omega$. -/
theorem matrixDiv_eshelbyTensor_eq_zero {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hW : IsStoredEnergy W) (hy : IsClassicalEquilibrium W Ω y) :
    ∀ x ∈ interior Ω, matrixDiv (eshelbyTensor W Ω y) x = 0 := by
  obtain ⟨hy2, _, hlin, hdivS⟩ := isClassicalEquilibrium_iff.mp hy
  let F : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ := deformationGradOn Ω y
  let S : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ := fun z ↦ piolaStress W (F z)
  have hF_c1 : ContDiffOn ℝ 1 F (interior Ω) := contDiffOn_deformationGradOn_interior hy2
  have hS_c1 : ContDiffOn ℝ 1 S (interior Ω) :=
    (contDiffOn_piolaStress hW).comp hF_c1 fun z hz ↦ hlin z (interior_subset hz)
  intro x hx
  have hFx_mem : F x ∈ linPos N := hlin x (interior_subset hx)
  have hF_diff : DifferentiableAt ℝ F x :=
    (hF_c1.contDiffAt (isOpen_interior.mem_nhds hx)).differentiableAt one_ne_zero
  have hS_diff : DifferentiableAt ℝ S x :=
    (hS_c1.contDiffAt (isOpen_interior.mem_nhds hx)).differentiableAt one_ne_zero
  have hW_diff : HasFDerivAt W (fderiv ℝ W (F x)) (F x) :=
    hasFDerivAt_of_isStoredEnergy hW hFx_mem
  have hWF_fd : HasFDerivAt (fun z ↦ W (F z)) ((fderiv ℝ W (F x)).comp (fderiv ℝ F x)) x :=
    hW_diff.comp x hF_diff.hasFDerivAt
  ext m
  rw [matrixDiv_apply, PiLp.zero_apply]
  have hterm : ∀ j : Fin N,
      fderiv ℝ (fun z ↦ eshelbyTensor W Ω y z m j) x (EuclideanSpace.single j 1) =
        fderiv ℝ (fun z ↦ W (F z)) x (EuclideanSpace.single j 1) *
            (1 : Matrix (Fin N) (Fin N) ℝ) m j -
          ∑ k : Fin N,
            (fderiv ℝ (fun z ↦ F z k m) x (EuclideanSpace.single j 1) * S x k j +
              F x k m * fderiv ℝ (fun z ↦ S z k j) x (EuclideanSpace.single j 1)) := by
    intro j
    have h1 : HasFDerivAt (fun z ↦ W (F z) * (1 : Matrix (Fin N) (Fin N) ℝ) m j)
        ((1 : Matrix (Fin N) (Fin N) ℝ) m j • (fderiv ℝ W (F x)).comp (fderiv ℝ F x)) x := by
      simpa [mul_comm] using hWF_fd.mul_const ((1 : Matrix (Fin N) (Fin N) ℝ) m j)
    have hsum : HasFDerivAt (fun z ↦ ∑ k : Fin N, F z k m * S z k j)
        (∑ k : Fin N,
          (F x k m • ((entryCLM k j).comp (fderiv ℝ S x)) +
            S x k j • ((entryCLM k m).comp (fderiv ℝ F x)))) x := by
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      have hFk : HasFDerivAt (fun z ↦ F z k m) ((entryCLM k m).comp (fderiv ℝ F x)) x :=
        (entryCLM k m).hasFDerivAt.comp x hF_diff.hasFDerivAt
      have hSk : HasFDerivAt (fun z ↦ S z k j) ((entryCLM k j).comp (fderiv ℝ S x)) x :=
        (entryCLM k j).hasFDerivAt.comp x hS_diff.hasFDerivAt
      exact hFk.fun_mul hSk
    have hfun : (fun z ↦ eshelbyTensor W Ω y z m j) =
        fun z ↦ W (F z) * (1 : Matrix (Fin N) (Fin N) ℝ) m j -
          ∑ k : Fin N, F z k m * S z k j := by
      ext z; exact eshelbyTensor_apply W Ω y z m j
    rw [hfun, (h1.fun_sub hsum).fderiv, hWF_fd.fderiv]
    simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_sum,
      Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, add_apply, smul_eq_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hFk : fderiv ℝ (fun z ↦ F z k m) x = (entryCLM k m).comp (fderiv ℝ F x) :=
        ((entryCLM k m).hasFDerivAt.comp x hF_diff.hasFDerivAt).fderiv
      have hSk : fderiv ℝ (fun z ↦ S z k j) x = (entryCLM k j).comp (fderiv ℝ S x) :=
        ((entryCLM k j).hasFDerivAt.comp x hS_diff.hasFDerivAt).fderiv
      rw [hFk, hSk]
      ring
  have hsum_eq : (∑ j : Fin N,
      fderiv ℝ (fun z ↦ eshelbyTensor W Ω y z m j) x (EuclideanSpace.single j 1)) =
      (∑ j : Fin N, fderiv ℝ (fun z ↦ W (F z)) x (EuclideanSpace.single j 1) *
          (1 : Matrix (Fin N) (Fin N) ℝ) m j) -
        ∑ j : Fin N, ∑ k : Fin N,
          (fderiv ℝ (fun z ↦ F z k m) x (EuclideanSpace.single j 1) * S x k j +
            F x k m * fderiv ℝ (fun z ↦ S z k j) x (EuclideanSpace.single j 1)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hterm j
  rw [hsum_eq]
  have hfirst : (∑ j : Fin N, fderiv ℝ (fun z ↦ W (F z)) x (EuclideanSpace.single j 1) *
      (1 : Matrix (Fin N) (Fin N) ℝ) m j) =
        ∑ k : Fin N, ∑ j : Fin N,
          S x k j * fderiv ℝ (fun z ↦ F z k j) x (EuclideanSpace.single m 1) := by
    have hone : (∑ j : Fin N, fderiv ℝ (fun z ↦ W (F z)) x (EuclideanSpace.single j 1) *
        (1 : Matrix (Fin N) (Fin N) ℝ) m j) =
          fderiv ℝ (fun z ↦ W (F z)) x (EuclideanSpace.single m 1) := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hjm; simp [hjm.symm]
      · intro hm; exact False.elim (hm (Finset.mem_univ m))
    rw [hone, hWF_fd.fderiv, ContinuousLinearMap.comp_apply,
      ← frobInner_piolaStress_eq_fderiv W (F x), Matrix.frobInner_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hFkj : fderiv ℝ (fun z ↦ F z k j) x = (entryCLM k j).comp (fderiv ℝ F x) :=
      ((entryCLM k j).hasFDerivAt.comp x hF_diff.hasFDerivAt).fderiv
    rw [hFkj]
    rfl
  have hsecond : (∑ j : Fin N, ∑ k : Fin N,
      (fderiv ℝ (fun z ↦ F z k m) x (EuclideanSpace.single j 1) * S x k j +
        F x k m * fderiv ℝ (fun z ↦ S z k j) x (EuclideanSpace.single j 1))) =
      ∑ k : Fin N, ∑ j : Fin N,
        S x k j * fderiv ℝ (fun z ↦ F z k j) x (EuclideanSpace.single m 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdiv0 : (∑ j : Fin N, fderiv ℝ (fun z ↦ S z k j) x (EuclideanSpace.single j 1)) = 0 := by
      have hk := congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u k) (hdivS x hx)
      simpa [matrixDiv_apply, S, F] using hk
    rw [hdiv0, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← fderiv_deformationGradOn_comm hy2 hx k j m, mul_comm]
  rw [hfirst, hsecond, sub_self]

/-! ### Matrix-Vector Divergence and Green's Identity -/

private lemma inner_transpose_toEuclideanLin {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (u v : EuclideanSpace ℝ (Fin N)) :
    ⟪Mᵀ.toEuclideanLin u, v⟫_ℝ = ⟪M.toEuclideanLin v, u⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change (∑ i : Fin N, v i * (Mᵀ *ᵥ u.ofLp) i) = ∑ k : Fin N, u k * (M *ᵥ v.ofLp) k
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma continuousOn_transpose_toEuclideanLin {N : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin N))}
    {M : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {u : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hM : ContinuousOn M s) (hu : ContinuousOn u s) :
    ContinuousOn (fun x ↦ (M x)ᵀ.toEuclideanLin (u x)) s := by
  let e := EuclideanSpace.equiv (Fin N) ℝ
  have hcoord : ContinuousOn (fun x ↦ fun j : Fin N ↦ ∑ k : Fin N, M x k j * u x k) s := by
    refine continuousOn_pi.mpr fun j ↦ continuousOn_finsetSum _ fun k _ ↦ ?_
    let pk : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj k
    exact ((entryCLM k j).continuous.comp_continuousOn hM).mul (pk.continuous.comp_continuousOn hu)
  refine (e.symm.continuous.comp_continuousOn hcoord).congr fun x _ ↦ ?_
  ext j
  change ((M x)ᵀ *ᵥ (u x).ofLp) j = ∑ k : Fin N, M x k j * u x k
  simp [Matrix.mulVec, dotProduct]

private lemma contDiffOn_transpose_toEuclideanLin {N : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin N))}
    {M : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {u : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hM : ContDiffOn ℝ 1 M s) (hu : ContDiffOn ℝ 1 u s) :
    ContDiffOn ℝ 1 (fun x ↦ (M x)ᵀ.toEuclideanLin (u x)) s := by
  let e := EuclideanSpace.equiv (Fin N) ℝ
  have hcoord : ContDiffOn ℝ 1 (fun x ↦ fun j : Fin N ↦ ∑ k : Fin N, M x k j * u x k) s := by
    refine contDiffOn_pi.mpr fun j ↦ ContDiffOn.sum fun k _ ↦ ?_
    let pk : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj k
    exact ((entryCLM k j).contDiff.comp_contDiffOn hM).mul (pk.contDiff.comp_contDiffOn hu)
  refine (e.symm.contDiff.comp_contDiffOn hcoord).congr fun x _ ↦ ?_
  ext j
  change ((M x)ᵀ *ᵥ (u x).ofLp) j = ∑ k : Fin N, M x k j * u x k
  simp [Matrix.mulVec, dotProduct]

private lemma fderivDivergence_transpose_toEuclideanLin {N : ℕ}
    {M : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {u : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin N)}
    (hM : DifferentiableAt ℝ M x) (hu : DifferentiableAt ℝ u x) :
    fderivDivergence (fun z ↦ (M z)ᵀ.toEuclideanLin (u z)) x =
      ⟪matrixDiv M x, u x⟫_ℝ + Matrix.frobInner (M x) (Matrix.deformationMatrix u x) := by
  rw [fderivDivergence_apply]
  have hterm : ∀ j : Fin N,
      fderiv ℝ (fun z ↦ ((M z)ᵀ.toEuclideanLin (u z)) j) x (EuclideanSpace.single j 1) =
        ∑ k : Fin N,
          (fderiv ℝ (fun z ↦ M z k j) x (EuclideanSpace.single j 1) * u x k +
            M x k j * (Matrix.deformationMatrix u x) k j) := by
    intro j
    have hfun : (fun z ↦ ((M z)ᵀ.toEuclideanLin (u z)) j) =
        fun z ↦ ∑ k : Fin N, M z k j * u z k := by
      ext z
      change ((M z)ᵀ *ᵥ (u z).ofLp) j = ∑ k : Fin N, M z k j * u z k
      simp [Matrix.mulVec, dotProduct]
    rw [hfun]
    have hsum : HasFDerivAt (fun z ↦ ∑ k : Fin N, M z k j * u z k)
        (∑ k : Fin N,
          (M x k j • ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).comp
              (fderiv ℝ u x)) +
            u x k • ((entryCLM k j).comp (fderiv ℝ M x)))) x := by
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      let pk : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj k
      have hMk : HasFDerivAt (fun z ↦ M z k j) ((entryCLM k j).comp (fderiv ℝ M x)) x :=
        (entryCLM k j).hasFDerivAt.comp x hM.hasFDerivAt
      have huk : HasFDerivAt (fun z ↦ u z k) (pk.comp (fderiv ℝ u x)) x :=
        pk.hasFDerivAt.comp x hu.hasFDerivAt
      exact hMk.fun_mul huk
    rw [hsum.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply,
      smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let pk : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj k
    have hMk : fderiv ℝ (fun z ↦ M z k j) x = (entryCLM k j).comp (fderiv ℝ M x) :=
      ((entryCLM k j).hasFDerivAt.comp x hM.hasFDerivAt).fderiv
    have hdefu : (Matrix.deformationMatrix u x) k j =
        (pk.comp (fderiv ℝ u x)) (EuclideanSpace.single j 1) := by
      have hv := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v k)
        (Matrix.deformationMatrix_mulVec u x (EuclideanSpace.single j 1))
      have hlhs : ((Matrix.deformationMatrix u x).toEuclideanLin (EuclideanSpace.single j 1)) k =
          (Matrix.deformationMatrix u x) k j := by
        change (Matrix.deformationMatrix u x *ᵥ Pi.single j (1 : ℝ)) k =
          (Matrix.deformationMatrix u x) k j
        simp
      exact hlhs.symm.trans hv
    rw [hMk, hdefu]
    ring
  have hsum_eq : (∑ j : Fin N,
      fderiv ℝ (fun z ↦ ((M z)ᵀ.toEuclideanLin (u z)) j) x (EuclideanSpace.single j 1)) =
      ∑ j : Fin N, ∑ k : Fin N,
        (fderiv ℝ (fun z ↦ M z k j) x (EuclideanSpace.single j 1) * u x k +
          M x k j * (Matrix.deformationMatrix u x) k j) :=
    Finset.sum_congr rfl fun j _ ↦ hterm j
  rw [hsum_eq, Finset.sum_comm]
  have hsplit : (∑ k : Fin N, ∑ j : Fin N,
      (fderiv ℝ (fun z ↦ M z k j) x (EuclideanSpace.single j 1) * u x k +
        M x k j * (Matrix.deformationMatrix u x) k j)) =
      (∑ k : Fin N, (∑ j : Fin N, fderiv ℝ (fun z ↦ M z k j) x (EuclideanSpace.single j 1)) *
          u x k) +
        ∑ k : Fin N, ∑ j : Fin N, M x k j * (Matrix.deformationMatrix u x) k j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hsplit, PiLp.inner_apply, Matrix.frobInner_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [matrixDiv_apply, mul_comm]

private lemma ae_mem_interior_of_isAdmissibleMixedRegion {N : ℕ}
    {R : MixedBoundaryRegion N} (hR : R.IsAdmissibleMixedRegion) :
    ∀ᵐ x ∂volume.restrict R.region, x ∈ interior R.region := by
  rw [ae_iff]
  change (volume.restrict R.region) (interior R.region)ᶜ = 0
  rw [Measure.restrict_apply isOpen_interior.isClosed_compl.measurableSet]
  have hsub : (interior R.region)ᶜ ∩ R.region ⊆ frontier R.region := fun x hx ↦
    ⟨subset_closure hx.2, hx.1⟩
  exact measure_mono_null hsub hR.volume_frontier_eq_zero

private lemma frobInner_eshelbyTensor_one_add {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    Matrix.frobInner (eshelbyTensor W Ω y x) 1 +
        Matrix.frobInner (piolaStress W (deformationGradOn Ω y x)) (deformationGradOn Ω y x) =
      (N : ℝ) * W (deformationGradOn Ω y x) := by
  let Fx := deformationGradOn Ω y x
  let Sx := piolaStress W Fx
  have hfrob_one : Matrix.frobInner (1 : Matrix (Fin N) (Fin N) ℝ) 1 = (N : ℝ) := by
    simp [Matrix.frobInner_eq_sum, Matrix.one_apply]
  have hfrob_mul : Matrix.frobInner (Fxᵀ * Sx) 1 = Matrix.frobInner Sx Fx := by
    rw [Matrix.frobInner_eq_sum, Matrix.frobInner_eq_sum]
    have hdiag : ∀ i : Fin N,
        (∑ j : Fin N, (Fxᵀ * Sx) i j * (1 : Matrix (Fin N) (Fin N) ℝ) i j) =
          ∑ k : Fin N, Fx k i * Sx k i := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp [Matrix.mul_apply]
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hsum_diag : (∑ i : Fin N, ∑ j : Fin N,
        (Fxᵀ * Sx) i j * (1 : Matrix (Fin N) (Fin N) ℝ) i j) =
        ∑ i : Fin N, ∑ k : Fin N, Fx k i * Sx k i :=
      Finset.sum_congr rfl fun i _ ↦ hdiag i
    rw [hsum_diag, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [eshelbyTensor_def, Matrix.frobInner_sub_left, Matrix.frobInner_smul_left, hfrob_one]
  change (W Fx * (N : ℝ) - Matrix.frobInner (Fxᵀ * Sx) 1) + Matrix.frobInner Sx Fx =
    (N : ℝ) * W Fx
  rw [hfrob_mul]
  ring

/-- Shifted Green's identity around an arbitrary origin $x_0 \in \mathbb{R}^N$ for a classical
elastostatic equilibrium $y$ of a $C^2$ stored-energy function $W$ on an admissible mixed boundary
region $R$. -/
theorem greens_identity_sub_origin {N : ℕ} {R : MixedBoundaryRegion N}
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hR : R.IsAdmissibleMixedRegion) (hW : IsStoredEnergy W)
    (hy : IsClassicalEquilibrium W R.region y) (x₀ : EuclideanSpace ℝ (Fin N)) :
    (N : ℝ) * ∫ x in R.region, W (deformationGradOn R.region y x) =
      ∫ x in frontier R.region,
        (⟪x - x₀, R.outwardNormal x⟫_ℝ * W (deformationGradOn R.region y x) +
          ⟪(piolaStress W (deformationGradOn R.region y x)).toEuclideanLin (R.outwardNormal x),
            y x - (deformationGradOn R.region y x).toEuclideanLin (x - x₀)⟫_ℝ)
        ∂R.surfaceMeasure := by
  obtain ⟨hy2, hy1, hlin, hdivS⟩ := isClassicalEquilibrium_iff.mp hy
  let F : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ := deformationGradOn R.region y
  let S : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ := fun x ↦ piolaStress W (F x)
  let P : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ := eshelbyTensor W R.region y
  let V₁ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ (P x)ᵀ.toEuclideanLin (x - x₀)
  let V₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ (S x)ᵀ.toEuclideanLin (y x)
  let V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦ V₁ x + V₂ x
  have hF_cont : ContinuousOn F R.region :=
    continuousOn_deformationGradOn hR.uniqueDiffOn_region hy1
  have hWF_cont : ContinuousOn (fun x ↦ W (F x)) R.region :=
    (isStoredEnergy_iff.mp hW).continuousOn.comp hF_cont hlin
  have hS_cont : ContinuousOn S R.region :=
    (contDiffOn_piolaStress hW).continuousOn.comp hF_cont hlin
  have hP_cont : ContinuousOn P R.region :=
    (hWF_cont.smul continuousOn_const).sub
      (((transposeCLM N).continuous.comp_continuousOn hF_cont).mul hS_cont)
  have hV_cont : ContinuousOn V R.region :=
    (continuousOn_transpose_toEuclideanLin hP_cont
      (continuousOn_id.sub continuousOn_const)).add
      (continuousOn_transpose_toEuclideanLin hS_cont hy1.continuousOn)
  have hF_c1 : ContDiffOn ℝ 1 F (interior R.region) := contDiffOn_deformationGradOn_interior hy2
  have hWF_c1 : ContDiffOn ℝ 1 (fun x ↦ W (F x)) (interior R.region) :=
    ((isStoredEnergy_iff.mp hW).of_le (by norm_num)).comp hF_c1
      fun x hx ↦ hlin x (interior_subset hx)
  have hS_c1 : ContDiffOn ℝ 1 S (interior R.region) :=
    (contDiffOn_piolaStress hW).comp hF_c1 fun x hx ↦ hlin x (interior_subset hx)
  have hP_c1 : ContDiffOn ℝ 1 P (interior R.region) :=
    (hWF_c1.smul contDiffOn_const).sub
      (((transposeCLM N).contDiff.comp_contDiffOn hF_c1).mul hS_c1)
  have hV_c1 : ContDiffOn ℝ 1 V (interior R.region) :=
    (contDiffOn_transpose_toEuclideanLin hP_c1
      (contDiffOn_id.sub contDiffOn_const)).add
      (contDiffOn_transpose_toEuclideanLin hS_c1 (hy1.mono interior_subset))
  have hdiv_int : ∀ x ∈ interior R.region, fderivDivergence V x = (N : ℝ) * W (F x) := by
    intro x hx
    have hnhds : interior R.region ∈ 𝓝 x := isOpen_interior.mem_nhds hx
    have hP_diff : DifferentiableAt ℝ P x := (hP_c1.contDiffAt hnhds).differentiableAt one_ne_zero
    have hS_diff : DifferentiableAt ℝ S x := (hS_c1.contDiffAt hnhds).differentiableAt one_ne_zero
    have hy_diff : DifferentiableAt ℝ y x :=
      ((hy1.mono interior_subset).contDiffAt hnhds).differentiableAt one_ne_zero
    have hV₁_diff : DifferentiableAt ℝ V₁ x :=
      ((contDiffOn_transpose_toEuclideanLin hP_c1
        (contDiffOn_id.sub contDiffOn_const)).contDiffAt hnhds).differentiableAt one_ne_zero
    have hV₂_diff : DifferentiableAt ℝ V₂ x :=
      ((contDiffOn_transpose_toEuclideanLin hS_c1
        (hy1.mono interior_subset)).contDiffAt hnhds).differentiableAt one_ne_zero
    have hdiv_add : fderivDivergence V x = fderivDivergence V₁ x + fderivDivergence V₂ x := by
      simp only [fderivDivergence_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let pj : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj j
      have h₁ : DifferentiableAt ℝ (fun z ↦ V₁ z j) x := pj.differentiableAt.comp x hV₁_diff
      have h₂ : DifferentiableAt ℝ (fun z ↦ V₂ z j) x := pj.differentiableAt.comp x hV₂_diff
      change fderiv ℝ (fun z ↦ V₁ z j + V₂ z j) x (EuclideanSpace.single j 1) = _
      rw [fderiv_fun_add h₁ h₂]; rfl
    have hu₁_mat : Matrix.deformationMatrix (fun z ↦ z - x₀) x = 1 := by
      have hsub_eq : (fun z : EuclideanSpace ℝ (Fin N) ↦ z - x₀) =
          fun z ↦ (1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin z + (-x₀) := by
        ext z i; simp [sub_eq_add_neg]
      rw [hsub_eq, Matrix.deformationMatrix_affine]
    have hdiv₁ : fderivDivergence V₁ x = Matrix.frobInner (P x) 1 := by
      dsimp only [V₁]
      rw [fderivDivergence_transpose_toEuclideanLin hP_diff
        (differentiableAt_fun_id.sub_const x₀),
        matrixDiv_eshelbyTensor_eq_zero hW hy x hx, inner_zero_left, zero_add, hu₁_mat]
    have hdiv₂ : fderivDivergence V₂ x = Matrix.frobInner (S x) (F x) := by
      dsimp only [V₂]
      rw [fderivDivergence_transpose_toEuclideanLin hS_diff hy_diff, hdivS x hx,
        inner_zero_left, zero_add, ← deformationGradOn_eq_deformationMatrix_of_mem_interior hx]
    rw [hdiv_add, hdiv₁, hdiv₂]
    exact frobInner_eshelbyTensor_one_add W R.region y x
  obtain ⟨C, hC⟩ :=
    hR.isCompact_region.exists_bound_of_continuousOn (continuousOn_const.mul hWF_cont)
  have hV_bdd : ∃ C : ℝ, ∀ x ∈ interior R.region, ‖fderivDivergence V x‖ ≤ C :=
    ⟨C, fun x hx ↦ by rw [hdiv_int x hx]; exact hC x (interior_subset hx)⟩
  obtain ⟨_, _, hgg⟩ := hR.divergence_theorem hV_cont hV_c1 hV_bdd
  have hlhs : ∫ x in R.region, fderivDivergence V x =
      (N : ℝ) * ∫ x in R.region, W (F x) := by
    have hae : fderivDivergence V =ᵐ[volume.restrict R.region] fun x ↦ (N : ℝ) * W (F x) :=
      (ae_mem_interior_of_isAdmissibleMixedRegion hR).mono hdiv_int
    rw [integral_congr_ae hae, integral_const_mul]
  have hbdy : ∀ x : EuclideanSpace ℝ (Fin N),
      ⟪V x, R.outwardNormal x⟫_ℝ =
        ⟪x - x₀, R.outwardNormal x⟫_ℝ * W (F x) +
          ⟪(S x).toEuclideanLin (R.outwardNormal x),
            y x - (F x).toEuclideanLin (x - x₀)⟫_ℝ := by
    intro x
    let n := R.outwardNormal x
    have hone_n : (1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin n = n := by ext i; simp
    have hmul_n : ((F x)ᵀ * S x).toEuclideanLin n =
        (F x)ᵀ.toEuclideanLin ((S x).toEuclideanLin n) := by
      ext i
      change (((F x)ᵀ * S x) *ᵥ n.ofLp) i = ((F x)ᵀ *ᵥ (S x *ᵥ n.ofLp)) i
      rw [Matrix.mulVec_mulVec]
    dsimp only [V, V₁, V₂, P]
    rw [inner_add_left, inner_transpose_toEuclideanLin, inner_transpose_toEuclideanLin,
      eshelbyTensor_def, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      hone_n, hmul_n, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      inner_transpose_toEuclideanLin]
    dsimp only [F, S, n]
    rw [real_inner_comm (R.outwardNormal x) (x - x₀),
      real_inner_comm _ ((deformationGradOn R.region y x).toEuclideanLin (x - x₀)),
      inner_sub_right ((piolaStress W (deformationGradOn R.region y x)).toEuclideanLin
        (R.outwardNormal x))]
    ring
  rw [← hlhs, hgg]
  simp_rw [hbdy]
  rfl

/-- Green's identity for any classical elastostatic equilibrium $y$ of a $C^2$ stored-energy
function $W$ on an admissible mixed boundary region $R$:
$$N \int_\Omega W(\nabla y)\,dx =
  \int_{\partial\Omega} \bigl((x \cdot n) W(\nabla y) + S(\nabla y) n \cdot (y - (\nabla y) x)\bigr)
  \,d\mathcal{H}^{N-1}.$$ -/
theorem greens_identity {N : ℕ} {R : MixedBoundaryRegion N}
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hR : R.IsAdmissibleMixedRegion) (hW : IsStoredEnergy W)
    (hy : IsClassicalEquilibrium W R.region y) :
    (N : ℝ) * ∫ x in R.region, W (deformationGradOn R.region y x) =
      ∫ x in frontier R.region,
        (⟪x, R.outwardNormal x⟫_ℝ * W (deformationGradOn R.region y x) +
          ⟪(piolaStress W (deformationGradOn R.region y x)).toEuclideanLin (R.outwardNormal x),
            y x - (deformationGradOn R.region y x).toEuclideanLin x⟫_ℝ)
        ∂R.surfaceMeasure := by
  simpa using greens_identity_sub_origin hR hW hy 0

end Papers.arxiv_2504_09600
