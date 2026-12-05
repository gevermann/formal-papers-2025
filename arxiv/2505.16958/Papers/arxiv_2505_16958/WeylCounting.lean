module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Global
   hypoellipticity of systems of Fourier multipliers on compact Lie groups", arXiv:2505.16958,
   https://arxiv.org/abs/2505.16958. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16958.CompactLieLaplacian

import PaperLib.RepresentationTheory.Continuous.CompactLieMollifier
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.RepresentationTheory.Compact.Integrated

/-!
# Weyl Counting, Matrix Coefficient Seminorm Bounds, and Summability on Compact Lie Groups

This module proves the chart $C^k$-seminorm polynomial growth estimates for smooth irreducible
unitary matrix coefficients and the Weyl counting / dimension / dyadic-shell summability bounds
on compact smooth Lie groups:

1. **Chart $C^k$ polynomial bounds on matrix coefficients**:
   `exists_chart_iteratedFDeriv_rep_bound`, `exists_chartCkSeminorm_repEntrySmooth_bound`, and
   `exists_chartCkSeminorm_conjRepEntrySmooth_bound`.
2. **Radial mollifier trace convolution formula**: for the conjugation-invariant radial mollifier
   `φ_r` built from a locally bi-Lipschitz trace metric `traceDist Δ` and a smooth bump `φ`,
   every irreducible unitary model acts on `φ_r` via `integratedOperator` by a scalar multiple
   `radialMollifierEigenvalue` of the identity, and its trace satisfies the spectral lower bound
   on the shell `⟨ξ⟩ ≤ R`.
3. **Weyl counting, dimension bound, and dyadic summability**:
   * `exists_weyl_dim_sq_sum_le`: $\sum_{\langle \xi \rangle \le R} d_\xi^2 \le C_1 R^{n}$
     (where $n = \dim G$).
   * `exists_dim_le_japaneseBracket_rpow`: $d_\xi \le C_G \langle \xi \rangle^{n/2}$
     (Section 3, line 655 of `main.tex`).
   * `finite_japaneseBracket_le`:
     finiteness of $\{\xi \in \widehat{G} \mid \langle \xi \rangle \le R\}$.
   * `summable_dim_sq_japaneseBracket_rpow`: summability of
     $\sum_{\xi} d_\xi^2 \langle \xi \rangle^{-s}$ for $s > n$.

## Main declarations

* `Papers.«arxiv-2505.16958».norm_infinitesimalRep_lieOrthoBasis_le`
* `Papers.«arxiv-2505.16958».exists_chart_iteratedFDeriv_rep_bound`
* `Papers.«arxiv-2505.16958».exists_chartCkSeminorm_repEntrySmooth_bound`
* `Papers.«arxiv-2505.16958».exists_chartCkSeminorm_conjRepEntrySmooth_bound`
* `Papers.«arxiv-2505.16958».exists_weyl_dim_sq_sum_le`
* `Papers.«arxiv-2505.16958».exists_dim_le_japaneseBracket_rpow`
* `Papers.«arxiv-2505.16958».finite_japaneseBracket_le`
* `Papers.«arxiv-2505.16958».summable_dim_sq_japaneseBracket_rpow`

## Source correspondence

* `main.tex`: Section 2.1 (line 384, growth of eigenvalues
  $\langle \xi \rangle$ used for $\bigcap_s H^s = C^\infty$ and $\bigcup_s H^s = \mathcal{D}'$)
  and Section 3 (line 655, $d_\xi \le C_G \langle \xi \rangle^{d/2}$).
-/

public section

open Filter Finset Function Manifold MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Matrix NNReal TauCeti.ManifoldWeakWhitney

namespace Papers.arxiv_2505_16958

/-! ### 1. Infinitesimal Norm Bound and Matrix Coefficient Chart-Jet Polynomial Bounds -/

section ChartJetBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G]

private lemma norm_infinitesimalRep_basis_le (m : TauCeti.IrrepModel ℂ G)
    (k : Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G))) (β : Fin m.dim) :
    ‖infinitesimalRep m (lieOrthoBasis E G k) (m.basis β)‖ ≤
      Real.sqrt ((m.dim : ℝ) * laplaceEigenvalue (E := E) m) := by
  have hle1 : ‖infinitesimalRep m (lieOrthoBasis E G k) (m.basis β)‖ ^ 2 ≤
      ∑ i : Fin m.dim, ‖infinitesimalRep m (lieOrthoBasis E G k) (m.basis i)‖ ^ 2 :=
    Finset.single_le_sum (f := fun i ↦ ‖infinitesimalRep m (lieOrthoBasis E G k) (m.basis i)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ β)
  have hle2 : ∑ i : Fin m.dim, ‖infinitesimalRep m (lieOrthoBasis E G k) (m.basis i)‖ ^ 2 ≤
      ∑ k' : Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)),
        ∑ i : Fin m.dim, ‖infinitesimalRep m (lieOrthoBasis E G k') (m.basis i)‖ ^ 2 :=
    Finset.single_le_sum (f := fun k' ↦
        ∑ i : Fin m.dim, ‖infinitesimalRep m (lieOrthoBasis E G k') (m.basis i)‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have hsum_eq :
      (∑ k' : Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)),
        ∑ i : Fin m.dim, ‖infinitesimalRep m (lieOrthoBasis E G k') (m.basis i)‖ ^ 2) =
      (m.dim : ℝ) * laplaceEigenvalue (E := E) m := by
    rw [laplaceEigenvalue_def, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr m.dim_pos.ne'),
      one_mul]
  exact Real.le_sqrt_of_sq_le (hle1.trans (hle2.trans_eq hsum_eq))

/-- Operator-norm bound `‖dπ_m(X_k)‖ ≤ d_m^(3/2) * ν_m^(1/2)` on the orthonormal Lie basis. -/
theorem norm_infinitesimalRep_lieOrthoBasis_le (m : TauCeti.IrrepModel ℂ G)
    (k : Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G))) :
    ‖infinitesimalRep m (lieOrthoBasis E G k)‖ ≤
      (m.dim : ℝ) * Real.sqrt ((m.dim : ℝ) * laplaceEigenvalue (E := E) m) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv : v = ∑ β : Fin m.dim, (m.basis.repr v).ofLp β • m.basis β := by
    simpa [OrthonormalBasis.repr_apply_apply] using (m.basis.sum_repr v).symm
  conv_lhs => rw [hv, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ β : Fin m.dim, ‖infinitesimalRep m (lieOrthoBasis E G k)
          ((m.basis.repr v).ofLp β • m.basis β)‖
      ≤ ∑ _β : Fin m.dim, ‖v‖ * Real.sqrt ((m.dim : ℝ) * laplaceEigenvalue (E := E) m) := by
          refine Finset.sum_le_sum fun β _ ↦ ?_
          rw [map_smul, norm_smul]
          have hc : ‖(m.basis.repr v).ofLp β‖ ≤ ‖v‖ := by
            simpa using PiLp.norm_apply_le (m.basis.repr v) β
          exact mul_le_mul hc (norm_infinitesimalRep_basis_le m k β) (norm_nonneg _) (norm_nonneg _)
    _ = (m.dim : ℝ) * Real.sqrt ((m.dim : ℝ) * laplaceEigenvalue (E := E) m) * ‖v‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private noncomputable def frameVecField
    (j : Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G))) : G → E :=
  let _ : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  mulInvariantVectorField (leftInvariantDerivationEquivGroupLieAlgebra
    BoundarylessManifold.isInteriorPoint (lieOrthoBasis E G j))

private lemma contMDiff_frameVecField
    (j : Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G))) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun y : G ↦ (⟨y, frameVecField (E := E) (G := G) j y⟩ : TangentBundle 𝓘(ℝ, E) G)) := by
  have : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  have : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  exact contMDiff_mulInvariantVectorField_infty _

private noncomputable def frameChartPullback (x₀ : G)
    (j : Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G))) (z : E) : E :=
  VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
    (frameVecField (E := E) (G := G) j) z

private lemma contDiffOn_frameChartPullback (x₀ : G)
    (j : Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G))) :
    ContDiffOn ℝ ∞ (frameChartPullback (E := E) (G := G) x₀ j)
      (extChartAt 𝓘(ℝ, E) x₀).target := by
  have : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  have : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  have h := (contMDiff_frameVecField (E := E) (G := G) j).contMDiffOn (s := Set.univ)
    |>.contDiffOn_mpullback_extChartAt_symm (x := x₀) (n := ∞) (by simp)
  rw [Set.preimage_univ, Set.inter_univ, (isOpen_extChartAt_target x₀).interior_eq] at h
  exact h

private noncomputable def chartFrameDerivMap (x₀ : G) (z : E) :
    (Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)) → ℝ) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun c := ∑ j, c j • frameChartPullback (E := E) (G := G) x₀ j z
      map_add' c₁ c₂ := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' r c := by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [← smul_smul] }

private lemma contDiffOn_chartFrameDerivMap (x₀ : G) :
    ContDiffOn ℝ ∞ (chartFrameDerivMap (E := E) (G := G) x₀)
      (extChartAt 𝓘(ℝ, E) x₀).target := by
  let U := (extChartAt 𝓘(ℝ, E) x₀).target
  let d := Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)
  let Φ : (Fin d → E) →L[ℝ] ((Fin d → ℝ) →L[ℝ] E) :=
    LinearMap.toContinuousLinearMap
      { toFun v := LinearMap.toContinuousLinearMap
          { toFun c := ∑ j, c j • v j
            map_add' c₁ c₂ := by simp [add_smul, Finset.sum_add_distrib]
            map_smul' r c := by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ (smul_smul r (c j) (v j)).symm }
        map_add' v₁ v₂ := by ext c; simp [smul_add, Finset.sum_add_distrib]
        map_smul' r v := by
          ext c; simp only [Pi.smul_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
            AddHom.coe_mk, FunLike.coe_smul, Finset.smul_sum, RingHom.id_apply]
          exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _ }
  exact Φ.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun j ↦ contDiffOn_frameChartPullback x₀ j)

private lemma chartFrameDerivMap_isInvertible (x₀ : G) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    (chartFrameDerivMap (E := E) (G := G) x₀ z).IsInvertible := by
  have : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  have : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  let φ := extChartAt 𝓘(ℝ, E) x₀
  let y := φ.symm z
  have hy_src : y ∈ φ.source := φ.map_target hz
  let e_alg := leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓘(ℝ, E)) (G := G)
    BoundarylessManifold.isInteriorPoint
  have hfin : Module.finrank ℝ (Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)) → ℝ) =
      Module.finrank ℝ E := by rw [Module.finrank_fin_fun, e_alg.finrank_eq]; rfl
  have hinj : Function.Injective (chartFrameDerivMap (E := E) (G := G) x₀ z) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    let fv : Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)) → TangentSpace 𝓘(ℝ, E) y :=
      fun j ↦ frameVecField (E := E) (G := G) j y
    let Lφ : TangentSpace 𝓘(ℝ, E) y →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y
    have hpull : ∀ j, frameChartPullback (E := E) (G := G) x₀ j z = Lφ (fv j) := fun j ↦ by
      have hm := VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv
        (I := 𝓘(ℝ, E)) (x := x₀) (frameVecField (E := E) (G := G) j) hy_src
      rw [φ.right_inv hz] at hm
      exact hm (by rw [(𝓘(ℝ, E)).range_eq_univ]; exact Filter.univ_mem)
    change ∑ j, c j • frameChartPullback (E := E) (G := G) x₀ j z = 0 at hc
    simp_rw [hpull, ← map_smul, ← map_sum] at hc
    have hinv_φ : Function.Injective Lφ := by
      have hcomp := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, E)) hy_src
      rw [(𝓘(ℝ, E)).range_eq_univ, mfderivWithin_univ] at hcomp
      intro u v huv
      have hu := DFunLike.congr_fun hcomp u
      have hv := DFunLike.congr_fun hcomp v
      simp only [ContinuousLinearMap.comp_apply] at hu hv
      exact hu.symm.trans ((congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ y)) huv).trans hv)
    have hsum_y : (∑ j, c j • fv j) = 0 := hinv_φ (hc.trans (map_zero Lφ).symm)
    have hsum_vec : (∑ j, c j • e_alg (lieOrthoBasis E G j)) = 0 := by
      let Ly := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w : G ↦ y⁻¹ * w) y
      let T : TangentSpace 𝓘(ℝ, E) (y⁻¹ * y) ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (1 : G) :=
        tangentSpaceCast 𝓘(ℝ, E) (y⁻¹ * y) 1
      have h0 : T (Ly (∑ j, c j • fv j)) = 0 := by rw [hsum_y, map_zero, map_zero]
      rw [map_sum, map_sum] at h0
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hL : T (Ly (fv j)) = e_alg (lieOrthoBasis E G j) :=
        TauCeti.mfderiv_inv_mul_mulInvariantVectorField (e_alg (lieOrthoBasis E G j)) y
      rw [map_smul, map_smul, hL]
    have hlin : LinearIndependent ℝ (lieOrthoBasis E G) := by
      rw [Fintype.linearIndependent_iff]; intro a ha i
      have h0 : lieBilinForm E G (lieOrthoBasis E G i) (∑ j, a j • lieOrthoBasis E G j) = 0 := by
        rw [ha, map_zero]
      rw [map_sum] at h0
      simp_rw [map_smul, smul_eq_mul, lieBilinForm_lieOrthoBasis, mul_ite, mul_one, mul_zero] at h0
      simpa using h0
    have hsum_der : (∑ j, c j • lieOrthoBasis E G j) = 0 := by
      apply e_alg.injective; rw [map_sum, map_zero]; simp_rw [map_smul]; exact hsum_vec
    exact funext fun j ↦ linearIndependent_iff'.mp hlin Finset.univ c hsum_der j (Finset.mem_univ j)
  exact ⟨(LinearEquiv.ofBijective _ ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp
      hinj⟩).toContinuousLinearEquiv, rfl⟩

private noncomputable def chartFrameInvMap (x₀ : G) (z : E) :
    E →L[ℝ] (Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)) → ℝ) :=
  (chartFrameDerivMap (E := E) (G := G) x₀ z).inverse

private lemma contDiffOn_chartFrameInvMap (x₀ : G) :
    ContDiffOn ℝ ∞ (chartFrameInvMap (E := E) (G := G) x₀)
      (extChartAt 𝓘(ℝ, E) x₀).target := by
  have : CompleteSpace (Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)) → ℝ) :=
    FiniteDimensional.completeSpace ℝ _
  exact (contDiffOn_chartFrameDerivMap x₀).clm_inverse fun _ hz ↦
    chartFrameDerivMap_isInvertible x₀ hz

private lemma sum_chartFrameInvMap_smul_frameChartPullback (x₀ : G) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (v : E) :
    ∑ j, chartFrameInvMap (E := E) (G := G) x₀ z v j •
      frameChartPullback (E := E) (G := G) x₀ j z = v :=
  (chartFrameDerivMap_isInvertible x₀ hz).self_apply_inverse v

private lemma fderivWithin_rep_comp_extChartAt_symm (m : TauCeti.IrrepModel ℂ G) (x₀ : G) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (v : E) :
    fderivWithin ℝ (m.rep ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (extChartAt 𝓘(ℝ, E) x₀).target z v =
      ∑ j, chartFrameInvMap (E := E) (G := G) x₀ z v j •
        (m.rep ((extChartAt 𝓘(ℝ, E) x₀).symm z) ∘L infinitesimalRep m (lieOrthoBasis E G j)) := by
  have : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  have : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  let φ := extChartAt 𝓘(ℝ, E) x₀
  let y := φ.symm z
  let V := EuclideanSpace ℂ (Fin m.dim)
  have hrep_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℂ] V) m.rep y :=
    ((IrrepModel.contMDiff_rep m).mdifferentiable (by simp)).mdifferentiableAt
  let Dφinv : E →L[ℝ] TangentSpace 𝓘(ℝ, E) y := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm z
  let Dmrep : TangentSpace 𝓘(ℝ, E) y →L[ℝ] (V →L[ℂ] V) :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℂ] V) m.rep y
  have hmf : fderivWithin ℝ (m.rep ∘ φ.symm) φ.target z v = Dmrep (Dφinv v) := by
    have hmd_symm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm z :=
      (mdifferentiableWithinAt_extChartAt_symm hz).mdifferentiableAt
        (by rw [(𝓘(ℝ, E)).range_eq_univ]; exact Filter.univ_mem)
    have hcomp := DFunLike.congr_fun (mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
      (I'' := 𝓘(ℝ, V →L[ℂ] V)) z hrep_md hmd_symm) v
    rw [mfderiv_eq_fderiv] at hcomp
    rwa [fderivWithin_of_isOpen (isOpen_extChartAt_target x₀) hz]
  let fv : Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)) → TangentSpace 𝓘(ℝ, E) y :=
    fun j ↦ frameVecField (E := E) (G := G) j y
  have hv_expand : Dφinv v = ∑ j, chartFrameInvMap (E := E) (G := G) x₀ z v j • fv j := by
    have h2 : ∀ j, Dφinv (frameChartPullback (E := E) (G := G) x₀ j z) = fv j := fun j ↦ by
      have hm := VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv
        (I := 𝓘(ℝ, E)) (x := x₀) (frameVecField (E := E) (G := G) j) (φ.map_target hz)
      rw [φ.right_inv hz] at hm
      change Dφinv (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E)
        (extChartAt 𝓘(ℝ, E) x₀).symm (frameVecField (E := E) (G := G) j) z) = fv j
      rw [hm (by rw [(𝓘(ℝ, E)).range_eq_univ]; exact Filter.univ_mem)]
      have hcomp := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, E))
        (φ.map_target hz)
      rw [φ.right_inv hz, (𝓘(ℝ, E)).range_eq_univ, mfderivWithin_univ] at hcomp
      exact DFunLike.congr_fun hcomp (fv j)
    conv_lhs => rw [← sum_chartFrameInvMap_smul_frameChartPullback x₀ hz v, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, h2 j]
  rw [hmf, hv_expand, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul]; congr 1
  let Xj := lieOrthoBasis E G j
  let wj := leftInvariantDerivationEquivGroupLieAlgebra BoundarylessManifold.isInteriorPoint Xj
  let mulLeft : (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V) :=
    (ContinuousLinearMap.compL ℂ V V V (m.rep y)).restrictScalars ℝ
  have hcomp_deriv := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, V →L[ℂ] V))
    (1 : G) (by rw [mul_one]; exact hrep_md) (mdifferentiableAt_mul_left (a := y))
  have hL_deriv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℂ] V) (fun u : G ↦ m.rep (y * u)) 1 =
      (mulLeft : TangentSpace 𝓘(ℝ, V →L[ℂ] V) (m.rep 1) →L[ℝ]
        TangentSpace 𝓘(ℝ, V →L[ℂ] V) (m.rep (y * 1))).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℂ] V) m.rep 1) := by
    have hfun : (fun u : G ↦ m.rep (y * u)) = mulLeft ∘ m.rep := by
      ext u w; simp [mulLeft, map_mul]
    rw [hfun, mfderiv_comp (1 : G) (mulLeft.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
      ((IrrepModel.contMDiff_rep m).mdifferentiable (by simp)).mdifferentiableAt,
      mfderiv_eq_fderiv, mulLeft.fderiv]; rfl
  have hfv : fv j = ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (y * ·) 1) wj : TangentSpace 𝓘(ℝ, E) y) := by
    change mulInvariantVectorField wj y = _
    exact GroupLieAlgebra.mulInvariantVectorField_apply wj y
  have hpt : Dmrep (fv j) = mulLeft (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℂ] V) m.rep 1 wj) := by
    rw [hfv]
    have hpt1 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℂ] V) m.rep y)
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (y * ·) 1) wj) =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℂ] V) m.rep (y * 1))
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (y * ·) 1) wj) := by rw [mul_one]
    exact hpt1.trans ((DFunLike.congr_fun hcomp_deriv wj).symm.trans
      (DFunLike.congr_fun hL_deriv wj))
  exact hpt.trans (congrArg mulLeft (infinitesimalRep_eq_mfderiv m Xj)).symm

private noncomputable def frameBilinAssembly {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    {d : ℕ} (j : Fin d) (A : V →L[ℂ] V) :
    (E →L[ℝ] (Fin d → ℝ)) →L[ℝ] (V →L[ℂ] V) →L[ℝ] (E →L[ℝ] (V →L[ℂ] V)) :=
  let pr := ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j
  let prePr := (ContinuousLinearMap.compL ℝ E (Fin d → ℝ) ℝ) pr
  let postA := ((ContinuousLinearMap.compL ℂ V V V).flip A).restrictScalars ℝ
  let sm := ContinuousLinearMap.smulRightL ℝ E (V →L[ℂ] V)
  ((ContinuousLinearMap.compL ℝ (V →L[ℂ] V) (V →L[ℂ] V) (E →L[ℝ] (V →L[ℂ] V))).flip postA).comp
    (sm.comp prePr)

omit [FiniteDimensional ℝ E] in
private lemma frameBilinAssembly_apply {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    {d : ℕ} (j : Fin d) (A : V →L[ℂ] V)
    (fω : E →L[ℝ] (Fin d → ℝ)) (T : V →L[ℂ] V) (v : E) :
    frameBilinAssembly (E := E) j A fω T v = fω v j • (T ∘L A) := rfl

omit [FiniteDimensional ℝ E] in
private lemma norm_frameBilinAssembly_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    {d : ℕ} (j : Fin d) (A : V →L[ℂ] V) :
    ‖frameBilinAssembly (E := E) j A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun fω ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [frameBilinAssembly_apply, norm_smul, Real.norm_eq_abs]
  have hj : |fω v j| ≤ ‖fω‖ * ‖v‖ := (norm_le_pi_norm (fω v) j).trans (fω.le_opNorm v)
  calc |fω v j| * ‖T ∘L A‖ ≤ (‖fω‖ * ‖v‖) * (‖T‖ * ‖A‖) :=
        mul_le_mul hj (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (by positivity)
    _ = ‖A‖ * ‖fω‖ * ‖T‖ * ‖v‖ := by ring

omit [FiniteDimensional ℝ E] in
private lemma norm_iteratedFDerivWithin_frameBilin_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    {d : ℕ} (j : Fin d) (A : V →L[ℂ] V)
    {f : E → (E →L[ℝ] (Fin d → ℝ))} {g : E → (V →L[ℂ] V)} {U : Set E} {z : E}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (hU : UniqueDiffOn ℝ U) (hz : z ∈ U)
    {k : ℕ} {M₁ M₂ CA : ℝ} (hCA : ‖A‖ ≤ CA)
    (hf_bd : ∀ i ≤ k, ‖iteratedFDerivWithin ℝ i f U z‖ ≤ M₁)
    (hg_bd : ∀ i ≤ k, ‖iteratedFDerivWithin ℝ i g U z‖ ≤ M₂) :
    ‖iteratedFDerivWithin ℝ k (fun w ↦ frameBilinAssembly (E := E) j A (f w) (g w)) U z‖ ≤
      CA * (2 ^ k * M₁ * M₂) := by
  have hbi := (frameBilinAssembly (E := E) j A).norm_iteratedFDerivWithin_le_of_bilinear
    (hf.of_le (by simp)) (hg.of_le (by simp)) hU hz (le_refl (k : ℕ∞ω))
  have hsum : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
      ‖iteratedFDerivWithin ℝ i f U z‖ * ‖iteratedFDerivWithin ℝ (k - i) g U z‖) ≤
      2 ^ k * M₁ * M₂ := by
    have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (hf_bd 0 (Nat.zero_le k))
    have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (hg_bd 0 (Nat.zero_le k))
    have hle : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i f U z‖ * ‖iteratedFDerivWithin ℝ (k - i) g U z‖) ≤
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * M₁ * M₂ := Finset.sum_le_sum fun i hi ↦
      mul_le_mul (mul_le_mul_of_nonneg_left (hf_bd i (Finset.mem_range_succ_iff.mp hi))
        (Nat.cast_nonneg _)) (hg_bd (k - i) (Nat.sub_le k i)) (norm_nonneg _) (by positivity)
    refine hle.trans_eq ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]; push_cast [← Nat.cast_sum, Nat.sum_range_choose]; ring
  exact hbi.trans (mul_le_mul ((norm_frameBilinAssembly_le j A).trans hCA) hsum
    (Finset.sum_nonneg fun _ _ ↦ by positivity) ((norm_nonneg A).trans hCA))

private noncomputable def repScale (m : TauCeti.IrrepModel ℂ G) : ℝ :=
  (m.dim : ℝ) ^ 2 * (1 + laplaceEigenvalue (E := E) m) ^ ((1 : ℝ) / 2)

private lemma one_le_repScale (m : TauCeti.IrrepModel ℂ G) : 1 ≤ repScale (E := E) m := by
  have hd1 : (1 : ℝ) ≤ (m.dim : ℝ) := by exact_mod_cast m.dim_pos
  have hnu : (0 : ℝ) ≤ laplaceEigenvalue (E := E) m := laplaceEigenvalue_nonneg m
  exact one_le_mul_of_one_le_of_one_le (by nlinarith) (Real.one_le_rpow (by linarith) (by norm_num))

private lemma norm_infinitesimalRep_le_repScale (m : TauCeti.IrrepModel ℂ G)
    (j : Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G))) :
    ‖infinitesimalRep m (lieOrthoBasis E G j)‖ ≤ repScale (E := E) m := by
  have hnu : 0 ≤ laplaceEigenvalue (E := E) m := laplaceEigenvalue_nonneg m
  have hd1 : (1 : ℝ) ≤ (m.dim : ℝ) := by exact_mod_cast m.dim_pos
  have hsqd : Real.sqrt (m.dim : ℝ) ≤ (m.dim : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hsqnu : Real.sqrt (laplaceEigenvalue (E := E) m) ≤
      (1 + laplaceEigenvalue (E := E) m) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow hnu (by linarith) (by norm_num)
  calc ‖infinitesimalRep m (lieOrthoBasis E G j)‖
      ≤ (m.dim : ℝ) * (Real.sqrt (m.dim : ℝ) * Real.sqrt (laplaceEigenvalue (E := E) m)) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg _)]; exact norm_infinitesimalRep_lieOrthoBasis_le m j
    _ ≤ (m.dim : ℝ) * ((m.dim : ℝ) * (1 + laplaceEigenvalue (E := E) m) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hsqd hsqnu (Real.sqrt_nonneg _)
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = repScale (E := E) m := by dsimp [repScale]; ring

private lemma exists_chart_iteratedFDeriv_rep_bound_le (x₀ : G)
    (K : TopologicalSpace.Compacts (extChartAt 𝓘(ℝ, E) x₀).target) (k : ℕ) :
    ∃ C > 0, ∀ j ≤ k, ∀ (m : TauCeti.IrrepModel ℂ G), ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ j
          (m.rep ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (extChartAt 𝓘(ℝ, E) x₀).target z‖ ≤
        C * (repScale (E := E) m) ^ j := by
  have : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  have : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  let U := (extChartAt 𝓘(ℝ, E) x₀).target
  have hU_ud : UniqueDiffOn ℝ U := (isOpen_extChartAt_target x₀).uniqueDiffOn
  have hK_sub : (Subtype.val '' (K : Set U)) ⊆ U := fun _ ⟨w, _, hw⟩ ↦ hw ▸ w.2
  have hK_comp : IsCompact (Subtype.val '' (K : Set U)) := K.isCompact.image continuous_subtype_val
  induction k with
  | zero =>
    refine ⟨1, one_pos, fun j hj m z _ ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    rw [norm_iteratedFDerivWithin_zero, pow_zero, mul_one, Function.comp_apply]
    exact m.isUnitary.norm_le_one _
  | succ k ih =>
    obtain ⟨Ck, hCk_pos, hCk⟩ := ih
    let d := Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)
    obtain ⟨Aω, hAω⟩ := ((contDiffOn_chartFrameInvMap (E := E) (G := G) x₀).of_le
      (by simp : (k : ℕ∞ω) ≤ ∞)).exists_bound_iteratedFDerivWithin hU_ud hK_comp hK_sub
    let Mω : ℝ := max 0 Aω
    have hMω : ∀ i ≤ k, ∀ z ∈ K,
        ‖iteratedFDerivWithin ℝ i (chartFrameInvMap (E := E) (G := G) x₀) U z‖ ≤ Mω :=
      fun i hi z hz ↦ (hAω i hi z ⟨z, hz, rfl⟩).trans (le_max_right _ _)
    let Cstep : ℝ := ((d : ℝ) + 1) * (2 ^ k * (Mω + 1) * Ck)
    let C : ℝ := max Ck Cstep
    refine ⟨C, lt_of_lt_of_le hCk_pos (le_max_left _ _), fun r hr m z hz ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hr with hr_lt | rfl
    · exact (hCk r (Nat.lt_succ_iff.mp hr_lt) m z hz).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (pow_nonneg (zero_le_one.trans (one_le_repScale (E := E) m)) _))
    · have hrep_cd : ContDiffOn ℝ ∞ (m.rep ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) U :=
        ((IrrepModel.contMDiff_rep m).comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn
      let term : Fin d → E → (E →L[ℝ]
          (EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim))) :=
        fun j w ↦ frameBilinAssembly j (infinitesimalRep m (lieOrthoBasis E G j))
          (chartFrameInvMap (E := E) (G := G) x₀ w) (m.rep ((extChartAt 𝓘(ℝ, E) x₀).symm w))
      have hfun : EqOn (fderivWithin ℝ (m.rep ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) U)
          (fun w : E ↦ ∑ j : Fin d, term j w) U := fun w hw ↦
        ContinuousLinearMap.ext fun v ↦ by
          rw [fderivWithin_rep_comp_extChartAt_symm m x₀ hw v, sum_apply]
          exact Finset.sum_congr rfl fun j _ ↦ (frameBilinAssembly_apply _ _ _ _ _).symm
      rw [← norm_iteratedFDerivWithin_fderivWithin hU_ud z.2, iteratedFDerivWithin_congr hfun z.2]
      have hterm_cd : ∀ j : Fin d, ContDiffOn ℝ k (term j) U := fun j ↦
        (frameBilinAssembly j (infinitesimalRep m
          (lieOrthoBasis E G j))).isBoundedBilinearMap.contDiff.comp₂_contDiffOn
          ((contDiffOn_chartFrameInvMap x₀).of_le (by simp)) (hrep_cd.of_le (by simp))
      have hsum_eq : iteratedFDerivWithin ℝ k (fun w : E ↦ ∑ j : Fin d, term j w) U z =
          ∑ j : Fin d, iteratedFDerivWithin ℝ k (term j) U z := by
        have hsub : ∀ s : Finset (Fin d),
            iteratedFDerivWithin ℝ k (fun w : E ↦ ∑ j ∈ s, term j w) U z =
              ∑ j ∈ s, iteratedFDerivWithin ℝ k (term j) U z := fun s ↦ by
          classical
          induction s using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            cases k with
            | zero => ext y; simp
            | succ k' => rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero k') _ U]; rfl
          | insert a s ha ihs =>
            simp only [Finset.sum_insert ha]
            rw [fun_iteratedFDerivWithin_add_apply ((hterm_cd a).contDiffWithinAt z.2)
              ((ContDiffOn.sum fun j _ ↦ hterm_cd j).contDiffWithinAt z.2) hU_ud z.2, ihs]
        exact hsub Finset.univ
      rw [hsum_eq]
      have hB_ge1 : 1 ≤ repScale (E := E) m := one_le_repScale (E := E) m
      have hB_pos : 0 < repScale (E := E) m := lt_of_lt_of_le zero_lt_one hB_ge1
      have hterm_le : ∀ j : Fin d, ‖iteratedFDerivWithin ℝ k (term j) U z‖ ≤
          (2 ^ k * (Mω + 1) * Ck) * (repScale (E := E) m) ^ (k + 1) := fun j ↦ by
        refine (norm_iteratedFDerivWithin_frameBilin_le j (infinitesimalRep m (lieOrthoBasis E G j))
          (contDiffOn_chartFrameInvMap x₀) hrep_cd hU_ud z.2
          (norm_infinitesimalRep_le_repScale m j)
          (fun i hi ↦ (hMω i hi z hz).trans (le_add_of_nonneg_right zero_le_one))
          (fun i hi ↦ (hCk i hi m z hz).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB_ge1 hi) hCk_pos.le))).trans_eq ?_
        rw [pow_succ]; ring
      calc ‖∑ j : Fin d, iteratedFDerivWithin ℝ k (term j) U z‖
          ≤ ∑ j : Fin d, ‖iteratedFDerivWithin ℝ k (term j) U z‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin d, (2 ^ k * (Mω + 1) * Ck) * (repScale (E := E) m) ^ (k + 1) :=
              Finset.sum_le_sum fun j _ ↦ hterm_le j
        _ = (d : ℝ) * (2 ^ k * (Mω + 1) * Ck) * (repScale (E := E) m) ^ (k + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ Cstep * (repScale (E := E) m) ^ (k + 1) := by
              have hMω_nn : 0 ≤ Mω := le_max_left _ _
              have hpos : 0 ≤ 2 ^ k * (Mω + 1) * Ck := by positivity
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hpos)
                (pow_nonneg hB_pos.le _)
        _ ≤ C * (repScale (E := E) m) ^ (k + 1) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hB_pos.le _)

/-- Polynomial chart-jet growth bound on `m.rep ∘ (extChartAt 𝓘(ℝ, E) x₀).symm`. -/
theorem exists_chart_iteratedFDeriv_rep_bound (x₀ : G)
    (K : TopologicalSpace.Compacts (extChartAt 𝓘(ℝ, E) x₀).target) (k : ℕ) :
    ∃ C > 0, ∀ (m : TauCeti.IrrepModel ℂ G), ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ k
          (m.rep ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (extChartAt 𝓘(ℝ, E) x₀).target z‖ ≤
        C * ((m.dim : ℝ) ^ 2 * (1 + laplaceEigenvalue (E := E) m) ^ ((1 : ℝ) / 2)) ^ k := by
  obtain ⟨C, hC_pos, hC⟩ := exists_chart_iteratedFDeriv_rep_bound_le (E := E) (G := G) x₀ K k
  exact ⟨C, hC_pos, fun m z hz ↦ hC k le_rfl m z hz⟩

/-- Polynomial chart-$C^k$-seminorm bound on smooth irreducible unitary matrix coefficients
`repEntrySmooth m α β` uniformly in `(m, α, β)`. -/
theorem exists_chartCkSeminorm_repEntrySmooth_bound (x₀ : G)
    (K : TopologicalSpace.Compacts (extChartAt 𝓘(ℝ, E) x₀).target) (k : ℕ) :
    ∃ C > 0, ∀ (m : TauCeti.IrrepModel ℂ G) (α β : Fin m.dim),
      ContMDiffMap.chartCkSeminorm x₀ K k (by simp) (repEntrySmooth (E := E) m α β) ≤
        C * ((m.dim : ℝ) ^ 2 * (1 + laplaceEigenvalue (E := E) m) ^ ((1 : ℝ) / 2)) ^ k := by
  obtain ⟨C, hC_pos, hC⟩ := exists_chart_iteratedFDeriv_rep_bound_le (E := E) (G := G) x₀ K k
  refine ⟨C, hC_pos, fun m α β ↦ ?_⟩
  let V := EuclideanSpace ℂ (Fin m.dim)
  let proj : (V →L[ℂ] V) →L[ℝ] ℂ :=
    ((innerSL ℂ (m.basis α)).comp (ContinuousLinearMap.apply ℂ _ (m.basis β))).restrictScalars ℝ
  have hproj_norm : ‖proj‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
    change ‖⟪m.basis α, T (m.basis β)⟫_ℂ‖ ≤ 1 * ‖T‖
    rw [one_mul]
    calc ‖⟪m.basis α, T (m.basis β)⟫_ℂ‖ ≤ ‖m.basis α‖ * ‖T (m.basis β)‖ := norm_inner_le_norm _ _
      _ = 1 * ‖T (m.basis β)‖ := by rw [m.basis.orthonormal.norm_eq_one]
      _ ≤ 1 * (‖T‖ * ‖m.basis β‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) zero_le_one
      _ = ‖T‖ := by rw [m.basis.orthonormal.norm_eq_one]; ring
  have : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  have hU_ud : UniqueDiffOn ℝ (extChartAt 𝓘(ℝ, E) x₀).target :=
    (isOpen_extChartAt_target x₀).uniqueDiffOn
  have hrep_cd : ContDiffOn ℝ ∞ (m.rep ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
      (extChartAt 𝓘(ℝ, E) x₀).target :=
    ((IrrepModel.contMDiff_rep m).comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn
  refine (ContMDiffMap.chartCkSeminorm_le_iff x₀ K k (by simp) _ (by
    have := laplaceEigenvalue_nonneg (E := E) m; positivity)).mpr
    fun r hr z hz ↦ ?_
  rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply]
  have hcomp : ((repEntrySmooth (E := E) m α β : G → ℂ) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) =
      proj ∘ (m.rep ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) := by
    ext w; simp [proj, repEntrySmooth_apply]
  rw [hcomp]
  have hle := proj.norm_iteratedFDerivWithin_comp_left
    (hrep_cd.contDiffWithinAt z.2) hU_ud z.2 (by simp : (r : ℕ∞ω) ≤ ∞)
  have hB1 : 1 ≤ (m.dim : ℝ) ^ 2 * (1 + laplaceEigenvalue (E := E) m) ^ ((1 : ℝ) / 2) := by
    have hd1 : (1 : ℝ) ≤ (m.dim : ℝ) := by exact_mod_cast m.dim_pos
    have hnu : (0 : ℝ) ≤ laplaceEigenvalue (E := E) m := laplaceEigenvalue_nonneg m
    exact one_le_mul_of_one_le_of_one_le (by nlinarith)
      (Real.one_le_rpow (by linarith) (by norm_num))
  calc ‖iteratedFDerivWithin ℝ r (proj ∘ (m.rep ∘ (extChartAt 𝓘(ℝ, E) x₀).symm))
          (extChartAt 𝓘(ℝ, E) x₀).target z‖
      ≤ ‖proj‖ * ‖iteratedFDerivWithin ℝ r (m.rep ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
          (extChartAt 𝓘(ℝ, E) x₀).target z‖ := hle
    _ ≤ 1 * (C * ((m.dim : ℝ) ^ 2 *
          (1 + laplaceEigenvalue (E := E) m) ^ ((1 : ℝ) / 2)) ^ r) :=
        mul_le_mul hproj_norm (hC r hr m z hz) (norm_nonneg _) zero_le_one
    _ ≤ C * ((m.dim : ℝ) ^ 2 * (1 + laplaceEigenvalue (E := E) m) ^ ((1 : ℝ) / 2)) ^ k := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 hr) hC_pos.le

/-- Polynomial chart-$C^k$-seminorm bound on conjugated smooth matrix coefficients
`conjRepEntrySmooth m α β` uniformly in `(m, α, β)`. -/
theorem exists_chartCkSeminorm_conjRepEntrySmooth_bound (x₀ : G)
    (K : TopologicalSpace.Compacts (extChartAt 𝓘(ℝ, E) x₀).target) (k : ℕ) :
    ∃ C > 0, ∀ (m : TauCeti.IrrepModel ℂ G) (α β : Fin m.dim),
      ContMDiffMap.chartCkSeminorm x₀ K k (by simp) (conjRepEntrySmooth (E := E) m α β) ≤
        C * ((m.dim : ℝ) ^ 2 * (1 + laplaceEigenvalue (E := E) m) ^ ((1 : ℝ) / 2)) ^ k := by
  obtain ⟨C, hC_pos, hC⟩ := exists_chartCkSeminorm_repEntrySmooth_bound (E := E) (G := G) x₀ K k
  refine ⟨C, hC_pos, fun m α β ↦ ?_⟩
  have hconj_eq : (conjRepEntrySmooth (E := E) m α β : G → ℂ) =
      Complex.conjCLE ∘ (repEntrySmooth (E := E) m α β : G → ℂ) := by ext x; simp
  have hnorm_conj : ‖(Complex.conjCLE : ℂ →L[ℝ] ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp
  have hrep_cd : ContDiffOn ℝ ∞
      ((repEntrySmooth (E := E) m α β : G → ℂ) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
      (extChartAt 𝓘(ℝ, E) x₀).target :=
    ((repEntrySmooth (E := E) m α β).contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm x₀)).contDiffOn
  have hrhs_nn : 0 ≤ C * ((m.dim : ℝ) ^ 2 *
      (1 + laplaceEigenvalue (E := E) m) ^ ((1 : ℝ) / 2)) ^ k := by
    have := laplaceEigenvalue_nonneg (E := E) m; positivity
  refine (ContMDiffMap.chartCkSeminorm_le_iff x₀ K k (by simp) _ hrhs_nn).mpr
    fun r hr z hz ↦ ?_
  rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply, hconj_eq, Function.comp_assoc]
  have hle := (Complex.conjCLE : ℂ →L[ℝ] ℂ).norm_iteratedFDerivWithin_comp_left
    (hrep_cd.contDiffWithinAt z.2) (isOpen_extChartAt_target x₀).uniqueDiffOn z.2
    (by simp : (r : ℕ∞ω) ≤ ∞)
  have hbound := (ContMDiffMap.chartCkSeminorm_le_iff x₀ K k (by simp)
    (repEntrySmooth (E := E) m α β) hrhs_nn).mp (hC m α β) r hr z hz
  rw [ContMDiffMap.chartIteratedFDeriv_self_target_apply] at hbound
  exact hle.trans ((mul_le_of_le_one_left (norm_nonneg _) hnorm_conj).trans hbound)

end ChartJetBounds

/-! ### 2. Radial Mollifier Spectral Trace Lower Bound -/

section MollifierTraceBound

open TauCeti.Lie LieGroup

private noncomputable def radialMollifierC {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (φ : ContDiffBump (0 : ℝ)) {ρ : G → ℝ} (hρ_cont : Continuous ρ) (n : ℕ) (r : ℝ) :
    C(G, ℂ) where
  toFun g := (TauCeti.radialMollifier φ ρ n r g : ℂ)
  continuous_toFun :=
    Complex.continuous_ofReal.comp (TauCeti.continuous_radialMollifier (G := G) φ hρ_cont n r)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G]

omit [FiniteDimensional ℝ E] in
private lemma fourierOp_radialMollifierC_eq_smul_id [MeasurableSpace G] [BorelSpace G]
    (φ : ContDiffBump (0 : ℝ)) {ρ : G → ℝ} (hρ_cont : Continuous ρ) (hρ_inv : ∀ g : G, ρ g⁻¹ = ρ g)
    (hρ_conj : ∀ h g : G, ρ (h * g * h⁻¹) = ρ g) (n : ℕ) (r : ℝ)
    (m : TauCeti.IrrepModel ℂ G) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    m.fourierOp (@radialMollifierC G _ _ (topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞) _ _ _
      φ ρ hρ_cont n r) =
      (((m.dim : ℂ)⁻¹ *
        ∫ g, (TauCeti.radialMollifier φ ρ n r g : ℂ) *
          ContRepresentation.character m.rep m.continuous_rep g ∂TauCeti.haarProb G)) •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m.dim)) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let fC := @radialMollifierC G _ _ (topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞) _ _ _ φ ρ hρ_cont n r
  have hfC : ∀ g : G, fC g = (TauCeti.radialMollifier φ ρ n r g : ℂ) := fun _ ↦ rfl
  have hconj : ∀ g h : G, fC (h * g * h⁻¹) = fC g := fun g h ↦
    congrArg ((↑) : ℝ → ℂ) (TauCeti.radialMollifier_conj φ hρ_conj n r h g)
  have hint_eq : m.fourierOp fC =
      ContRepresentation.integratedOperator m.rep m.continuous_rep fC := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hint_int : Integrable (fun x : G ↦ fC x • (m.rep x).adjoint) (TauCeti.haarProb G) :=
      m.integrable_smul_adjoint (TauCeti.integrable_continuousMap G fC)
    rw [TauCeti.IrrepModel.fourierOp_def, ContinuousLinearMap.integral_apply hint_int v,
      ContRepresentation.integratedOperator_apply]
    have hin : (fun x : G ↦ fC x • (m.rep x).adjoint v) =
        fun x : G ↦ fC x⁻¹ • m.rep x⁻¹ v := funext fun x ↦ by
      rw [hfC x, hfC x⁻¹, TauCeti.radialMollifier_inv φ hρ_inv, m.isUnitary.adjoint_eq_inv]
    simp_rw [smul_apply, hin]
    exact MeasureTheory.integral_inv_eq_self (fun x : G ↦ fC x • m.rep x v) (TauCeti.haarProb G)
  have hchar := ContRepresentation.integratedOperator_eq_smul_id m.rep m.continuous_rep hconj
    m.isIrreducible
  simp only [finrank_euclideanSpace_fin] at hchar
  refine hint_eq.trans (hchar.trans ?_)
  rfl

omit [FiniteDimensional ℝ E] in
private lemma radialMollifier_eigenvalue_real [MeasurableSpace G] [BorelSpace G]
    (φ : ContDiffBump (0 : ℝ)) {ρ : G → ℝ} (hρ_cont : Continuous ρ) (hρ_inv : ∀ g : G, ρ g⁻¹ = ρ g)
    (n : ℕ) (r : ℝ) (m : TauCeti.IrrepModel ℂ G) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    ((m.dim : ℂ)⁻¹ *
        ∫ g, (TauCeti.radialMollifier φ ρ n r g : ℂ) *
          ContRepresentation.character m.rep m.continuous_rep g ∂TauCeti.haarProb G) =
      (((m.dim : ℝ)⁻¹ *
        ∫ g, TauCeti.radialMollifier φ ρ n r g *
          (ContRepresentation.character m.rep m.continuous_rep g).re
            ∂TauCeti.haarProb G : ℝ) : ℂ) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let μ := TauCeti.haarProb G
  have hconj_int :
      starRingEnd ℂ (∫ g, (TauCeti.radialMollifier φ ρ n r g : ℂ) *
        ContRepresentation.character m.rep m.continuous_rep g ∂μ) =
      ∫ g, (TauCeti.radialMollifier φ ρ n r g : ℂ) *
        ContRepresentation.character m.rep m.continuous_rep g ∂μ := by
    rw [← integral_conj]
    have h1 : (fun g : G ↦ starRingEnd ℂ ((TauCeti.radialMollifier φ ρ n r g : ℂ) *
          ContRepresentation.character m.rep m.continuous_rep g)) =
        fun g : G ↦ (TauCeti.radialMollifier φ ρ n r g⁻¹ : ℂ) *
          ContRepresentation.character m.rep m.continuous_rep g⁻¹ := by
      ext g
      rw [map_mul, Complex.conj_ofReal, TauCeti.radialMollifier_inv φ hρ_inv,
        ContRepresentation.character_apply_inv m.rep m.continuous_rep m.isUnitary g]
    rw [h1]
    exact integral_inv_eq_self (fun g : G ↦ (TauCeti.radialMollifier φ ρ n r g : ℂ) *
      ContRepresentation.character m.rep m.continuous_rep g) μ
  have hint_c : Integrable (fun g : G ↦ (TauCeti.radialMollifier φ ρ n r g : ℂ) *
        ContRepresentation.character m.rep m.continuous_rep g) μ :=
    TauCeti.integrable_continuousMap G ⟨_, (Complex.continuous_ofReal.comp
      (TauCeti.continuous_radialMollifier φ hρ_cont n r)).mul
      (ContRepresentation.character m.rep m.continuous_rep).continuous⟩
  have hre_fn : (fun g : G ↦ ((TauCeti.radialMollifier φ ρ n r g : ℂ) *
        ContRepresentation.character m.rep m.continuous_rep g).re) =
      fun g : G ↦ TauCeti.radialMollifier φ ρ n r g *
        (ContRepresentation.character m.rep m.continuous_rep g).re := by
    ext g; simp [Complex.mul_re]
  have hre : (∫ g, (TauCeti.radialMollifier φ ρ n r g : ℂ) *
        ContRepresentation.character m.rep m.continuous_rep g ∂μ).re =
      ∫ g, TauCeti.radialMollifier φ ρ n r g *
        (ContRepresentation.character m.rep m.continuous_rep g).re ∂μ := by
    rw [← hre_fn]; exact (RCLike.reCLM.integral_comp_comm hint_c).symm
  have hreal_int : (∫ g, (TauCeti.radialMollifier φ ρ n r g : ℂ) *
        ContRepresentation.character m.rep m.continuous_rep g ∂μ) =
      ((∫ g, TauCeti.radialMollifier φ ρ n r g *
        (ContRepresentation.character m.rep m.continuous_rep g).re ∂μ : ℝ) : ℂ) :=
    Complex.ext (by simpa using hre) (by simpa using Complex.conj_eq_iff_im.mp hconj_int)
  dsimp; exact (congrArg ((m.dim : ℂ)⁻¹ * ·) hreal_int).trans (by push_cast; rfl)

omit [FiniteDimensional ℝ E] in
private lemma radialMollifier_character_integral_eq_sum [MeasurableSpace G] [BorelSpace G]
    (φ : ContDiffBump (0 : ℝ)) {ρ : G → ℝ} (hρ_cont : Continuous ρ) (hρ1 : ρ 1 = 0)
    (n : ℕ) (r : ℝ) (m : TauCeti.IrrepModel ℂ G) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    ∫ g, TauCeti.radialMollifier φ ρ n r g *
      (ContRepresentation.character m.rep m.continuous_rep g).re ∂TauCeti.haarProb G =
    (m.dim : ℝ) -
      (1 / 2 : ℝ) * ∑ α : Fin m.dim,
        ∫ g, TauCeti.radialMollifier φ ρ n r g *
          ‖m.rep g (m.basis α) - m.basis α‖ ^ 2 ∂TauCeti.haarProb G := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let μ := TauCeti.haarProb G
  have hint_phi : Integrable (TauCeti.radialMollifier φ ρ n r) μ :=
    TauCeti.integrable_radialMollifier φ hρ_cont n r
  have hint_disp : ∀ α : Fin m.dim,
      Integrable (fun g : G ↦ TauCeti.radialMollifier φ ρ n r g *
        ‖m.rep g (m.basis α) - m.basis α‖ ^ 2) μ := fun α ↦
    TauCeti.integrable_continuousMap G ⟨_,
      (TauCeti.continuous_radialMollifier φ hρ_cont n r).mul
        (((m.continuous_rep.clm_apply continuous_const).sub continuous_const).norm.pow 2)⟩
  have hdisp_id : ∀ g : G,
      (m.dim : ℝ) - (ContRepresentation.character m.rep m.continuous_rep g).re =
        (1 / 2 : ℝ) * ∑ α : Fin m.dim, ‖m.rep g (m.basis α) - m.basis α‖ ^ 2 := fun g ↦ by
    have h :=
      ContRepresentation.IsUnitary.sum_norm_apply_sub_self_sq_eq_two_finrank_sub_re_character
        (π := m.rep) m.isUnitary m.continuous_rep m.basis g
    rw [finrank_euclideanSpace_fin] at h; dsimp only [RCLike.re_to_complex] at h; linarith
  have hpt : (fun g : G ↦ TauCeti.radialMollifier φ ρ n r g *
        (ContRepresentation.character m.rep m.continuous_rep g).re) =
      fun g : G ↦ (m.dim : ℝ) * TauCeti.radialMollifier φ ρ n r g -
        (1 / 2 : ℝ) * ∑ α : Fin m.dim, TauCeti.radialMollifier φ ρ n r g *
          ‖m.rep g (m.basis α) - m.basis α‖ ^ 2 := by
    ext g
    have hg : (ContRepresentation.character m.rep m.continuous_rep g).re =
        (m.dim : ℝ) - (1 / 2 : ℝ) * ∑ α : Fin m.dim, ‖m.rep g (m.basis α) - m.basis α‖ ^ 2 := by
      linarith [hdisp_id g]
    rw [hg, ← Finset.mul_sum]; ring
  have hint_sum : Integrable (fun g : G ↦ ∑ α : Fin m.dim,
      TauCeti.radialMollifier φ ρ n r g * ‖m.rep g (m.basis α) - m.basis α‖ ^ 2) μ := by
    simpa only [Finset.sum_apply] using integrable_finsetSum Finset.univ fun α _ ↦ hint_disp α
  change ∫ g, TauCeti.radialMollifier φ ρ n r g *
      (ContRepresentation.character m.rep m.continuous_rep g).re ∂μ =
    (m.dim : ℝ) - (1 / 2 : ℝ) * ∑ α : Fin m.dim,
      ∫ g, TauCeti.radialMollifier φ ρ n r g * ‖m.rep g (m.basis α) - m.basis α‖ ^ 2 ∂μ
  rw [hpt, integral_sub (hint_phi.const_mul (m.dim : ℝ)) (hint_sum.const_mul (1 / 2 : ℝ)),
    integral_const_mul, TauCeti.integral_radialMollifier φ hρ_cont hρ1 n r, mul_one,
    integral_const_mul, integral_finsetSum Finset.univ (fun α _ ↦ hint_disp α)]

private lemma norm_rep_lieExp_sub_self_le (m : TauCeti.IrrepModel ℂ G)
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) (v : EuclideanSpace ℂ (Fin m.dim)) (t : ℝ) :
    let _ : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
    ‖m.rep (lieExp (I := 𝓘(ℝ, E)) (G := G) (t • X)) v - v‖ ≤
      |t| * ‖infinitesimalRep (E := E) m X v‖ := by
  let _ : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  let γ : ℝ → EuclideanSpace ℂ (Fin m.dim) :=
    fun s ↦ m.rep (lieExp (I := 𝓘(ℝ, E)) (G := G) (s • X)) v
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ
      (m.rep (lieExp (I := 𝓘(ℝ, E)) (G := G) (s • X)) (infinitesimalRep (E := E) m X v)) s := by
    intro s
    have hd0 := hasDerivAt_rep_lieExp_smul_zero (E := E) m X
    let ev : (EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim)) →L[ℝ]
        EuclideanSpace ℂ (Fin m.dim) :=
      ((m.rep (lieExp (I := 𝓘(ℝ, E)) (G := G) (s • X))).comp
        (ContinuousLinearMap.apply ℂ _ v)).restrictScalars ℝ
    have hcomp := ev.hasFDerivAt.comp_hasDerivAt 0 hd0
    have hfun : (⇑ev ∘ fun u : ℝ ↦ m.rep (lieExp (I := 𝓘(ℝ, E)) (G := G) (u • X))) =
        fun u : ℝ ↦ γ (s + u) := by
      ext u i
      have heq : m.rep (lieExp (I := 𝓘(ℝ, E)) (G := G) (s • X))
            (m.rep (lieExp (I := 𝓘(ℝ, E)) (G := G) (u • X)) v) =
          m.rep (lieExp (I := 𝓘(ℝ, E)) (G := G) ((s + u) • X)) v := by
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
          ← lieExp_add_smul]
      exact congrArg (fun f : EuclideanSpace ℂ (Fin m.dim) ↦ f i) heq
    rw [hfun] at hcomp
    have hs_deriv := hcomp.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
    have hshift : ((fun u ↦ γ (s + u)) ∘ fun x ↦ id x - s) = γ := by
      ext w; simp [Function.comp_apply, add_sub_cancel]
    rw [hshift, one_smul] at hs_deriv
    simpa only [ev, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply] using hs_deriv
  have hnorm_le : ∀ s : ℝ, ‖deriv γ s‖ ≤ ‖infinitesimalRep (E := E) m X v‖ := fun s ↦ by
    rw [(hγ_deriv s).deriv, m.isUnitary.norm_map]
  have hγ0 : γ 0 = v := by simp [γ, lieExp_zero]
  by_cases ht0 : 0 ≤ t
  · have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (fun s _ ↦ (hγ_deriv s).differentiableAt)
      (fun s _ ↦ hnorm_le s) (convex_Icc 0 t) (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0)
    simpa [hγ0, Real.norm_eq_abs, mul_comm] using hmv
  · push Not at ht0
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (fun s _ ↦ (hγ_deriv s).differentiableAt)
      (fun s _ ↦ hnorm_le s) (convex_Icc t 0) (right_mem_Icc.mpr ht0.le) (left_mem_Icc.mpr ht0.le)
    simpa [hγ0, Real.norm_eq_abs, mul_comm] using hmv

private lemma exists_sum_norm_rep_sub_self_sq_le_laplace_mul_traceDist_sq {k : ℕ}
    {Δ : Fin k → TauCeti.IrrepModel ℂ G} (hΔ : TauCeti.IrrepModel.IsJointlyFaithful Δ) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    ∃ r_b > 0, ∃ C_d > 0, ∀ (m : TauCeti.IrrepModel ℂ G) (g : G),
      TauCeti.IrrepModel.traceDist Δ g < r_b →
        (∑ α : Fin m.dim, ‖m.rep g (m.basis α) - m.basis α‖ ^ 2) ≤
          C_d * (m.dim : ℝ) * laplaceEigenvalue (E := E) m *
            (TauCeti.IrrepModel.traceDist Δ g) ^ 2 := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  have : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  have : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let B_alg : Module.Basis (Fin (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G))) ℝ
      (LeftInvariantDerivation 𝓘(ℝ, E) G) :=
    basisOfLinearIndependentOfCardEqFinrank' (lieOrthoBasis E G) (by
      rw [Fintype.linearIndependent_iff]; intro a ha i
      have h0 : lieBilinForm E G (lieOrthoBasis E G i) (∑ j, a j • lieOrthoBasis E G j) = 0 := by
        rw [ha, map_zero]
      rw [map_sum] at h0
      simp_rw [map_smul, smul_eq_mul, lieBilinForm_lieOrthoBasis, mul_ite, mul_one, mul_zero] at h0
      simpa using h0) (Fintype.card_fin _)
  have hB_alg_apply : ∀ j, B_alg j = lieOrthoBasis E G j := fun j ↦ by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  let d : ℕ := Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G)
  let logV : G → LeftInvariantDerivation 𝓘(ℝ, E) G := lieLog (I := 𝓘(ℝ, E)) (G := G)
  let logChart : E → LeftInvariantDerivation 𝓘(ℝ, E) G :=
    fun v ↦ logV (localChartInv G E v)
  have hlogChart_diff : DifferentiableAt ℝ logChart 0 :=
    (((contMDiffAt_lieLog_one (I := 𝓘(ℝ, E)) (G := G)).comp_of_eq
      (contMDiffAt_localChartInv_zero (G := G) (E := E))
      (localChartInv_zero (G := G) (E := E))).mdifferentiableAt (by simp)).differentiableAt
  have hlogChart_0 : logChart 0 = 0 := by
    change logV (localChartInv G E 0) = 0; rw [localChartInv_zero]; exact lieLog_one
  obtain ⟨r_o, hr_o_pos, h_o⟩ := Metric.mem_nhds_iff.mp
    ((hlogChart_diff.hasFDerivAt).isLittleO.def zero_lt_one)
  let C_log : ℝ := ‖fderiv ℝ logChart 0‖ + 1
  have hC_log_pos : 0 < C_log := by positivity
  have hC_log_bd : ∀ v : E, ‖v‖ < r_o → ‖logChart v‖ ≤ C_log * ‖v‖ := fun v hv ↦ by
    have h1 := h_o (by simpa [mem_ball, dist_zero_right] using hv)
    change ‖logChart v - logChart 0 - (fderiv ℝ logChart 0) (v - 0)‖ ≤ 1 * ‖v - 0‖ at h1
    rw [hlogChart_0, sub_zero, sub_zero, one_mul] at h1
    have htri := norm_add_le (logChart v - fderiv ℝ logChart 0 v) (fderiv ℝ logChart 0 v)
    rw [sub_add_cancel] at htri
    nlinarith [(fderiv ℝ logChart 0).le_opNorm v, norm_nonneg v]
  obtain ⟨r_bi, hr_bi_pos, c₀, hc₀_pos, _, _, hbi⟩ :=
    TauCeti.IrrepModel.exists_local_biLipschitz_traceDist (G := G) (E := E) hΔ
  obtain ⟨r_tgt, hr_tgt_pos, hr_tgt⟩ := Metric.isOpen_iff.mp
    (chartAt E (1 : G)).open_target (chartAt E (1 : G) 1) (mem_chart_target E 1)
  have hev_chart : ∀ᶠ v : E in 𝓝 (0 : E),
      lieExp (I := 𝓘(ℝ, E)) (G := G) (logChart v) = localChartInv G E v :=
    ((contMDiffAt_localChartInv_zero (G := G) (E := E)).continuousAt).tendsto.eventually (by
      simpa only [localChartInv_zero] using eventually_lieExp_lieLog (I := 𝓘(ℝ, E)) (G := G))
  obtain ⟨r_e, hr_e_pos, hr_e⟩ := Metric.mem_nhds_iff.mp hev_chart
  let r_u : ℝ := min (min r_bi r_tgt) (min r_o r_e)
  have hr_u_pos : 0 < r_u := lt_min (lt_min hr_bi_pos hr_tgt_pos) (lt_min hr_o_pos hr_e_pos)
  let U_G : Set G := (fun v : E ↦ localChartInv G E v) '' Metric.ball (0 : E) r_u
  have hU_open : IsOpen U_G := by
    let φc := chartAt E (1 : G)
    have himg : U_G = φc.symm '' Metric.ball (φc 1) r_u := by
      ext y; constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨φc 1 + v, by simpa [Metric.mem_ball, dist_eq_norm] using hv, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z - φc 1, by simpa [Metric.mem_ball, dist_eq_norm] using hz,
          by simp [localChartInv_def, φc]⟩
    rw [himg, φc.symm_image_eq_source_inter_preimage
      (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) |>.trans hr_tgt)]
    exact φc.continuousOn.isOpen_inter_preimage φc.open_source Metric.isOpen_ball
  obtain ⟨r_b, hr_b_pos, hr_b_sub⟩ :
      ∃ r_b > 0, ∀ g : G, TauCeti.IrrepModel.traceDist Δ g < r_b → g ∈ U_G := by
    by_cases hne : U_Gᶜ.Nonempty
    · obtain ⟨xm, hxm_mem, hxm_le⟩ := hU_open.isClosed_compl.isCompact.exists_isMinOn hne
        (TauCeti.IrrepModel.continuous_traceDist Δ).continuousOn
      have hx_ne : xm ≠ 1 := fun h1 ↦ hxm_mem (h1 ▸ ⟨0, Metric.mem_ball_self hr_u_pos, by simp⟩)
      refine ⟨TauCeti.IrrepModel.traceDist Δ xm, lt_of_le_of_ne
        (TauCeti.IrrepModel.traceDist_nonneg Δ xm)
        (Ne.symm (((TauCeti.IrrepModel.traceDist_eq_zero_iff hΔ xm).not).mpr hx_ne)),
        fun g hg ↦ by_contra fun hgU ↦ ?_⟩
      linarith [isMinOn_iff.mp hxm_le g hgU]
    · exact ⟨1, one_pos, fun g _ ↦ by_contra fun hgU ↦ hne ⟨g, hgU⟩⟩
  let coordMap : LeftInvariantDerivation 𝓘(ℝ, E) G →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
      B_alg.equivFun.toLinearMap).toContinuousLinearMap
  have hcoord_apply : ∀ X j, coordMap X j = B_alg.repr X j := fun X j ↦ by
    change (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm (B_alg.equivFun X) j = B_alg.repr X j
    rfl
  let M_repr : ℝ := ‖coordMap‖ ^ 2 + 1
  let C_d : ℝ := M_repr * (C_log / c₀) ^ 2
  refine ⟨r_b, hr_b_pos, C_d, by positivity, fun m g hg ↦ ?_⟩
  obtain ⟨v, hv_ball, rfl⟩ := hr_b_sub g hg
  have hv_norm : ‖v‖ < r_u := by simpa [mem_ball, dist_zero_right] using hv_ball
  have hv_ro : ‖v‖ < r_o := hv_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hv_re : ‖v‖ < r_e := hv_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hv_bi : ‖v‖ < r_bi := hv_norm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hexp_v : lieExp (I := 𝓘(ℝ, E)) (G := G) (logChart v) = localChartInv G E v :=
    hr_e (by simpa [mem_ball, dist_zero_right] using hv_re)
  change ∑ α : Fin m.dim, ‖m.rep (localChartInv G E v) (m.basis α) - m.basis α‖ ^ 2 ≤
    C_d * (m.dim : ℝ) * laplaceEigenvalue (E := E) m *
      (TauCeti.IrrepModel.traceDist Δ (localChartInv G E v)) ^ 2
  have hcurve_α : ∀ α : Fin m.dim,
      ‖m.rep (lieExp (I := 𝓘(ℝ, E)) (G := G) (logChart v)) (m.basis α) - m.basis α‖ ^ 2 ≤
        ‖infinitesimalRep (E := E) m (logChart v) (m.basis α)‖ ^ 2 := fun α ↦ by
    have hcurve := norm_rep_lieExp_sub_self_le (E := E) m (logChart v) (m.basis α) 1
    rw [one_smul, abs_one, one_mul] at hcurve
    exact pow_le_pow_left₀ (norm_nonneg _) hcurve 2
  have hnorm_inf : ∀ α : Fin m.dim,
      ‖infinitesimalRep (E := E) m (logChart v) (m.basis α)‖ ^ 2 ≤
        (∑ j : Fin d, (B_alg.repr (logChart v) j) ^ 2) *
          ∑ j : Fin d, ‖infinitesimalRep (E := E) m (lieOrthoBasis E G j) (m.basis α)‖ ^ 2 := by
    intro α
    have hinf_exp : infinitesimalRep (E := E) m (logChart v) (m.basis α) =
        ∑ j : Fin d, (B_alg.repr (logChart v) j) •
          infinitesimalRep (E := E) m (lieOrthoBasis E G j) (m.basis α) := by
      conv_lhs => rw [← B_alg.sum_repr (logChart v), infinitesimalRep_sum]
      simp only [sum_apply, infinitesimalRep_smul, smul_apply, hB_alg_apply]
      rfl
    rw [hinf_exp]
    have htri : ‖∑ j : Fin d, (B_alg.repr (logChart v) j) •
          infinitesimalRep (E := E) m (lieOrthoBasis E G j) (m.basis α)‖ ≤
        ∑ j : Fin d, |B_alg.repr (logChart v) j| *
          ‖infinitesimalRep (E := E) m (lieOrthoBasis E G j) (m.basis α)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs])
    refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
    simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j ↦ |B_alg.repr (logChart v) j|)
      (fun j ↦ ‖infinitesimalRep (E := E) m (lieOrthoBasis E G j) (m.basis α)‖)
  have hcoord_le : ∑ j : Fin d, (B_alg.repr (logChart v) j) ^ 2 ≤ M_repr * ‖logChart v‖ ^ 2 := by
    have hsq : ∑ j : Fin d, (B_alg.repr (logChart v) j) ^ 2 = ‖coordMap (logChart v)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoord_apply, Real.norm_eq_abs, sq_abs]
    rw [hsq]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (coordMap.le_opNorm (logChart v)) 2
    rw [mul_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))
  have hcas_sum : ∑ α : Fin m.dim, ∑ j : Fin d,
        ‖infinitesimalRep (E := E) m (lieOrthoBasis E G j) (m.basis α)‖ ^ 2 =
      (m.dim : ℝ) * laplaceEigenvalue (E := E) m := by
    rw [Finset.sum_comm, laplaceEigenvalue_def]
    have hd_ne : (m.dim : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.dim_pos.ne'
    change ∑ j : Fin d, ∑ β : Fin m.dim,
        ‖infinitesimalRep (E := E) m (lieOrthoBasis E G j) (m.basis β)‖ ^ 2 =
      (m.dim : ℝ) * ((m.dim : ℝ)⁻¹ * ∑ k, ∑ i,
        ‖infinitesimalRep (E := E) m (lieOrthoBasis E G k) (m.basis i)‖ ^ 2)
    rw [← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul]
  have hlog_trace : ‖logChart v‖ ≤ (C_log / c₀) *
      TauCeti.IrrepModel.traceDist Δ (localChartInv G E v) := by
    have hc_ne : c₀ ≠ 0 := hc₀_pos.ne'
    calc ‖logChart v‖ ≤ C_log * ‖v‖ := hC_log_bd v hv_ro
      _ = (C_log / c₀) * (c₀ * ‖v‖) := by field_simp
      _ ≤ (C_log / c₀) * TauCeti.IrrepModel.traceDist Δ (localChartInv G E v) :=
          mul_le_mul_of_nonneg_left (hbi v hv_bi).1 (by positivity)
  have hnu_nn : 0 ≤ (m.dim : ℝ) * laplaceEigenvalue (E := E) m :=
    mul_nonneg (Nat.cast_nonneg _) (laplaceEigenvalue_nonneg m)
  have h_exp_bd : ∑ α : Fin m.dim,
        ‖m.rep (lieExp (I := 𝓘(ℝ, E)) (G := G) (logChart v)) (m.basis α) - m.basis α‖ ^ 2 ≤
      C_d * (m.dim : ℝ) * laplaceEigenvalue (E := E) m *
        (TauCeti.IrrepModel.traceDist Δ (localChartInv G E v)) ^ 2 := by
    calc ∑ α : Fin m.dim,
          ‖m.rep (lieExp (I := 𝓘(ℝ, E)) (G := G) (logChart v)) (m.basis α) - m.basis α‖ ^ 2
        ≤ ∑ α : Fin m.dim, ‖infinitesimalRep (E := E) m (logChart v) (m.basis α)‖ ^ 2 :=
          Finset.sum_le_sum fun α _ ↦ hcurve_α α
      _ ≤ (∑ j : Fin d, (B_alg.repr (logChart v) j) ^ 2) *
            ∑ α : Fin m.dim, ∑ j : Fin d,
              ‖infinitesimalRep (E := E) m (lieOrthoBasis E G j) (m.basis α)‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun α _ ↦ hnorm_inf α
      _ ≤ (M_repr * ‖logChart v‖ ^ 2) * ((m.dim : ℝ) * laplaceEigenvalue (E := E) m) :=
          mul_le_mul hcoord_le hcas_sum.le (by positivity) (by positivity)
      _ ≤ (M_repr * ((C_log / c₀) *
            TauCeti.IrrepModel.traceDist Δ (localChartInv G E v)) ^ 2) *
            ((m.dim : ℝ) * laplaceEigenvalue (E := E) m) := by gcongr
      _ = C_d * (m.dim : ℝ) * laplaceEigenvalue (E := E) m *
            (TauCeti.IrrepModel.traceDist Δ (localChartInv G E v)) ^ 2 := by dsimp [C_d]; ring
  rwa [hexp_v] at h_exp_bd

private lemma radialMollifier_eigenvalue_ge_half_of_japaneseBracket_le [MeasurableSpace G]
    [BorelSpace G] (φ : ContDiffBump (0 : ℝ)) {k : ℕ} {Δ : Fin k → TauCeti.IrrepModel ℂ G}
    (hΔ : TauCeti.IrrepModel.IsJointlyFaithful Δ) (hn : 0 < Module.finrank ℝ E) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    ∃ r₀ > 0, ∃ c₀ > 0, ∀ (m : TauCeti.IrrepModel ℂ G) (r : ℝ),
      r ∈ Set.Ioc (0 : ℝ) r₀ →
      Real.sqrt (1 + laplaceEigenvalue (E := E) m) ≤
          c₀ * r ^ (-(1 : ℝ) / (Module.finrank ℝ E : ℝ)) →
        (1 / 2 : ℝ) ≤ (m.dim : ℝ)⁻¹ *
          ∫ g, TauCeti.radialMollifier φ (TauCeti.IrrepModel.traceDist Δ)
              (Module.finrank ℝ E) r g *
            (ContRepresentation.character m.rep m.continuous_rep g).re ∂TauCeti.haarProb G := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨r_b, hr_b_pos, C_d, hCd_pos, hbd⟩ :=
    exists_sum_norm_rep_sub_self_sq_le_laplace_mul_traceDist_sq (E := E) hΔ
  let n : ℕ := Module.finrank ℝ E
  let r₀ : ℝ := (r_b / φ.rOut) ^ n
  let c₀ : ℝ := (Real.sqrt (C_d * φ.rOut ^ 2))⁻¹
  refine ⟨r₀, by have := φ.rOut_pos; positivity, c₀, by have := φ.rOut_pos; positivity,
    fun m r ⟨hr_pos, _⟩ hlam ↦ ?_⟩
  let ρ := TauCeti.IrrepModel.traceDist Δ
  have hchar := radialMollifier_character_integral_eq_sum (E := E) φ
    (TauCeti.IrrepModel.continuous_traceDist Δ) (TauCeti.IrrepModel.traceDist_one Δ) n r m
  have hr_pow : r ^ ((1 : ℝ) / (n : ℝ)) ≤ r_b / φ.rOut := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    exact le_of_pow_le_pow_left₀ hn.ne' (div_nonneg hr_b_pos.le φ.rOut_pos.le) (by
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, one_div_mul_cancel hn_ne, Real.rpow_one])
  have hrad_le : φ.rOut * r ^ ((1 : ℝ) / (n : ℝ)) ≤ r_b :=
    (mul_le_mul_of_nonneg_left hr_pow φ.rOut_pos.le).trans_eq (mul_div_cancel₀ _ φ.rOut_pos.ne')
  have hsum_pt : ∀ g : G,
      TauCeti.radialMollifier φ ρ n r g *
          (∑ α : Fin m.dim, ‖m.rep g (m.basis α) - m.basis α‖ ^ 2) ≤
        TauCeti.radialMollifier φ ρ n r g *
          (C_d * (m.dim : ℝ) * laplaceEigenvalue (E := E) m *
            (φ.rOut * r ^ ((1 : ℝ) / (n : ℝ))) ^ 2) := fun g ↦ by
    have hphi_nn := TauCeti.radialMollifier_nonneg φ (TauCeti.IrrepModel.continuous_traceDist Δ)
      (TauCeti.IrrepModel.traceDist_one Δ) n r g
    by_cases hsupp : ρ g < φ.rOut * r ^ ((1 : ℝ) / (n : ℝ))
    · have h2 := pow_le_pow_left₀ (TauCeti.IrrepModel.traceDist_nonneg Δ g) hsupp.le 2
      have h3 : C_d * (m.dim : ℝ) * laplaceEigenvalue (E := E) m * (ρ g) ^ 2 ≤
          C_d * (m.dim : ℝ) * laplaceEigenvalue (E := E) m *
            (φ.rOut * r ^ ((1 : ℝ) / (n : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by have := laplaceEigenvalue_nonneg (E := E) m; positivity)
      exact mul_le_mul_of_nonneg_left ((hbd m g (hsupp.trans_le hrad_le)).trans h3) hphi_nn
    · push Not at hsupp
      have harg : φ.rOut ≤ r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g := by
        have hinv_pos : r ^ (-(1 : ℝ) / (n : ℝ)) * r ^ ((1 : ℝ) / (n : ℝ)) = 1 := by
          rw [← Real.rpow_add hr_pos, show -(1 : ℝ) / (n : ℝ) + 1 / (n : ℝ) = 0 by ring,
            Real.rpow_zero]
        calc φ.rOut = r ^ (-(1 : ℝ) / (n : ℝ)) * (φ.rOut * r ^ ((1 : ℝ) / (n : ℝ))) := by
              rw [mul_left_comm, hinv_pos, mul_one]
          _ ≤ r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g := mul_le_mul_of_nonneg_left hsupp (by positivity)
      have h0 : φ (r ^ (-(1 : ℝ) / (n : ℝ)) * ρ g) = 0 := φ.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
          (TauCeti.IrrepModel.traceDist_nonneg Δ g))]
        exact harg)
      simp [TauCeti.radialMollifier_apply, h0]
  have hint_disp : ∀ α : Fin m.dim,
      Integrable (fun g ↦ TauCeti.radialMollifier φ ρ n r g *
        ‖m.rep g (m.basis α) - m.basis α‖ ^ 2) (TauCeti.haarProb G) := fun α ↦
    TauCeti.integrable_continuousMap G ⟨_,
      (TauCeti.continuous_radialMollifier φ (TauCeti.IrrepModel.continuous_traceDist Δ) n r).mul
        (((m.continuous_rep.clm_apply continuous_const).sub continuous_const).norm.pow 2)⟩
  have hsum_le : ∑ α : Fin m.dim,
        ∫ g, TauCeti.radialMollifier φ ρ n r g *
          ‖m.rep g (m.basis α) - m.basis α‖ ^ 2 ∂TauCeti.haarProb G ≤
      C_d * (m.dim : ℝ) * laplaceEigenvalue (E := E) m *
        (φ.rOut * r ^ ((1 : ℝ) / (n : ℝ))) ^ 2 := by
    rw [← integral_finsetSum Finset.univ (fun α _ ↦ hint_disp α)]
    have hint1 : Integrable (fun g ↦ ∑ α : Fin m.dim, TauCeti.radialMollifier φ ρ n r g *
          ‖m.rep g (m.basis α) - m.basis α‖ ^ 2) (TauCeti.haarProb G) := by
      simpa only [Finset.sum_apply] using integrable_finsetSum _ fun α _ ↦ hint_disp α
    have hint2 := (TauCeti.integrable_radialMollifier φ
      (TauCeti.IrrepModel.continuous_traceDist Δ) n r).mul_const
      (C_d * (m.dim : ℝ) * laplaceEigenvalue (E := E) m * (φ.rOut * r ^ ((1 : ℝ) / (n : ℝ))) ^ 2)
    refine (integral_mono hint1 hint2 fun g ↦ ?_).trans_eq ?_
    · change ∑ α : Fin m.dim, TauCeti.radialMollifier φ ρ n r g *
        ‖m.rep g (m.basis α) - m.basis α‖ ^ 2 ≤ _
      rw [← Finset.mul_sum]; exact hsum_pt g
    · rw [integral_mul_const, TauCeti.integral_radialMollifier φ
        (TauCeti.IrrepModel.continuous_traceDist Δ) (TauCeti.IrrepModel.traceDist_one Δ) n r,
        one_mul]
  have hlam_sq :
      laplaceEigenvalue (E := E) m * (C_d * φ.rOut ^ 2 * r ^ ((2 : ℝ) / (n : ℝ))) ≤ 1 := by
    have hsq1 : 1 + laplaceEigenvalue (E := E) m ≤ (c₀ * r ^ (-(1 : ℝ) / (n : ℝ))) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlam 2
      rwa [Real.sq_sqrt (by have := laplaceEigenvalue_nonneg (E := E) m; linarith)] at h
    have hc₀_sq : c₀ ^ 2 = (C_d * φ.rOut ^ 2)⁻¹ := by
      dsimp [c₀]; rw [inv_pow, Real.sq_sqrt (by have := φ.rOut_pos; positivity)]
    have hrpow_sq : (r ^ (-(1 : ℝ) / (n : ℝ))) ^ 2 * r ^ ((2 : ℝ) / (n : ℝ)) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos,
        show -(1 : ℝ) / (n : ℝ) * (2 : ℕ) + (2 : ℝ) / (n : ℝ) = 0 by push_cast; ring,
        Real.rpow_zero]
    calc laplaceEigenvalue (E := E) m * (C_d * φ.rOut ^ 2 * r ^ ((2 : ℝ) / (n : ℝ)))
        ≤ (c₀ * r ^ (-(1 : ℝ) / (n : ℝ))) ^ 2 * (C_d * φ.rOut ^ 2 * r ^ ((2 : ℝ) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by have := φ.rOut_pos; positivity)
      _ = (c₀ ^ 2 * (C_d * φ.rOut ^ 2)) *
            ((r ^ (-(1 : ℝ) / (n : ℝ))) ^ 2 * r ^ ((2 : ℝ) / (n : ℝ))) := by ring
      _ = 1 := by
          have hnz : C_d * φ.rOut ^ 2 ≠ 0 := by have := φ.rOut_pos; positivity
          rw [hc₀_sq, inv_mul_cancel₀ hnz, hrpow_sq, mul_one]
  have hdisp_le_dim : C_d * (m.dim : ℝ) * laplaceEigenvalue (E := E) m *
        (φ.rOut * r ^ ((1 : ℝ) / (n : ℝ))) ^ 2 ≤ (m.dim : ℝ) := by
    have hpow2 : (φ.rOut * r ^ ((1 : ℝ) / (n : ℝ))) ^ 2 =
        φ.rOut ^ 2 * r ^ ((2 : ℝ) / (n : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (r ^ ((1 : ℝ) / (n : ℝ))) 2, ← Real.rpow_mul hr_pos.le]
      congr 2; push_cast; ring
    rw [hpow2]
    calc C_d * (m.dim : ℝ) * laplaceEigenvalue (E := E) m *
          (φ.rOut ^ 2 * r ^ ((2 : ℝ) / (n : ℝ)))
        = (m.dim : ℝ) *
            (laplaceEigenvalue (E := E) m * (C_d * φ.rOut ^ 2 * r ^ ((2 : ℝ) / (n : ℝ)))) := by ring
      _ ≤ (m.dim : ℝ) * 1 := mul_le_mul_of_nonneg_left hlam_sq (Nat.cast_nonneg _)
      _ = (m.dim : ℝ) := mul_one _
  have hd_pos : (0 : ℝ) < (m.dim : ℝ) := by exact_mod_cast m.dim_pos
  have hcomb : (1 / 2 : ℝ) * (m.dim : ℝ) ≤
      ∫ g, TauCeti.radialMollifier φ ρ n r g *
        (ContRepresentation.character m.rep m.continuous_rep g).re ∂TauCeti.haarProb G := by
    have h1 := hsum_le.trans hdisp_le_dim; linarith
  calc (1 / 2 : ℝ) = (m.dim : ℝ)⁻¹ * ((1 / 2 : ℝ) * (m.dim : ℝ)) := by field_simp [hd_pos.ne']
    _ ≤ (m.dim : ℝ)⁻¹ * ∫ g, TauCeti.radialMollifier φ ρ n r g *
          (ContRepresentation.character m.rep m.continuous_rep g).re ∂TauCeti.haarProb G :=
        mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hd_pos.le)

end MollifierTraceBound

/-! ### 3. Weyl Counting, Dimension Bound, Level-Set Finiteness, and Dyadic Summability -/

section WeylCountingSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G]

omit [Group G] in
private lemma norm_sq_toLp_of_real [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsFiniteMeasure μ] (f : C(G, ℂ)) :
    ‖ContinuousMap.toLp 2 μ ℂ f‖ ^ 2 = ∫ g, ‖f g‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ContinuousMap.inner_toLp]
  have hint_c : Integrable (fun g ↦ f g * starRingEnd ℂ (f g)) μ :=
    (f.continuous.mul (continuous_star.comp f.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre : (∫ g, f g * starRingEnd ℂ (f g) ∂μ).re =
      ∫ g, (f g * starRingEnd ℂ (f g)).re ∂μ :=
    (RCLike.reCLM.integral_comp_comm hint_c).symm
  change (∫ g, f g * starRingEnd ℂ (f g) ∂μ).re = _
  rw [hre]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  change (f g * starRingEnd ℂ (f g)).re = ‖f g‖ ^ 2
  rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]

private lemma hilbertSchmidtNorm_smul_id (dim : ℕ) (c : ℂ)
    (b : OrthonormalBasis (Fin dim) ℂ (EuclideanSpace ℂ (Fin dim))) :
    (c • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin dim))).hilbertSchmidtNorm =
      ‖c‖ * Real.sqrt (dim : ℝ) := by
  rw [ContinuousLinearMap.hilbertSchmidtNorm_smul,
    ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt _ b.toHilbertBasis,
    ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hsum_e : ∑' i : Fin dim,
        ‖ContinuousLinearMap.id ℂ _ (b.toHilbertBasis i)‖ₑ ^ 2 = ENNReal.ofReal (dim : ℝ) := by
    simp_rw [ContinuousLinearMap.id_apply, b.coe_toHilbertBasis]
    have h1 : ∀ i : Fin dim, ‖b i‖ₑ ^ 2 = 1 := fun i ↦ by
      rw [← eNorm_norm, b.orthonormal.norm_eq_one, eNorm_one, one_pow]
    simp_rw [h1, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_one, ENNReal.ofReal_natCast]
  rw [hsum_e, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]

private lemma weyl_counting_positive_dim [MeasurableSpace G] [BorelSpace G]
    (hn : 0 < Module.finrank ℝ E) :
    ∃ C > 0, ∀ (R : ℝ), 1 ≤ R → ∀ (S : Finset (TauCeti.IrrepClass ℂ G)),
      (∀ ξ ∈ S, japaneseBracket (E := E) ξ ≤ R) →
        ∑ ξ ∈ S, (ξ.model.dim : ℝ) ^ 2 ≤ C * R ^ Module.finrank ℝ E := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  obtain ⟨k, Δ, hΔ⟩ := TauCeti.IrrepModel.exists_isJointlyFaithful_of_lieGroup (G := G) (E := E)
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let ρ := TauCeti.IrrepModel.traceDist Δ
  let n : ℕ := Module.finrank ℝ E
  obtain ⟨r₁, hr₁_pos, _, _, b₂, hb₂_pos, hl2⟩ :=
    TauCeti.radialMollifier_l2_bounds φ (TauCeti.IrrepModel.continuous_traceDist Δ)
      (TauCeti.IrrepModel.traceDist_nonneg Δ) (TauCeti.IrrepModel.traceDist_one Δ) hn
      (TauCeti.IrrepModel.exists_local_ahlfors_traceDist (G := G) E hΔ)
  obtain ⟨r₀, hr₀_pos, c₀, hc₀_pos, heig⟩ :=
    radialMollifier_eigenvalue_ge_half_of_japaneseBracket_le (E := E) φ hΔ hn
  let r_max : ℝ := min r₁ r₀
  let R₀ : ℝ := c₀ * r_max ^ (-(1 : ℝ) / (n : ℝ))
  have hr_max_pos : 0 < r_max := lt_min hr₁_pos hr₀_pos
  have hR₀_pos : 0 < R₀ := by positivity
  let M_scale : ℝ := c₀⁻¹ * max 1 R₀
  let C_W : ℝ := 4 * b₂ ^ 2 * M_scale ^ n
  refine ⟨C_W, by positivity, fun R hR1 S hS ↦ ?_⟩
  let R_eff : ℝ := max R R₀
  let r : ℝ := (R_eff / c₀) ^ (-(n : ℝ))
  have hr_pos : 0 < r := by positivity
  have hr_le_rmax : r ≤ r_max := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hpow_le : (R_eff / c₀) ^ (-(n : ℝ)) ≤ (R₀ / c₀) ^ (-(n : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (le_max_right R R₀) hc₀_pos.le) (Nat.cast_nonneg n))
    have hc_ne : c₀ ≠ 0 := hc₀_pos.ne'
    exact hpow_le.trans_eq (by
      rw [show R₀ / c₀ = r_max ^ (-(1 : ℝ) / (n : ℝ)) by dsimp [R₀]; field_simp,
        ← Real.rpow_mul hr_max_pos.le, show -(1 : ℝ) / (n : ℝ) * -(n : ℝ) = 1 by field_simp,
        Real.rpow_one])
  have hr_inv_eq : r⁻¹ = (R_eff / c₀) ^ (n : ℝ) := by
    dsimp [r]; rw [← Real.rpow_neg_one, ← Real.rpow_mul (by positivity)]; norm_num
  have hr_rpow_eq : c₀ * r ^ (-(1 : ℝ) / (n : ℝ)) = R_eff := by
    dsimp [r]; rw [← Real.rpow_mul (by positivity)]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [show -(n : ℝ) * (-(1 : ℝ) / (n : ℝ)) = 1 by field_simp, Real.rpow_one]
    field_simp [hc₀_pos.ne']
  have hL2_sq : ∫ g, (TauCeti.radialMollifier φ ρ n r g) ^ 2 ∂TauCeti.haarProb G ≤
      b₂ ^ 2 * r⁻¹ := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (hl2 r ⟨hr_pos, hr_le_rmax.trans (min_le_left _ _)⟩).2 2
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), mul_pow] at h1
    have h2 : (r ^ (-(1 : ℝ) / 2)) ^ 2 = r⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; norm_num; exact Real.rpow_neg_one r
    rwa [h2] at h1
  let φ_C : C(G, ℂ) :=
    @radialMollifierC G _ _ (topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞) _ _ _ φ ρ
      (TauCeti.IrrepModel.continuous_traceDist Δ) n r
  let φ_Lp : Lp ℂ 2 (TauCeti.haarProb G) := ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ φ_C
  have hnorm_lp_sq : ‖φ_Lp‖ ^ 2 =
      ∫ g, (TauCeti.radialMollifier φ ρ n r g) ^ 2 ∂TauCeti.haarProb G := by
    rw [norm_sq_toLp_of_real]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    change ‖(TauCeti.radialMollifier φ ρ n r g : ℂ)‖ ^ 2 = (TauCeti.radialMollifier φ ρ n r g) ^ 2
    rw [Complex.norm_real, Real.norm_of_nonneg (TauCeti.radialMollifier_nonneg φ
      (TauCeti.IrrepModel.continuous_traceDist Δ) (TauCeti.IrrepModel.traceDist_one Δ) n r g)]
  have hsum_planch :
      ∑ ξ ∈ S, ((ξ.model.dim : ℝ) * (ξ.model.fourierOp φ_Lp).hilbertSchmidtNorm ^ 2) ≤
        ‖φ_Lp‖ ^ 2 := by
    rw [← TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp (TauCeti.isIrrepSkeleton_model ℂ G) φ_Lp]
    exact (TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp
      (TauCeti.isIrrepSkeleton_model ℂ G) φ_Lp).sum_le_tsum S fun _ _ ↦ by positivity
  have hterm_ge : ∀ ξ ∈ S, (1 / 4 : ℝ) * (ξ.model.dim : ℝ) ^ 2 ≤
      ((ξ.model.dim : ℝ) * (ξ.model.fourierOp φ_Lp).hilbertSchmidtNorm ^ 2) := fun ξ hξ ↦ by
    rw [ξ.model.fourierOp_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
      (TauCeti.haarProb G) φ_C), fourierOp_radialMollifierC_eq_smul_id (E := E) φ
      (TauCeti.IrrepModel.continuous_traceDist Δ) (TauCeti.IrrepModel.traceDist_inv Δ)
      (TauCeti.IrrepModel.traceDist_conj Δ) n r ξ.model,
      radialMollifier_eigenvalue_real (E := E) φ (TauCeti.IrrepModel.continuous_traceDist Δ)
      (TauCeti.IrrepModel.traceDist_inv Δ) n r ξ.model,
      hilbertSchmidtNorm_smul_id ξ.model.dim _ ξ.model.basis,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq_abs]
    set lam : ℝ := (ξ.model.dim : ℝ)⁻¹ *
      ∫ g, TauCeti.radialMollifier φ ρ n r g *
        (ContRepresentation.character ξ.model.rep ξ.model.continuous_rep g).re
        ∂TauCeti.haarProb G
    have hlam_ge : (1 / 2 : ℝ) ≤ lam := heig ξ.model r
      ⟨hr_pos, hr_le_rmax.trans (min_le_right _ _)⟩ (by
        rw [hr_rpow_eq]
        exact ((hS ξ hξ).trans (le_max_left R R₀)).trans_eq' (japaneseBracket_def (E := E) ξ))
    have hlam_sq : (1 / 4 : ℝ) ≤ lam ^ 2 := by nlinarith
    calc (1 / 4 : ℝ) * (ξ.model.dim : ℝ) ^ 2
        = (ξ.model.dim : ℝ) * ((1 / 4 : ℝ) * (ξ.model.dim : ℝ)) := by ring
      _ ≤ (ξ.model.dim : ℝ) * (lam ^ 2 * (ξ.model.dim : ℝ)) := by gcongr
  have hsum_le : (1 / 4 : ℝ) * ∑ ξ ∈ S, (ξ.model.dim : ℝ) ^ 2 ≤ b₂ ^ 2 * r⁻¹ := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hterm_ge).trans (hsum_planch.trans (hnorm_lp_sq.trans_le hL2_sq))
  have hReff_le : R_eff ≤ max 1 R₀ * R := by
    dsimp [R_eff]
    by_cases hcase : R ≤ R₀
    · rw [max_eq_right hcase]
      calc R₀ = 1 * R₀ := (one_mul _).symm
        _ ≤ R * max 1 R₀ := mul_le_mul hR1 (le_max_right 1 R₀) hR₀_pos.le (by positivity)
        _ = max 1 R₀ * R := mul_comm _ _
    · push Not at hcase; rw [max_eq_left hcase.le]
      exact le_mul_of_one_le_left (by positivity) (le_max_left 1 R₀)
  have hR_bound : b₂ ^ 2 * r⁻¹ ≤ (1 / 4 : ℝ) * (C_W * R ^ n) := by
    rw [hr_inv_eq, Real.rpow_natCast]
    have hdiv_le : R_eff / c₀ ≤ M_scale * R := by
      calc R_eff / c₀ = c₀⁻¹ * R_eff := by ring
        _ ≤ c₀⁻¹ * (max 1 R₀ * R) := mul_le_mul_of_nonneg_left hReff_le (inv_nonneg.mpr hc₀_pos.le)
        _ = M_scale * R := by dsimp [M_scale]; ring
    calc b₂ ^ 2 * (R_eff / c₀) ^ n ≤ b₂ ^ 2 * (M_scale * R) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv_le n) (sq_nonneg _)
      _ = (1 / 4 : ℝ) * (C_W * R ^ n) := by dsimp [C_W]; rw [mul_pow]; ring
  linarith

private lemma weyl_counting_zero_dim [MeasurableSpace G] [BorelSpace G]
    (hn0 : Module.finrank ℝ E = 0) :
    ∃ C > 0, ∀ (R : ℝ), 1 ≤ R → ∀ (S : Finset (TauCeti.IrrepClass ℂ G)),
      (∀ ξ ∈ S, japaneseBracket (E := E) ξ ≤ R) →
        ∑ ξ ∈ S, (ξ.model.dim : ℝ) ^ 2 ≤ C * R ^ Module.finrank ℝ E := by
  classical
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hsub : Subsingleton E := Module.finrank_zero_iff.mp hn0
  have h1_open : IsOpen ({1} : Set G) := by
    let φ := chartAt E (1 : G)
    rw [show ({1} : Set G) = φ.source from Set.Subset.antisymm
      (Set.singleton_subset_iff.mpr (mem_chart_source E 1))
      fun _ hx ↦ φ.injOn hx (mem_chart_source E 1) (Subsingleton.elim _ _)]
    exact φ.open_source
  have hdisc : DiscreteTopology G := discreteTopology_iff_isOpen_singleton_one.mpr h1_open
  let p_min : ℝ := (TauCeti.haarProb G {1}).toReal
  have hp_pos : 0 < p_min := ENNReal.toReal_pos
    (h1_open.measure_pos _ ⟨1, rfl⟩).ne' (measure_lt_top _ _).ne
  refine ⟨p_min⁻¹, inv_pos.mpr hp_pos, fun _ _ S _ ↦ ?_⟩
  rw [hn0, pow_zero, mul_one]
  let φ_dirac : C(G, ℂ) :=
    ⟨fun g : G ↦ if g = 1 then (1 : ℂ) else 0, continuous_of_discreteTopology⟩
  let φ_Lp : Lp ℂ 2 (TauCeti.haarProb G) := ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ φ_dirac
  have hnorm_lp_sq : ‖φ_Lp‖ ^ 2 = p_min := by
    rw [norm_sq_toLp_of_real]
    have hfn : (fun g : G ↦ ‖φ_dirac g‖ ^ 2) = ({1} : Set G).indicator (fun _ ↦ (1 : ℝ)) := by
      ext g; by_cases hg : g = 1 <;> simp [hg, φ_dirac]
    rw [hfn, integral_indicator h1_open.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real]
  have hfour_dirac : ∀ ξ : TauCeti.IrrepClass ℂ G,
      ξ.model.fourierOp φ_Lp = (p_min : ℂ) •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin ξ.model.dim)) := fun ξ ↦ by
    rw [ξ.model.fourierOp_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
      (TauCeti.haarProb G) φ_dirac), TauCeti.IrrepModel.fourierOp_def]
    have hfn : (fun g : G ↦ φ_dirac g • (ξ.model.rep g).adjoint) =
        ({1} : Set G).indicator
          (fun _ ↦ ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin ξ.model.dim))) := by
      ext g v i
      by_cases hg : g = 1
      · subst hg
        have heq1 : φ_dirac 1 • (ξ.model.rep 1).adjoint =
            ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin ξ.model.dim)) := by
          rw [show ξ.model.rep 1 = 1 from map_one _, ContinuousLinearMap.adjoint_one]
          ext w; simp [φ_dirac]
        have hind : ({1} : Set G).indicator
            (fun _ ↦ ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin ξ.model.dim))) 1 =
            ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin ξ.model.dim)) := by simp
        rw [heq1, hind]
      · simp [hg, φ_dirac]
    rw [hfn, integral_indicator h1_open.measurableSet, setIntegral_const, Measure.real]
    change (TauCeti.haarProb G {1}).toReal • _ = _
    rw [← Complex.coe_smul]
  have hterm_eq : ∀ ξ : TauCeti.IrrepClass ℂ G,
      (ξ.model.dim : ℝ) * (ξ.model.fourierOp φ_Lp).hilbertSchmidtNorm ^ 2 =
        p_min ^ 2 * (ξ.model.dim : ℝ) ^ 2 := fun ξ ↦ by
    rw [hfour_dirac ξ, hilbertSchmidtNorm_smul_id ξ.model.dim _ ξ.model.basis,
      Complex.norm_real, Real.norm_of_nonneg hp_pos.le, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have hsum_le := (TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp
    (TauCeti.isIrrepSkeleton_model ℂ G) φ_Lp).sum_le_tsum S (fun _ _ ↦ by positivity)
  rw [TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp (TauCeti.isIrrepSkeleton_model ℂ G) φ_Lp,
    hnorm_lp_sq] at hsum_le
  simp_rw [hterm_eq, ← Finset.mul_sum] at hsum_le
  calc ∑ ξ ∈ S, (ξ.model.dim : ℝ) ^ 2
      = (p_min ^ 2)⁻¹ * (p_min ^ 2 * ∑ ξ ∈ S, (ξ.model.dim : ℝ) ^ 2) := by
        field_simp [hp_pos.ne']
    _ ≤ (p_min ^ 2)⁻¹ * p_min := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = p_min⁻¹ := by field_simp [hp_pos.ne']

/-- **Weyl counting inequality on compact Lie groups**: for any finite set `S` of irreducible
unitary classes with `japaneseBracket ξ ≤ R` (`1 ≤ R`), `∑ ξ ∈ S, d_ξ ^ 2 ≤ C * R ^ dim G`. -/
theorem exists_weyl_dim_sq_sum_le [MeasurableSpace G] [BorelSpace G] :
    ∃ C > 0, ∀ (R : ℝ), 1 ≤ R → ∀ (S : Finset (TauCeti.IrrepClass ℂ G)),
      (∀ ξ ∈ S, japaneseBracket (E := E) ξ ≤ R) →
        ∑ ξ ∈ S, (ξ.model.dim : ℝ) ^ 2 ≤ C * R ^ Module.finrank ℝ E := by
  by_cases hn : 0 < Module.finrank ℝ E
  · exact weyl_counting_positive_dim hn
  · exact weyl_counting_zero_dim (Nat.eq_zero_of_not_pos hn)

/-- **Polynomial dimension bound**: on a compact Lie group `G` of dimension `d`,
`(ξ.model.dim : ℝ) ≤ C * japaneseBracket ξ ^ ((d : ℝ) / 2)` for all `ξ : IrrepClass ℂ G`. -/
theorem exists_dim_le_japaneseBracket_rpow [MeasurableSpace G] [BorelSpace G] :
    ∃ C > 0, ∀ ξ : TauCeti.IrrepClass ℂ G,
      (ξ.model.dim : ℝ) ≤ C * japaneseBracket (E := E) ξ ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  obtain ⟨C_W, hCW_pos, hweyl⟩ := exists_weyl_dim_sq_sum_le (E := E) (G := G)
  refine ⟨Real.sqrt C_W, Real.sqrt_pos.mpr hCW_pos, fun ξ ↦ ?_⟩
  have h1 := hweyl (japaneseBracket (E := E) ξ) (one_le_japaneseBracket ξ) {ξ}
    (fun η hη ↦ (Finset.mem_singleton.mp hη) ▸ le_rfl)
  simp only [Finset.sum_singleton] at h1
  have hsq : (ξ.model.dim : ℝ) ≤
      Real.sqrt (C_W * japaneseBracket (E := E) ξ ^ Module.finrank ℝ E) :=
    Real.le_sqrt_of_sq_le h1
  have hrpow : Real.sqrt (japaneseBracket (E := E) ξ ^ Module.finrank ℝ E) =
      japaneseBracket (E := E) ξ ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (japaneseBracket_pos (E := E) ξ).le, mul_one_div]
  rwa [Real.sqrt_mul hCW_pos.le, hrpow] at hsq

/-- **Finiteness of spectral sublevels**: for every `R : ℝ`, the set
`{ξ : IrrepClass ℂ G | japaneseBracket ξ ≤ R}` is finite. -/
theorem finite_japaneseBracket_le [MeasurableSpace G] [BorelSpace G] (R : ℝ) :
    {ξ : TauCeti.IrrepClass ℂ G | japaneseBracket (E := E) ξ ≤ R}.Finite := by
  obtain ⟨C_W, hCW_pos, hweyl⟩ := exists_weyl_dim_sq_sum_le (E := E) (G := G)
  by_contra hinf; rw [Set.not_finite] at hinf
  let R' : ℝ := max 1 R
  let N : ℕ := Nat.floor (C_W * R' ^ Module.finrank ℝ E) + 1
  obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq N
  have hsum := hweyl R' (le_max_left 1 R) S fun ξ hξ ↦ (hS_sub hξ).trans (le_max_right 1 R)
  have hge_card : (N : ℝ) ≤ ∑ ξ ∈ S, (ξ.model.dim : ℝ) ^ 2 := by
    calc (N : ℝ) = ∑ _ξ ∈ S, (1 : ℝ) := by simp [hS_card]
      _ ≤ ∑ ξ ∈ S, (ξ.model.dim : ℝ) ^ 2 := Finset.sum_le_sum fun ξ _ ↦ by
          have hd1 : (1 : ℝ) ≤ (ξ.model.dim : ℝ) := by exact_mod_cast ξ.model.dim_pos
          nlinarith
  have hlt_N : C_W * R' ^ Module.finrank ℝ E < (N : ℝ) := by
    simpa only [N, Nat.cast_add, Nat.cast_one] using
      Nat.lt_floor_add_one (C_W * R' ^ Module.finrank ℝ E)
  linarith

/-- **Dyadic-shell summability**: for every `s > dim G`,
`∑' ξ : IrrepClass ℂ G, (ξ.model.dim : ℝ) ^ 2 * japaneseBracket ξ ^ (-s)` converges. -/
theorem summable_dim_sq_japaneseBracket_rpow [MeasurableSpace G] [BorelSpace G] {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < s) :
    Summable fun ξ : TauCeti.IrrepClass ℂ G ↦
      (ξ.model.dim : ℝ) ^ 2 * japaneseBracket (E := E) ξ ^ (-s) := by
  classical
  obtain ⟨C_W, hCW_pos, hweyl⟩ := exists_weyl_dim_sq_sum_le (E := E) (G := G)
  let n : ℕ := Module.finrank ℝ E
  let shell (k : ℕ) : Set (TauCeti.IrrepClass ℂ G) :=
    {ξ | (2 : ℝ) ^ k ≤ japaneseBracket (E := E) ξ ∧ japaneseBracket (E := E) ξ < (2 : ℝ) ^ (k + 1)}
  have hshell_fin : ∀ k : ℕ, (shell k).Finite := fun k ↦
    (finite_japaneseBracket_le (E := E) (G := G) ((2 : ℝ) ^ (k + 1))).subset fun _ h ↦ h.2.le
  let shellFin (k : ℕ) : Finset (TauCeti.IrrepClass ℂ G) := (hshell_fin k).toFinset
  have hshell_sum : ∀ k : ℕ,
      ∑ ξ ∈ shellFin k, (ξ.model.dim : ℝ) ^ 2 * japaneseBracket (E := E) ξ ^ (-s) ≤
        C_W * (2 : ℝ) ^ n * ((2 : ℝ) ^ ((n : ℝ) - s)) ^ k := fun k ↦ by
    have hs_pos : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg n) hs
    have hpt : ∀ ξ ∈ shellFin k,
        (ξ.model.dim : ℝ) ^ 2 * japaneseBracket (E := E) ξ ^ (-s) ≤
          (ξ.model.dim : ℝ) ^ 2 * ((2 : ℝ) ^ k) ^ (-s) := fun ξ hξ ↦ by
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hrpow_le : japaneseBracket (E := E) ξ ^ (-s) ≤ ((2 : ℝ) ^ k) ^ (-s) := by
        rw [Real.rpow_neg (japaneseBracket_pos (E := E) ξ).le, Real.rpow_neg h2k_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos h2k_pos s)
          (Real.rpow_le_rpow h2k_pos.le ((hshell_fin k).mem_toFinset.mp hξ).1 hs_pos.le)
      exact mul_le_mul_of_nonneg_left hrpow_le (sq_nonneg _)
    have h1 := Finset.sum_le_sum hpt
    rw [← Finset.sum_mul] at h1
    have hweyl_k := hweyl ((2 : ℝ) ^ (k + 1)) (one_le_pow₀ (by norm_num)) (shellFin k)
      fun ξ hξ ↦ ((hshell_fin k).mem_toFinset.mp hξ).2.le
    have hpow_eq : ((2 : ℝ) ^ (k + 1)) ^ n * ((2 : ℝ) ^ k) ^ (-s) =
        (2 : ℝ) ^ n * ((2 : ℝ) ^ ((n : ℝ) - s)) ^ k := by
      have h2_pos : (0 : ℝ) < 2 := by norm_num
      calc ((2 : ℝ) ^ (k + 1)) ^ n * ((2 : ℝ) ^ k) ^ (-s)
          = (2 : ℝ) ^ (((k : ℝ) + 1) * (n : ℝ)) * (2 : ℝ) ^ ((k : ℝ) * (-s)) := by
            simp only [← Real.rpow_natCast, ← Real.rpow_mul h2_pos.le]; push_cast; rfl
        _ = (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (((n : ℝ) - s) * (k : ℝ)) := by
            rw [← Real.rpow_add h2_pos, ← Real.rpow_add h2_pos]; congr 1; ring
        _ = (2 : ℝ) ^ n * ((2 : ℝ) ^ ((n : ℝ) - s)) ^ k := by
            rw [Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) - s)) k,
              ← Real.rpow_mul h2_pos.le]
    calc ∑ ξ ∈ shellFin k, (ξ.model.dim : ℝ) ^ 2 * japaneseBracket (E := E) ξ ^ (-s)
        ≤ (∑ ξ ∈ shellFin k, (ξ.model.dim : ℝ) ^ 2) * ((2 : ℝ) ^ k) ^ (-s) := h1
      _ ≤ (C_W * ((2 : ℝ) ^ (k + 1)) ^ n) * ((2 : ℝ) ^ k) ^ (-s) :=
          mul_le_mul_of_nonneg_right hweyl_k (by positivity)
      _ = C_W * (2 : ℝ) ^ n * ((2 : ℝ) ^ ((n : ℝ) - s)) ^ k := by
          rw [mul_assoc, hpow_eq]; ring
  have hgeom : Summable fun k : ℕ ↦ C_W * (2 : ℝ) ^ n * ((2 : ℝ) ^ ((n : ℝ) - s)) ^ k :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hs))).mul_left _
  refine summable_of_sum_le
    (c := ∑' k : ℕ, C_W * (2 : ℝ) ^ n * ((2 : ℝ) ^ ((n : ℝ) - s)) ^ k)
    (fun _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (japaneseBracket_pos _).le _)) fun F ↦ ?_
  have hpow_cov : ∀ ξ : TauCeti.IrrepClass ℂ G,
      ∃ k : ℕ, (2 : ℝ) ^ k ≤ japaneseBracket (E := E) ξ ∧
        japaneseBracket (E := E) ξ < (2 : ℝ) ^ (k + 1) := fun ξ ↦ by
    have hlt_pow : ∃ k : ℕ, japaneseBracket (E := E) ξ < (2 : ℝ) ^ (k + 1) := by
      obtain ⟨m, hm⟩ := exists_nat_gt (japaneseBracket (E := E) ξ)
      refine ⟨m, hm.trans_le ?_⟩
      exact_mod_cast (Nat.le_of_lt ((Nat.lt_pow_self (a := 2) (by norm_num : 1 < 2)).trans
        (Nat.pow_lt_pow_right (by norm_num : 1 < 2) (Nat.lt_succ_self m))))
    refine ⟨Nat.find hlt_pow, ?_, Nat.find_spec hlt_pow⟩
    cases h : Nat.find hlt_pow with
    | zero => simpa using one_le_japaneseBracket ξ
    | succ m => exact not_lt.mp (Nat.find_min hlt_pow (by omega : m < Nat.find hlt_pow))
  choose idx hidx_lo hidx_hi using hpow_cov
  let K_max : ℕ := F.sup idx
  have hF_sub : F ⊆ (Finset.range (K_max + 1)).biUnion shellFin := fun ξ hξ ↦
    Finset.mem_biUnion.mpr ⟨idx ξ, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hξ)),
      (hshell_fin (idx ξ)).mem_toFinset.mpr ⟨hidx_lo ξ, hidx_hi ξ⟩⟩
  have hbi_le : ∀ (s : Finset ℕ) (t : ℕ → Finset (TauCeti.IrrepClass ℂ G))
      (f : TauCeti.IrrepClass ℂ G → ℝ), (∀ x, 0 ≤ f x) →
      ∑ x ∈ s.biUnion t, f x ≤ ∑ k ∈ s, ∑ x ∈ t k, f x := fun s t f hf ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hadd := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hle1 : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
        linarith [Finset.sum_nonneg (s := t a ∩ s.biUnion t) fun x _ ↦ hf x]
      exact hle1.trans (add_le_add_right ih (∑ x ∈ t a, f x))
  calc ∑ ξ ∈ F, (ξ.model.dim : ℝ) ^ 2 * japaneseBracket (E := E) ξ ^ (-s)
      ≤ ∑ ξ ∈ (Finset.range (K_max + 1)).biUnion shellFin,
          (ξ.model.dim : ℝ) ^ 2 * japaneseBracket (E := E) ξ ^ (-s) :=
        Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ ↦
          mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (japaneseBracket_pos _).le _)
    _ ≤ ∑ k ∈ Finset.range (K_max + 1),
          ∑ ξ ∈ shellFin k, (ξ.model.dim : ℝ) ^ 2 * japaneseBracket (E := E) ξ ^ (-s) :=
        hbi_le _ _ _ fun _ ↦
          mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (japaneseBracket_pos _).le _)
    _ ≤ ∑ k ∈ Finset.range (K_max + 1), C_W * (2 : ℝ) ^ n * ((2 : ℝ) ^ ((n : ℝ) - s)) ^ k :=
        Finset.sum_le_sum fun k _ ↦ hshell_sum k
    _ ≤ ∑' k : ℕ, C_W * (2 : ℝ) ^ n * ((2 : ℝ) ^ ((n : ℝ) - s)) ^ k :=
        hgeom.sum_le_tsum _ fun _ _ ↦ by positivity

end WeylCountingSection

end Papers.arxiv_2505_16958
