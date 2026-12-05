module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, Zebang Shen, Riccardo de
   Santi, Niao He, Florian Doerfler, "Landing with the Score: Riemannian Optimization through
   Denoising", arXiv:2509.23357 (v2), https://arxiv.org/abs/2509.23357. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Papers.arxiv_2509_23357.ManifoldDensity

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Weingarten Map, Squared-Distance Hessian, and Curvature Bounds

Formalizes the Weingarten operator, squared-distance Hessian, directional curvature radius, and
maximal curvature of Appendix B.1 (`sec:manifoldConcepts`) of `arXiv:2509.23357v2` under standard
Lean axioms inside `namespace Papers.«arxiv-2509.23357»`:

- `weingartenMap`, `sqDistHessian`, `sqDistHessianEquiv`:
  $S_p^u$ and $H_x = I + S_{\pi(x)}^{\pi(x)-x}$.
- `invCurvatureRadius`, `dirCurvature`, `maxCurvature`:
  $1/\rho(p,u)$, $\kappa_p^{\mathcal{M}}(u)$, $\kappa_{\mathcal{M}}$, and reach bounds
  $1/\rho(p,u) \le \kappa_p^{\mathcal{M}}(u) \le \kappa_{\mathcal{M}} \le 1/\tau_{\mathcal{M}}$.
- `secondFDeriv_mongeChart_zero_unitCircle`, `weingartenMap_unitCircle`,
  `invCurvatureRadius_unitCircle_outward`, `invCurvatureRadius_unitCircle_inward`,
  `maxCurvature_unitCircle`: concrete $\mathbb{S}^1$ Weingarten and curvature computations.
-/

public section

namespace Papers.arxiv_2509_23357

open Filter Function Manifold MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient Manifold Matrix NNReal RealInnerProductSpace Topology

noncomputable section

variable {d k r : ℕ} {τ M_bound : ℝ} {M : Set (EuclideanSpace ℝ (Fin d))}

/-- Bilinear continuous linear map operator-norm bound `‖B v w‖ ≤ C * ‖v‖ * ‖w‖`. -/
theorem opNorm_bilin_le {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : E₁ →L[ℝ] E₂ →L[ℝ] F} {C : ℝ} (hC : ‖B‖ ≤ C) (v : E₁) (w : E₂) :
    ‖B v w‖ ≤ C * ‖v‖ * ‖w‖ :=
  ((B v).le_opNorm w).trans (mul_le_mul_of_nonneg_right
    ((B.le_opNorm v).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg v))) (norm_nonneg w))

/-- Trilinear continuous linear map operator-norm bound `‖T u v w‖ ≤ C * ‖u‖ * ‖v‖ * ‖w‖`. -/
theorem opNorm_trilin_le {E₁ E₂ E₃ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E₁ →L[ℝ] E₂ →L[ℝ] E₃ →L[ℝ] F} {C : ℝ}
    (hC : ‖T‖ ≤ C) (u : E₁) (v : E₂) (w : E₃) : ‖T u v w‖ ≤ C * ‖u‖ * ‖v‖ * ‖w‖ :=
  ((T u v).le_opNorm w).trans (mul_le_mul_of_nonneg_right (opNorm_bilin_le hC u v) (norm_nonneg w))

/-- Local `ContDiffAt` regularity of `mongeChart M p` at `0` for `m ≤ r`. -/
theorem mongeChart_cdAt0 {m : ℕ} (hM : InManifoldClass k r τ M_bound M) (hm : m ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) : ContDiffAt ℝ m (mongeChart M p) 0 :=
  (((hM.2.2.2.2.2.2 p hp).1).of_le (by exact_mod_cast hm)).contDiffAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (mongeRadius_pos hM)))

/-- Dimension of `tangentSubspace M p` equals `k` for `p ∈ M` and `1 ≤ r`. -/
theorem finrank_tangentSubspace_eq (hM : InManifoldClass k r τ M_bound M) (hr : 1 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) :
    Module.finrank ℝ (tangentSubspace M p) = k := by
  have h := hM.2.2.1.finrank_submanifoldTangentSubspace (by exact_mod_cast hr) hp
  rwa [← tangentSubspace_def] at h

/-- Orthogonality of `x - π(x)` to `T_{π(x)} M` in `InManifoldClass`. -/
theorem mem_normal_sub_nearestPointProj (hM : InManifoldClass k r τ M_bound M) (hr : 1 ≤ r)
    (x : EuclideanSpace ℝ (Fin d)) :
    x - Metric.nearestPointProj M x ∈ normalSubspace M (Metric.nearestPointProj M x) :=
  sub_nearestPointProj_mem_normalSubspace hM.1 hM.2.1.isClosed hM.2.2.1 (by exact_mod_cast hr) x

/-- Operator-norm bound for lifting an endomorphism on a submodule `S` via orthogonal projection. -/
theorem opNorm_subtype_comp_proj_le (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (L : S →L[ℝ] S) : ‖S.subtypeL.comp (L.comp S.orthogonalProjectionOnto)‖ ≤ ‖L‖ := by
  have h1 : ‖S.subtypeL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  calc ‖S.subtypeL.comp (L.comp S.orthogonalProjectionOnto)‖
    _ ≤ ‖S.subtypeL‖ * ‖L.comp S.orthogonalProjectionOnto‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖L‖ * ‖S.orthogonalProjectionOnto‖) := mul_le_mul h1
        (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖L‖ * 1) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left S.orthogonalProjectionOnto_norm_le (norm_nonneg _)) zero_le_one
    _ = ‖L‖ := by ring

/-! ### 1. Weingarten Map and Squared-Distance Hessian -/

/-- Weingarten map $S_p^u : \mathrm{T}_p\mathcal{M} \toL[\mathbb{R}] \mathrm{T}_p\mathcal{M}$
satisfying $\langle S_p^u v, w\rangle = \langle u, \mathrm{II}_p(v, w)\rangle$. -/
def weingartenMap (M : Set (EuclideanSpace ℝ (Fin d)))
    (p u : EuclideanSpace ℝ (Fin d)) : tangentSubspace M p →L[ℝ] tangentSubspace M p :=
  LinearMap.toContinuousLinearMap (TauCeti.shapeOperator (mongeChart M p) 0 u)

/-- Definitional unfolding of `weingartenMap`. -/
theorem weingartenMap_def (M : Set (EuclideanSpace ℝ (Fin d))) (p u : EuclideanSpace ℝ (Fin d)) :
    weingartenMap M p u =
      LinearMap.toContinuousLinearMap (TauCeti.shapeOperator (mongeChart M p) 0 u) := by rfl

/-- Pointwise evaluation of `weingartenMap`. -/
theorem weingartenMap_apply (M : Set (EuclideanSpace ℝ (Fin d))) (p u : EuclideanSpace ℝ (Fin d))
    (v : tangentSubspace M p) :
    weingartenMap M p u v = TauCeti.shapeOperator (mongeChart M p) 0 u v := by rfl

/-- Additivity of `weingartenMap` in $u$. -/
theorem weingartenMap_add (M : Set (EuclideanSpace ℝ (Fin d)))
    (p u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    weingartenMap M p (u₁ + u₂) = weingartenMap M p u₁ + weingartenMap M p u₂ := by
  ext v; simp [weingartenMap_apply, TauCeti.shapeOperator_add]

/-- Scalar homogeneity of `weingartenMap` in $u$. -/
theorem weingartenMap_smul (M : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) (c : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    weingartenMap M p (c • u) = c • weingartenMap M p u := by
  ext v; simp [weingartenMap_apply, TauCeti.shapeOperator_smul]

/-- Vanishing of `weingartenMap` at $u = 0$. -/
@[simp] theorem weingartenMap_zero (M : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) : weingartenMap M p 0 = 0 := by
  ext v; simp [weingartenMap_apply, TauCeti.shapeOperator_zero]

/-- Negation of `weingartenMap` in $u$. -/
@[simp] theorem weingartenMap_neg (M : Set (EuclideanSpace ℝ (Fin d)))
    (p u : EuclideanSpace ℝ (Fin d)) : weingartenMap M p (-u) = -weingartenMap M p u := by
  ext v; simp [weingartenMap_apply, TauCeti.shapeOperator_neg]

/-- Subtraction of `weingartenMap` in $u$. -/
theorem weingartenMap_sub (M : Set (EuclideanSpace ℝ (Fin d)))
    (p u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    weingartenMap M p (u₁ - u₂) = weingartenMap M p u₁ - weingartenMap M p u₂ := by
  ext v; simp [weingartenMap_apply, TauCeti.shapeOperator_sub]

/-- Tangential directions lie in the kernel of $u \mapsto S_p^u$. -/
theorem weingartenMap_of_mem_tangentSubspace (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p u : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) (hu : u ∈ tangentSubspace M p) :
    weingartenMap M p u = 0 := by
  have hmem : u ∈ (fderiv ℝ (mongeChart M p) 0).range := by
    rw [fderiv_mongeChart_zero hM hr hp]; exact ⟨⟨u, hu⟩, rfl⟩
  ext v; simp [weingartenMap_apply, TauCeti.shapeOperator_of_mem_range hmem]

/-- Fundamental Weingarten identity
$\langle S_p^u v, w\rangle = \langle u, \psi_p''(0)[v,w]\rangle$. -/
theorem inner_weingartenMap_apply (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) (u : EuclideanSpace ℝ (Fin d))
    (v w : tangentSubspace M p) :
    ⟪weingartenMap M p u v, w⟫ = ⟪u, fderiv ℝ (fderiv ℝ (mongeChart M p)) 0 v w⟫ := by
  have h1 := TauCeti.inner_fderiv_shapeOperator_apply
    (injective_fderiv_mongeChart hM hr hp (Metric.mem_ball_self (mongeRadius_pos hM))) u v w
  rw [fderiv_mongeChart_zero hM hr hp,
    ← (secondFDeriv_mongeChart_zero_eq_secondFundamentalForm hM hr hp).2] at h1
  simpa [weingartenMap_apply, Submodule.subtypeL_apply] using h1

/-- Self-adjointness of `weingartenMap M p u` on $\mathrm{T}_p\mathcal{M}$. -/
theorem isSymmetric_weingartenMap (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) (u : EuclideanSpace ℝ (Fin d)) :
    (weingartenMap M p u : Module.End ℝ (tangentSubspace M p)).IsSymmetric := fun v w ↦ by
  have hc := (mongeChart_cdAt0 hM hr hp).inner_fderiv_shapeOperator_apply_comm u v w
  rw [fderiv_mongeChart_zero hM hr hp] at hc
  simpa [weingartenMap_apply, Submodule.subtypeL_apply] using hc

/-- Operator-norm reach bound $\|S_p^u\| \le \|u\| \cdot \mathrm{invReach}(\mathcal{M})$. -/
theorem norm_weingartenMap_le (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) (u : EuclideanSpace ℝ (Fin d)) :
    ‖weingartenMap M p u‖ ≤ ‖u‖ * invReach M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [invReach_nonneg M]) fun v ↦ ?_
  set w := weingartenMap M p u v
  by_cases hw0 : w = 0
  · rw [hw0, norm_zero]; positivity [invReach_nonneg M]
  have hd2 := opNorm_bilin_le (norm_secondFDeriv_mongeChart_zero_le_invReach hM hr hp) v w
  have hsq : ‖w‖ * ‖w‖ ≤ ‖u‖ * invReach M * ‖v‖ * ‖w‖ := by
    rw [← sq, ← real_inner_self_eq_norm_sq w, inner_weingartenMap_apply hM hr hp u v w]
    exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hd2 (norm_nonneg u)).trans_eq
      (by ring))
  exact le_of_mul_le_mul_right hsq (norm_pos_iff.mpr hw0)

/-- Sign-reversed normalization identity for `weingartenMap M p (p - x)` when `x ≠ p`. -/
theorem weingartenMap_sub_rev_eq (M : Set (EuclideanSpace ℝ (Fin d)))
    (p x : EuclideanSpace ℝ (Fin d)) (hx : x ≠ p) :
    p - x = (-‖x - p‖) • (‖x - p‖⁻¹ • (x - p)) ∧
      weingartenMap M p (p - x) = (-‖x - p‖) • weingartenMap M p (‖x - p‖⁻¹ • (x - p)) := by
  have hpx : p - x = (-‖x - p‖) • (‖x - p‖⁻¹ • (x - p)) := by
    rw [smul_smul, neg_mul, mul_inv_cancel₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hx)).ne',
      neg_smul, one_smul, neg_sub]
  exact ⟨hpx, by rw [hpx, weingartenMap_smul]⟩

/-- Reach-radius bridge to an open tubular neighborhood $\mathcal{T}(\tau')$. -/
theorem exists_tubularNhbd_radius_of_ofReal_infDist_lt (hM_ne : M.Nonempty)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M) :
    ∃ τ' > 0, x ∈ tubularNhbd M τ' ∧ ENNReal.ofReal τ' < Metric.federerReachEdist M := by
  rcases eq_or_ne (Metric.federerReachEdist M) ⊤ with htop | htop
  · exact ⟨Metric.infDist x M + 1, by linarith [Metric.infDist_nonneg (x := x) (s := M)],
      (mem_tubularNhbd_iff_infDist_lt hM_ne).mpr (lt_add_one _), by simp [htop]⟩
  have hR := (ENNReal.ofReal_lt_iff_lt_toReal Metric.infDist_nonneg htop).mp hx
  rw [← Metric.federerReach_def] at hR; set τ' := (Metric.infDist x M + Metric.federerReach M) / 2
  have hτ'0 : 0 < τ' := by dsimp [τ']; linarith [Metric.infDist_nonneg (x := x) (s := M)]
  exact ⟨τ', hτ'0, (mem_tubularNhbd_iff_infDist_lt hM_ne).mpr (by dsimp [τ']; linarith),
    by rw [ENNReal.ofReal_lt_iff_lt_toReal hτ'0.le htop, ← Metric.federerReach_def]; dsimp [τ']
       linarith⟩

/-- Converse reach-tube bridge from $x \in \mathcal{T}(\tau')$ to $\mathrm{infDist}(x,\mathcal{M}) <
\tau_{\mathcal{M}}$. -/
theorem ofReal_infDist_lt_federerReachEdist_of_mem_tubularNhbd (hM_ne : M.Nonempty) {τ' : ℝ}
    (hτ'_le : ENNReal.ofReal τ' ≤ Metric.federerReachEdist M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ tubularNhbd M τ') :
    ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M :=
  have hd := (mem_tubularNhbd_iff_infDist_lt hM_ne).mp hx
  ((ENNReal.ofReal_lt_ofReal_iff (Metric.infDist_nonneg.trans_lt hd)).mpr hd).trans_le hτ'_le

/-- Inside the reach tube, $\pi(x) \in \mathcal{M}$, $\|x - \pi(x)\| = \mathrm{infDist}(x,
\mathcal{M})$, and $\|x - \pi(x)\| \cdot \mathrm{invReach}(\mathcal{M}) < 1$. -/
theorem nearestPointProj_mem_and_norm_eq_of_lt (hM_ne : M.Nonempty) (hM_closed : IsClosed M)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M) :
    Metric.nearestPointProj M x ∈ M ∧ ‖x - Metric.nearestPointProj M x‖ = Metric.infDist x M ∧
      ‖x - Metric.nearestPointProj M x‖ * invReach M < 1 := by
  obtain ⟨τ', _, hx_tub, hτ'_lt⟩ := exists_tubularNhbd_radius_of_ofReal_infDist_lt hM_ne hx
  have hnorm : ‖x - Metric.nearestPointProj M x‖ = Metric.infDist x M := by
    rw [← dist_eq_norm, Metric.dist_nearestPointProj_of_mem_unpSet
      (tubularNhbd_subset_unpSet hM_ne hM_closed hτ'_lt.le hx_tub)]
  exact ⟨nearestPointProj_mem_of_mem_tubularNhbd hM_ne hM_closed hτ'_lt.le hx_tub, hnorm,
    hnorm ▸ mul_invReach_lt_one Metric.infDist_nonneg hx⟩

/-- Squared-distance Hessian $H_x = I_{\mathrm{T}_{\pi(x)}\mathcal{M}} + S_{\pi(x)}^{\pi(x)-x}$. -/
def sqDistHessian (M : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    tangentSubspace M (Metric.nearestPointProj M x) →L[ℝ]
      tangentSubspace M (Metric.nearestPointProj M x) :=
  ContinuousLinearMap.id ℝ _ +
    weingartenMap M (Metric.nearestPointProj M x) (Metric.nearestPointProj M x - x)

/-- Definitional unfolding of `sqDistHessian`. -/
theorem sqDistHessian_def (M : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    sqDistHessian M x = ContinuousLinearMap.id ℝ _ +
      weingartenMap M (Metric.nearestPointProj M x) (Metric.nearestPointProj M x - x) := by rfl

/-- Pointwise evaluation of `sqDistHessian`. -/
@[simp] theorem sqDistHessian_apply (M : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (v : tangentSubspace M (Metric.nearestPointProj M x)) :
    sqDistHessian M x v = v +
      weingartenMap M (Metric.nearestPointProj M x) (Metric.nearestPointProj M x - x) v := by rfl

/-- At $p \in \mathcal{M}$, `sqDistHessian M p = id`. -/
@[simp] theorem sqDistHessian_of_mem {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) :
    sqDistHessian M p = ContinuousLinearMap.id ℝ _ := by
  rw [sqDistHessian_def, Metric.nearestPointProj_of_mem hp, sub_self, weingartenMap_zero, add_zero]

/-- Self-adjointness of `sqDistHessian M x`. -/
theorem isSymmetric_sqDistHessian (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M) :
    (sqDistHessian M x : Module.End ℝ
      (tangentSubspace M (Metric.nearestPointProj M x))).IsSymmetric := fun v w ↦ by
  have hpM := (nearestPointProj_mem_and_norm_eq_of_lt hM.1 hM.2.1.isClosed hx).1
  simp only [ContinuousLinearMap.coe_coe, sqDistHessian_apply, inner_add_left, inner_add_right]
  congr 1; exact isSymmetric_weingartenMap hM hr hpM (Metric.nearestPointProj M x - x) v w

/-- Coercivity lower bound $\langle H_x v, v\rangle \ge (1 - \|x - \pi(x)\| \cdot
\mathrm{invReach}(\mathcal{M})) \|v\|^2$. -/
theorem inner_sqDistHessian_ge (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M)
    (v : tangentSubspace M (Metric.nearestPointProj M x)) :
    (1 - ‖x - Metric.nearestPointProj M x‖ * invReach M) * ‖v‖ ^ 2 ≤
      ⟪sqDistHessian M x v, v⟫ := by
  have hpM := (nearestPointProj_mem_and_norm_eq_of_lt hM.1 hM.2.1.isClosed hx).1
  set S := weingartenMap M (Metric.nearestPointProj M x) (Metric.nearestPointProj M x - x)
  have hS := norm_weingartenMap_le hM hr hpM (Metric.nearestPointProj M x - x)
  rw [norm_sub_rev (Metric.nearestPointProj M x) x] at hS
  have hcs : ‖S v‖ * ‖v‖ ≤ (‖x - Metric.nearestPointProj M x‖ * invReach M) * ‖v‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right (S.le_opNorm v) (norm_nonneg v)
    rw [mul_assoc, ← sq] at h1; exact h1.trans (by gcongr)
  have hinner := neg_le_of_abs_le (abs_real_inner_le_norm (S v) v)
  rw [sqDistHessian_apply, inner_add_left, real_inner_self_eq_norm_sq]; linarith

/-- Continuous linear equivalence inverting $H_x$ on $\mathrm{T}_{\pi(x)}\mathcal{M}$. -/
def sqDistHessianEquiv (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M) :
    tangentSubspace M (Metric.nearestPointProj M x) ≃L[ℝ]
      tangentSubspace M (Metric.nearestPointProj M x) :=
  let H := sqDistHessian M x
  have hpos := sub_pos.mpr (nearestPointProj_mem_and_norm_eq_of_lt hM.1 hM.2.1.isClosed hx).2.2
  have hinj : Injective H := fun v₁ v₂ heq ↦ by
    have hc := inner_sqDistHessian_ge hM hr hx (v₁ - v₂)
    rw [show H (v₁ - v₂) = 0 from by rw [map_sub, heq, sub_self], inner_zero_left] at hc
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hc hpos) (sq_nonneg _))))
  (LinearEquiv.ofBijective H.toLinearMap
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  ).toContinuousLinearEquiv

/-- Underlying `ContinuousLinearMap` of `sqDistHessianEquiv` equals `sqDistHessian M x`. -/
theorem sqDistHessianEquiv_toContinuousLinearMap (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M) :
    (sqDistHessianEquiv hM hr hx : tangentSubspace M (Metric.nearestPointProj M x) →L[ℝ]
      tangentSubspace M (Metric.nearestPointProj M x)) = sqDistHessian M x := by rfl

/-- Pointwise evaluation of `sqDistHessianEquiv`. -/
theorem sqDistHessianEquiv_apply (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M)
    (v : tangentSubspace M (Metric.nearestPointProj M x)) :
    sqDistHessianEquiv hM hr hx v = sqDistHessian M x v := by rfl

private theorem norm_sqDistHessianEquiv_symm_le_of_coercive (hM : InManifoldClass k r τ M_bound M)
    (hr : 2 ≤ r) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M) {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ v : tangentSubspace M (Metric.nearestPointProj M x),
      α * ‖v‖ ^ 2 ≤ ⟪sqDistHessian M x v, v⟫) :
    ‖((sqDistHessianEquiv hM hr hx).symm : tangentSubspace M (Metric.nearestPointProj M x) →L[ℝ]
      tangentSubspace M (Metric.nearestPointProj M x))‖ ≤ α⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hα.le) fun w ↦ ?_
  set v := (sqDistHessianEquiv hM hr hx).symm w; have hcv := hcoerc v
  rw [← sqDistHessianEquiv_apply hM hr hx v, (sqDistHessianEquiv hM hr hx).apply_symm_apply w]
    at hcv
  by_cases hv0 : v = 0
  · change ‖v‖ ≤ α⁻¹ * ‖w‖; rw [hv0, norm_zero]; positivity
  have hle : α * ‖v‖ ≤ ‖w‖ := le_of_mul_le_mul_right
    (by linarith [real_inner_le_norm w v, show α * ‖v‖ ^ 2 = α * ‖v‖ * ‖v‖ by ring])
    (norm_pos_iff.mpr hv0)
  change ‖v‖ ≤ α⁻¹ * ‖w‖; rw [← div_eq_inv_mul]; exact (le_div_iff₀' hα).mpr hle

/-- Coercive operator-norm bound $\|H_x^{-1}\| \le (1 - \|x - \pi(x)\| \cdot
\mathrm{invReach}(\mathcal{M}))^{-1}$. -/
theorem norm_sqDistHessianEquiv_symm_le_invReach (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M) :
    ‖((sqDistHessianEquiv hM hr hx).symm : tangentSubspace M (Metric.nearestPointProj M x) →L[ℝ]
      tangentSubspace M (Metric.nearestPointProj M x))‖ ≤
      (1 - ‖x - Metric.nearestPointProj M x‖ * invReach M)⁻¹ :=
  norm_sqDistHessianEquiv_symm_le_of_coercive hM hr hx
    (sub_pos.mpr (nearestPointProj_mem_and_norm_eq_of_lt hM.1 hM.2.1.isClosed hx).2.2)
    (inner_sqDistHessian_ge hM hr hx)

/-! ### 2. Curvature Radius, Directional Curvature, and Maximal Curvature -/

/-- Eigenvalue magnitude bound `|μ| ≤ ‖T‖`. -/
theorem abs_eigenvalue_le_opNorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →L[ℝ] E} {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (T : Module.End ℝ E) μ) : |μ| ≤ ‖T‖ := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  exact le_of_mul_le_mul_right (by
    rw [← Real.norm_eq_abs, ← norm_smul, ← hv.apply_eq_smul]; exact T.le_opNorm v)
    (norm_pos_iff.mpr hv.2)

private lemma norm_sq_eq_sum_repr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (v : E) :
    ‖v‖ ^ 2 = ∑ i : Fin n, (b.repr v i) ^ 2 := by
  rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by change ‖b.repr v i‖ ^ 2 = _; simp

private theorem opNorm_le_of_eigenvalues_abs_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : E →L[ℝ] E}
    (hT : (T : Module.End ℝ E).IsSymmetric) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ μ : ℝ, Module.End.HasEigenvalue (T : Module.End ℝ E) μ → |μ| ≤ C) : ‖T‖ ≤ C := by
  set n := Module.finrank ℝ E; let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ E = n)
  let μ := hT.eigenvalues (rfl : Module.finrank ℝ E = n)
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun v ↦ ?_
  have hTv : ‖T v‖ ^ 2 = ∑ i : Fin n, (μ i * b.repr v i) ^ 2 := by
    rw [norm_sq_eq_sum_repr b (T v)]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h_ev : b.repr (T v) i = μ i * b.repr v i :=
      hT.eigenvectorBasis_apply_self_apply (rfl : Module.finrank ℝ E = n) v i
    rw [h_ev]
  have hsq : ‖T v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [hTv, mul_pow, norm_sq_eq_sum_repr b v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hμi := hC (μ i) (hT.hasEigenvalue_eigenvalues _ i)
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right
      (by rw [← sq_abs (μ i)]; exact sq_le_sq' (by linarith [abs_nonneg (μ i)]) hμi) (sq_nonneg _)
  nlinarith [norm_nonneg (T v), mul_nonneg hC0 (norm_nonneg v)]

private theorem inner_le_of_eigenvalues_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : E →L[ℝ] E}
    (hT : (T : Module.End ℝ E).IsSymmetric) {C : ℝ}
    (hC : ∀ μ : ℝ, Module.End.HasEigenvalue (T : Module.End ℝ E) μ → μ ≤ C) (v : E) :
    ⟪T v, v⟫ ≤ C * ‖v‖ ^ 2 := by
  set n := Module.finrank ℝ E; let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ E = n)
  let μ := hT.eigenvalues (rfl : Module.finrank ℝ E = n)
  have hinner : ⟪T v, v⟫ = ∑ i : Fin n, μ i * (b.repr v i) ^ 2 := by
    rw [← b.repr.inner_map_map (T v) v, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h_ev : b.repr (T v) i = μ i * b.repr v i :=
      hT.eigenvectorBasis_apply_self_apply (rfl : Module.finrank ℝ E = n) v i
    change b.repr v i * b.repr (T v) i = μ i * (b.repr v i) ^ 2
    rw [h_ev]; ring
  rw [hinner, norm_sq_eq_sum_repr b v, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hC (μ i) (hT.hasEigenvalue_eigenvalues _ i)) (sq_nonneg _)

/-- Inverse curvature radius $1/\rho(p,u) = \sup(\{0\} \cup \mathrm{eig}(S_p^{u/\|u\|}))$. -/
def invCurvatureRadius (M : Set (EuclideanSpace ℝ (Fin d)))
    (p u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup (insert (0 : ℝ) {μ : ℝ | Module.End.HasEigenvalue
    (weingartenMap M p (‖u‖⁻¹ • u) : Module.End ℝ (tangentSubspace M p)) μ})

/-- Definitional unfolding of `invCurvatureRadius`. -/
theorem invCurvatureRadius_def (M : Set (EuclideanSpace ℝ (Fin d)))
    (p u : EuclideanSpace ℝ (Fin d)) :
    invCurvatureRadius M p u = sSup (insert (0 : ℝ) {μ : ℝ | Module.End.HasEigenvalue
      (weingartenMap M p (‖u‖⁻¹ • u) : Module.End ℝ (tangentSubspace M p)) μ}) := by rfl

private theorem bddAbove_invCurvatureRadius (M : Set (EuclideanSpace ℝ (Fin d)))
    (p u : EuclideanSpace ℝ (Fin d)) :
    BddAbove (insert (0 : ℝ) {μ : ℝ | Module.End.HasEigenvalue
      (weingartenMap M p (‖u‖⁻¹ • u) : Module.End ℝ (tangentSubspace M p)) μ}) :=
  ⟨‖weingartenMap M p (‖u‖⁻¹ • u)‖, fun μ h ↦ by
    rcases h with rfl | hμ
    exacts [norm_nonneg _, (le_abs_self μ).trans (abs_eigenvalue_le_opNorm hμ)]⟩

/-- At $u = 0$, `invCurvatureRadius M p 0 = 0`. -/
@[simp] theorem invCurvatureRadius_zero (M : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) : invCurvatureRadius M p 0 = 0 := by
  rw [invCurvatureRadius_def]
  refine le_antisymm (csSup_le (insert_nonempty 0 _) ?_)
    (le_csSup (bddAbove_invCurvatureRadius M p 0) (mem_insert 0 _))
  rintro μ (rfl | hμ); · exact le_rfl
  simp only [norm_zero, smul_zero, weingartenMap_zero] at hμ
  have h := abs_eigenvalue_le_opNorm hμ; rw [norm_zero] at h; exact (abs_nonpos_iff.mp h).le

/-- Directional curvature $\kappa_p^{\mathcal{M}}(u) = \|S_p^{u/\|u\|}\|$. -/
def dirCurvature (M : Set (EuclideanSpace ℝ (Fin d))) (p u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖weingartenMap M p (‖u‖⁻¹ • u)‖

/-- Definitional unfolding of `dirCurvature`. -/
theorem dirCurvature_def (M : Set (EuclideanSpace ℝ (Fin d))) (p u : EuclideanSpace ℝ (Fin d)) :
    dirCurvature M p u = ‖weingartenMap M p (‖u‖⁻¹ • u)‖ := by rfl

/-- At $u = 0$, `dirCurvature M p 0 = 0`. -/
@[simp] theorem dirCurvature_zero (M : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) : dirCurvature M p 0 = 0 := by simp [dirCurvature_def]

/-- Nonnegativity of `dirCurvature`. -/
theorem dirCurvature_nonneg (M : Set (EuclideanSpace ℝ (Fin d)))
    (p u : EuclideanSpace ℝ (Fin d)) : 0 ≤ dirCurvature M p u := norm_nonneg _

/-- Positive-scalar homogeneity of `invCurvatureRadius`. -/
theorem invCurvatureRadius_smul_pos (M : Set (EuclideanSpace ℝ (Fin d)))
    (p u : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 < c) :
    invCurvatureRadius M p (c • u) = invCurvatureRadius M p u := by
  have heq : ‖c • u‖⁻¹ • (c • u) = ‖u‖⁻¹ • u := by
    rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul]; congr 1; field_simp [hc.ne']
  simp only [invCurvatureRadius_def, heq]

/-- Scale invariance of `dirCurvature` under nonzero scaling. -/
theorem dirCurvature_smul_ne_zero (M : Set (EuclideanSpace ℝ (Fin d)))
    (p u : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : c ≠ 0) :
    dirCurvature M p (c • u) = dirCurvature M p u := by
  have heq : ‖c • u‖⁻¹ • (c • u) = (|c|⁻¹ * c) • (‖u‖⁻¹ • u) := by
    rw [norm_smul, Real.norm_eq_abs, mul_inv, smul_smul, smul_smul]; congr 1; ring
  rw [dirCurvature_def, dirCurvature_def, heq, weingartenMap_smul, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_inv, abs_abs, inv_mul_cancel₀ (abs_ne_zero.mpr hc), one_mul]

/-- Spectral Rayleigh bound $\langle S_p^{u/\|u\|} v, v\rangle \le \frac{1}{\rho(p, u)} \|v\|^2$.
-/
theorem inner_weingartenMap_le_invCurvatureRadius (hM : InManifoldClass k r τ M_bound M)
    (hr : 2 ≤ r) {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) (u : EuclideanSpace ℝ (Fin d))
    (v : tangentSubspace M p) :
    ⟪weingartenMap M p (‖u‖⁻¹ • u) v, v⟫ ≤ invCurvatureRadius M p u * ‖v‖ ^ 2 :=
  inner_le_of_eigenvalues_le (isSymmetric_weingartenMap hM hr hp _) (fun _ hμ ↦ by
    rw [invCurvatureRadius_def]
    exact le_csSup (bddAbove_invCurvatureRadius M p u) (mem_insert_of_mem 0 hμ)) v

/-- Spectral formula $\kappa_p^{\mathcal{M}}(u) = \sup (\{0\} \cup \{|\mu| \mid \mu \in
\mathrm{eig}(S_p^{u/\|u\|})\})$. -/
theorem dirCurvature_eq_sSup_abs_eigenvalue (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) (u : EuclideanSpace ℝ (Fin d)) :
    dirCurvature M p u = sSup (insert (0 : ℝ) ((fun μ : ℝ ↦ |μ|) '' {μ : ℝ |
      Module.End.HasEigenvalue
        (weingartenMap M p (‖u‖⁻¹ • u) : Module.End ℝ (tangentSubspace M p)) μ})) := by
  set S := weingartenMap M p (‖u‖⁻¹ • u)
  let Eigs := insert (0 : ℝ) ((fun μ : ℝ ↦ |μ|) '' {μ : ℝ |
    Module.End.HasEigenvalue (S : Module.End ℝ (tangentSubspace M p)) μ})
  have hbdd : BddAbove Eigs := ⟨‖S‖, fun _ h ↦ by
    rcases h with rfl | ⟨_, hμ, rfl⟩; exacts [norm_nonneg S, abs_eigenvalue_le_opNorm hμ]⟩
  exact le_antisymm (opNorm_le_of_eigenvalues_abs_le (isSymmetric_weingartenMap hM hr hp _)
    (le_csSup hbdd (mem_insert 0 _)) fun μ hμ ↦ le_csSup hbdd (mem_insert_of_mem 0 ⟨μ, hμ, rfl⟩))
    (csSup_le (insert_nonempty 0 _) fun _ h ↦ by
      rcases h with rfl | ⟨_, hμ, rfl⟩; exacts [norm_nonneg S, abs_eigenvalue_le_opNorm hμ])

/-- Maximal curvature $\kappa_{\mathcal{M}} = \sup_{p \in \mathcal{M},\,
u \in \mathrm{N}_p\mathcal{M},\, \|u\|=1} \kappa_p^{\mathcal{M}}(u)$. -/
def maxCurvature (M : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup {κ : ℝ | ∃ p ∈ M, ∃ u ∈ normalSubspace M p, ‖u‖ = 1 ∧ κ = dirCurvature M p u}

/-- Definitional unfolding of `maxCurvature`. -/
theorem maxCurvature_def (M : Set (EuclideanSpace ℝ (Fin d))) : maxCurvature M =
    sSup {κ : ℝ | ∃ p ∈ M, ∃ u ∈ normalSubspace M p, ‖u‖ = 1 ∧ κ = dirCurvature M p u} := by rfl

private lemma maxCurvature_elem_le_invReach (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r) :
    ∀ κ ∈ {κ : ℝ | ∃ p ∈ M, ∃ u ∈ normalSubspace M p, ‖u‖ = 1 ∧ κ = dirCurvature M p u},
      κ ≤ invReach M := by
  rintro _ ⟨q, hq, v, _, hv1, rfl⟩
  exact (norm_weingartenMap_le hM hr hq _).trans_eq (by simp [hv1])

/-- Nonnegativity of `invCurvatureRadius`. -/
theorem invCurvatureRadius_nonneg (M : Set (EuclideanSpace ℝ (Fin d)))
    (p u : EuclideanSpace ℝ (Fin d)) : 0 ≤ invCurvatureRadius M p u :=
  le_csSup (bddAbove_invCurvatureRadius M p u) (mem_insert 0 _)

/-- Hierarchy bound $1 / \rho(p, u) \le \kappa_p^{\mathcal{M}}(u)$. -/
theorem invCurvatureRadius_le_dirCurvature (M : Set (EuclideanSpace ℝ (Fin d)))
    (p u : EuclideanSpace ℝ (Fin d)) : invCurvatureRadius M p u ≤ dirCurvature M p u :=
  csSup_le (insert_nonempty 0 _) fun μ h ↦ by
    rcases h with rfl | hμ
    exacts [norm_nonneg _, (le_abs_self μ).trans (abs_eigenvalue_le_opNorm hμ)]

/-- Hierarchy bound $\kappa_p^{\mathcal{M}}(u) \le \kappa_{\mathcal{M}}$. -/
theorem dirCurvature_le_maxCurvature (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r)
    {p u : EuclideanSpace ℝ (Fin d)} (hp : p ∈ M) (hu : u ∈ normalSubspace M p) :
    dirCurvature M p u ≤ maxCurvature M := by
  by_cases hu0 : u = 0
  · subst hu0; rw [dirCurvature_zero, maxCurvature_def]
    exact Real.sSup_nonneg (by rintro _ ⟨q, _, v, _, _, rfl⟩; exact dirCurvature_nonneg M q v)
  rw [← dirCurvature_smul_ne_zero M p u (inv_ne_zero (norm_ne_zero_iff.mpr hu0)), maxCurvature_def]
  exact le_csSup ⟨invReach M, maxCurvature_elem_le_invReach hM hr⟩
    ⟨p, hp, ‖u‖⁻¹ • u, (normalSubspace M p).smul_mem _ hu, norm_smul_inv_norm hu0, rfl⟩

/-- Nonnegativity of `maxCurvature`. -/
theorem maxCurvature_nonneg (M : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ maxCurvature M :=
  Real.sSup_nonneg (by rintro _ ⟨q, _, v, _, _, rfl⟩; exact dirCurvature_nonneg M q v)

/-- Reach bound $\kappa_{\mathcal{M}} \le \mathrm{invReach}(\mathcal{M})$. -/
theorem maxCurvature_le_invReach (hM : InManifoldClass k r τ M_bound M) (hr : 2 ≤ r) :
    maxCurvature M ≤ invReach M :=
  Real.sSup_le (maxCurvature_elem_le_invReach hM hr) (invReach_nonneg M)

/-- Curvature-radius coercivity bound on $H_x$. -/
theorem inner_sqDistHessian_ge_invCurvatureRadius (hM : InManifoldClass k r τ M_bound M)
    (hr : 2 ≤ r) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M)
    (v : tangentSubspace M (Metric.nearestPointProj M x)) :
    (1 - ‖Metric.nearestPointProj M x - x‖ *
      invCurvatureRadius M (Metric.nearestPointProj M x) (x - Metric.nearestPointProj M x)) *
      ‖v‖ ^ 2 ≤ ⟪sqDistHessian M x v, v⟫ := by
  let p := Metric.nearestPointProj M x
  have hpM := (nearestPointProj_mem_and_norm_eq_of_lt hM.1 hM.2.1.isClosed hx).1
  by_cases hxp : x = p
  · change (1 - ‖p - x‖ * invCurvatureRadius M p (x - p)) * ‖v‖ ^ 2 ≤
      ⟪v + weingartenMap M p (p - x) v, v⟫
    rw [sub_eq_zero.mpr hxp.symm, sub_eq_zero.mpr hxp, weingartenMap_zero, zero_apply, add_zero,
      norm_zero, zero_mul, sub_zero, one_mul, real_inner_self_eq_norm_sq]
  set u := x - p
  have hmul := mul_le_mul_of_nonneg_left
    (inner_weingartenMap_le_invCurvatureRadius hM hr hpM u v) (norm_nonneg u)
  rw [sqDistHessian_apply, (weingartenMap_sub_rev_eq M p x hxp).2, smul_apply, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_sub_rev p x]
  change (1 - ‖u‖ * invCurvatureRadius M p u) * ‖v‖ ^ 2 ≤
    ‖v‖ ^ 2 + (-‖u‖) * ⟪weingartenMap M p (‖u‖⁻¹ • u) v, v⟫; linarith

/-- Curvature-radius bound on $\|H_x^{-1}\|$. -/
theorem norm_sqDistHessianEquiv_symm_le_invCurvatureRadius (hM : InManifoldClass k r τ M_bound M)
    (hr : 2 ≤ r) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ENNReal.ofReal (Metric.infDist x M) < Metric.federerReachEdist M) :
    ‖((sqDistHessianEquiv hM hr hx).symm : tangentSubspace M (Metric.nearestPointProj M x) →L[ℝ]
      tangentSubspace M (Metric.nearestPointProj M x))‖ ≤
      (1 - ‖Metric.nearestPointProj M x - x‖ * invCurvatureRadius M (Metric.nearestPointProj M x)
        (x - Metric.nearestPointProj M x))⁻¹ := by
  let p := Metric.nearestPointProj M x
  have hinfo := nearestPointProj_mem_and_norm_eq_of_lt hM.1 hM.2.1.isClosed hx
  have hcurv_le : invCurvatureRadius M p (x - p) ≤ invReach M :=
    (invCurvatureRadius_le_dirCurvature M p (x - p)).trans ((dirCurvature_le_maxCurvature hM hr
      hinfo.1 (mem_normal_sub_nearestPointProj hM (by omega) x)).trans (maxCurvature_le_invReach
      hM hr))
  have hα_pos : 0 < 1 - ‖p - x‖ * invCurvatureRadius M p (x - p) :=
    lt_of_lt_of_le (sub_pos.mpr hinfo.2.2) (by rw [norm_sub_rev p x]; gcongr)
  exact norm_sqDistHessianEquiv_symm_le_of_coercive hM hr hx hα_pos
    (inner_sqDistHessian_ge_invCurvatureRadius hM hr hx)

/-! ### 3. Unit Circle Weingarten and Curvature Witnesses -/

/-- Witness `InManifoldClass 1 2 0 M_bound unitCircle` on $\mathbb{S}^1$. -/
theorem unitCircle_inManifold : ∃ M_bound > 0, InManifoldClass 1 2 0 M_bound unitCircle :=
  exists_inManifoldClass_unitCircle 2 le_rfl (τ := 0) (by norm_num) (by norm_num)

/-- Norm `‖unitCircleBase‖ = 1`. -/
theorem norm_unitCircleBase : ‖unitCircleBase‖ = 1 := by
  simpa [unitCircle_def] using unitCircleBase_mem_unitCircle

/-- Nontriviality of `tangentSubspace unitCircle p` for `p ∈ unitCircle`. -/
theorem unitCircle_tangent_nontrivial {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitCircle) :
    Nontrivial (tangentSubspace unitCircle p) := by
  have hfin : Module.finrank ℝ (tangentSubspace unitCircle p) = 1 := by
    have h := (isEmbeddedSubmanifold_unitCircle 2).finrank_submanifoldTangentSubspace
      (by norm_num) hp
    rwa [← tangentSubspace_def] at h
  exact Module.nontrivial_of_finrank_pos (hfin ▸ zero_lt_one)

/-- Identity operator norm on `tangentSubspace unitCircle p` equals `1`. -/
theorem unitCircle_tangent_norm_id {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitCircle) :
    ‖ContinuousLinearMap.id ℝ (tangentSubspace unitCircle p)‖ = 1 := by
  have : Nontrivial (tangentSubspace unitCircle p) := unitCircle_tangent_nontrivial hp
  have : NontrivialTopology (tangentSubspace unitCircle p) :=
    nontrivial_iff_nontrivialTopology.mp inferInstance
  exact ContinuousLinearMap.norm_id

/-- Second derivative of the unit circle Monge chart: $\psi_p''(0)[v, w] = -\langle v, w\rangle p$.
-/
theorem secondFDeriv_mongeChart_zero_unitCircle {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ unitCircle) (v w : tangentSubspace unitCircle p) :
    fderiv ℝ (fderiv ℝ (mongeChart unitCircle p)) 0 v w = (-⟪(v : EuclideanSpace ℝ (Fin 2)),
      (w : EuclideanSpace ℝ (Fin 2))⟫) • p := by
  obtain ⟨M_bound, _, hUC⟩ := unitCircle_inManifold; let ψ := mongeChart unitCircle p
  have hcd : ContDiffAt ℝ 2 ψ 0 := mongeChart_cdAt0 hUC le_rfl hp
  have hev1 : (fun z ↦ ‖ψ z - 0‖ ^ 2) =ᶠ[𝓝 0] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (mongeRadius_pos hUC))]
      with z hz
    have hm : ‖ψ z‖ = 1 := by simpa [unitCircle_def] using mongeChart_mem hUC le_rfl hp hz
    rw [sub_zero, hm, one_pow]
  have hfd2 := TauCeti.fderiv_fderiv_norm_sq_sub_comp_apply (a := 0) hcd v w
  have hc0 : fderiv ℝ (fderiv ℝ fun _ : tangentSubspace unitCircle p ↦ (1 : ℝ)) 0 = 0 := by
    rw [show fderiv ℝ (fderiv ℝ fun _ : tangentSubspace unitCircle p ↦ (1 : ℝ)) 0 = 0 from by
      rw [show fderiv ℝ (fun _ : tangentSubspace unitCircle p ↦ (1 : ℝ)) = 0 from by ext1 z; simp]
      simp]
  rw [hev1.fderiv.fderiv_eq, hc0, zero_apply, zero_apply] at hfd2; dsimp only [ψ] at hfd2
  rw [fderiv_mongeChart_zero hUC le_rfl hp, mongeChart_apply_zero hUC le_rfl hp, sub_zero] at hfd2
  change 0 = 2 * (⟪(v : EuclideanSpace ℝ (Fin 2)), w.1⟫ + ⟪p, fderiv ℝ (fderiv ℝ ψ) 0 v w⟫) at hfd2
  set n := fderiv ℝ (fderiv ℝ ψ) 0 v w
  have hinner : ⟪p, n⟫ = -⟪(v : EuclideanSpace ℝ (Fin 2)), w.1⟫ := by linarith
  have hn_N : n ∈ normalSubspace unitCircle p := by
    change fderiv ℝ (fderiv ℝ (mongeChart unitCircle p)) 0 v w ∈ normalSubspace unitCircle p
    rw [(secondFDeriv_mongeChart_zero_eq_secondFundamentalForm hUC le_rfl hp).2]
    have h1 := TauCeti.secondFundamentalForm_apply_mem_orthogonal (𝕜 := ℝ)
      (mongeChart unitCircle p) 0 v w
    rw [fderiv_mongeChart_zero hUC le_rfl hp] at h1
    simpa [normalSubspace_def, Submodule.mem_orthogonal] using h1
  have hp_N : p ∈ normalSubspace unitCircle p := mem_normalSubspace_iff.mpr fun t ht ↦ by
    rw [real_inner_comm]; exact (mem_tangentSubspace_unitCircle_iff hp).mp ht
  have hres_T : n - ⟪p, n⟫ • p ∈ tangentSubspace unitCircle p := by
    rw [mem_tangentSubspace_unitCircle_iff hp, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, show ‖p‖ = 1 from by simpa [unitCircle_def] using hp,
      one_pow, mul_one, sub_self]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp (mem_normalSubspace_iff.mp
    ((normalSubspace unitCircle p).sub_mem hn_N ((normalSubspace unitCircle p).smul_mem _ hp_N))
    _ hres_T))).trans (by rw [hinner])

/-- Explicit Weingarten map on $\mathbb{S}^1$: $S_p^u = -\langle u, p\rangle\,I$. -/
theorem weingartenMap_unitCircle {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitCircle)
    (u : EuclideanSpace ℝ (Fin 2)) :
    weingartenMap unitCircle p u = (-⟪u, p⟫) • ContinuousLinearMap.id ℝ _ := by
  obtain ⟨_, _, hUC⟩ := unitCircle_inManifold
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
  rw [inner_weingartenMap_apply hUC le_rfl hp u v w, secondFDeriv_mongeChart_zero_unitCircle hp v w,
    smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_smul_right]
  change _ = (-⟪u, p⟫) * ⟪(v : EuclideanSpace ℝ (Fin 2)), w.1⟫; ring

/-- Outward inverse curvature radius on $\mathbb{S}^1$ vanishes: $1 / \rho(p, p) = 0$. -/
@[simp] theorem invCurvatureRadius_unitCircle_outward {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ unitCircle) : invCurvatureRadius unitCircle p p = 0 := by
  have hp1 : ‖p‖ = 1 := by simpa [unitCircle_def] using hp
  have hW : weingartenMap unitCircle p (‖p‖⁻¹ • p) = -ContinuousLinearMap.id ℝ _ := by
    rw [hp1, inv_one, one_smul, weingartenMap_unitCircle hp p, real_inner_self_eq_norm_sq, hp1,
      one_pow, neg_one_smul]
  rw [invCurvatureRadius_def, hW]
  have hle : ∀ μ ∈ insert (0 : ℝ) {μ : ℝ | Module.End.HasEigenvalue
      ((-ContinuousLinearMap.id ℝ (tangentSubspace unitCircle p) :
        tangentSubspace unitCircle p →L[ℝ] tangentSubspace unitCircle p) :
        Module.End ℝ (tangentSubspace unitCircle p)) μ}, μ ≤ 0 := by
    rintro μ (rfl | hμ); · exact le_rfl
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have h0 : (μ + 1) • v = 0 := by
      have happ : -v = μ • v := hv.apply_eq_smul; rw [add_smul, one_smul, ← happ, neg_add_cancel]
    linarith [(smul_eq_zero.mp h0).resolve_right hv.2]
  exact le_antisymm (csSup_le (insert_nonempty 0 _) hle) (le_csSup ⟨0, hle⟩ (mem_insert 0 _))

/-- Inward inverse curvature radius on $\mathbb{S}^1$: $1 / \rho(p, -p) = 1$. -/
@[simp] theorem invCurvatureRadius_unitCircle_inward {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ unitCircle) : invCurvatureRadius unitCircle p (-p) = 1 := by
  have hp1 : ‖p‖ = 1 := by simpa [unitCircle_def] using hp
  have hW : weingartenMap unitCircle p (‖-p‖⁻¹ • (-p)) = ContinuousLinearMap.id ℝ _ := by
    rw [norm_neg, hp1, inv_one, one_smul, weingartenMap_unitCircle hp (-p), inner_neg_left,
      real_inner_self_eq_norm_sq, hp1, one_pow, neg_neg, one_smul]
  have := unitCircle_tangent_nontrivial hp
  obtain ⟨v, hv⟩ := exists_ne (0 : tangentSubspace unitCircle p)
  have hle : invCurvatureRadius unitCircle p (-p) ≤ 1 :=
    (invCurvatureRadius_le_dirCurvature _ _ _).trans (by
      rw [dirCurvature_def, hW, unitCircle_tangent_norm_id hp])
  refine le_antisymm hle ?_; rw [invCurvatureRadius_def, hW]
  exact le_csSup (hW ▸ bddAbove_invCurvatureRadius unitCircle p (-p))
    (mem_insert_of_mem 0 (Module.End.hasEigenvalue_of_hasEigenvector ⟨by simp, hv⟩))

/-- Maximal curvature of $\mathbb{S}^1$ equals $1$: `maxCurvature unitCircle = 1`. -/
@[simp] theorem maxCurvature_unitCircle : maxCurvature unitCircle = 1 := by
  obtain ⟨_, _, hUC⟩ := unitCircle_inManifold
  have hle : maxCurvature unitCircle ≤ 1 := by
    rw [← invReach_unitCircle]; exact maxCurvature_le_invReach hUC le_rfl
  have hbase_N : unitCircleBase ∈ normalSubspace unitCircle unitCircleBase :=
    mem_normalSubspace_iff.mpr fun t ht ↦ by
      rw [real_inner_comm]
      exact (mem_tangentSubspace_unitCircle_iff unitCircleBase_mem_unitCircle).mp ht
  have hdir1 : dirCurvature unitCircle unitCircleBase unitCircleBase = 1 := by
    rw [dirCurvature_def, norm_unitCircleBase, inv_one, one_smul,
      weingartenMap_unitCircle unitCircleBase_mem_unitCircle unitCircleBase,
      real_inner_self_eq_norm_sq, norm_unitCircleBase, one_pow, norm_smul, norm_neg, norm_one,
      one_mul, unitCircle_tangent_norm_id unitCircleBase_mem_unitCircle]
  exact le_antisymm hle (hdir1 ▸ dirCurvature_le_maxCurvature hUC le_rfl
    unitCircleBase_mem_unitCircle hbase_N)

end

end Papers.arxiv_2509_23357
