module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constant Pinteaux, Gijs M. Tuynman, "The
   rolling tangent space, a forgotten vision on parallel transport and geodesics",
   arXiv:2510.10247v2, https://arxiv.org/abs/2510.10247v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.Triangle
public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2510_10247.RollingSpace
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2510_10247.TraceCalculus

/-!
# Ambient Rolling Isometries, Developable Ruled Surfaces, Levi-Civita ODEs, and Sphere Traces

This module formalizes the three-dimensional surface geometry connecting the rolling tangent space
to Persico's rolling surfaces and Levi-Civita's developable ruled surfaces, together with the
explicit equatorial and small-circle trace-curve examples on the unit 2-sphere, for Constant
Pinteaux and Gijs M. Tuynman, *The rolling tangent space, a forgotten vision on parallel transport
and geodesics* (`arXiv:2510.10247v2`), under standard Lean axioms.

## Main declarations and source correspondence

- `RollingTanSpace260520_arXiv.tex` lines 1810–1871 (Section 4 ambient positive isometries and
  Persico rolling surfaces): `existsUnique_ambientRollingEquiv`, `ambientRollingEquiv`,
  `ambientRollingEquiv_spec`, `ambientRollingEquiv_eq`, `ambientRollingEquiv_self`,
  `ambientRollingEquiv_trans`, `ambientRollingEquiv_symm`, `rollingSurface`,
  `isEmbeddedSubmanifold_rollingSurface`, `traceCurve_mem_rollingSurface`,
  `affineTangentSpace_rollingSurface_at_traceCurve`.
- `RollingTanSpace260520_arXiv.tex` lines 1894–1981 (Section 4 unit normal fields,
  and footnote Levi-Civita parallel-transport equation):
  `IsUnitNormalAlong`, `eq_or_eq_neg_of_continuousOn_unitNormalAlong`,
  `exists_contDiffOn_unitNormalAlong`, `ruledSurfaceParam`,
  `ruledSurfaceParam_mem_affineTangentSpace`, `span_deriv_ruledSurfaceParam_eq_tangentSubspace`,
  `ambientRollingEquiv_trajectory_ode_unique`,
  `derivWithin_linearIsometryEquiv_ambientRollingEquiv_eq`,
  `derivWithin_parallelTransportVec_eq_cross`.
- `RollingTanSpace260520_arXiv.tex` lines 508–510 (Section 2 sphere rolling examples):
  `traceCurve_equatorS2`, `smallCircleS2`, `smallCircleMeridianS2`, `smallCircleCenterS2`,
  `traceCurve_smallCircleS2_eq`, `norm_traceCurve_smallCircleS2_sub_center`,
  `dist_traceCurve_smallCircleS2_center`.
-/

public section

open Set
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

namespace Papers.arxiv_2510_10247

section PrivateHelpers

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

private theorem finrank_tangentSubspace_two {M : Set Euc3}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc3) 2 2 M) {p : Euc3} (hp : p ∈ M) :
    Module.finrank ℝ (tangentSubspace M p) = 2 :=
  tangentSubspace_def M p ▸ hM.finrank_submanifoldTangentSubspace (by norm_num : (1 : ℕ∞ω) ≤ 2) hp

private theorem finrank_orthogonal_tangentSubspace_one {M : Set Euc3}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc3) 2 2 M) {p : Euc3} (hp : p ∈ M) :
    Module.finrank ℝ (tangentSubspace M p)ᗮ = 1 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (tangentSubspace M p)
  rw [finrank_tangentSubspace_two hM hp, finrank_euclideanSpace_fin] at hsum; omega

private theorem orthogonal_eq_span_of_unit {M : Set Euc3}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc3) 2 2 M) {p : Euc3} (hp : p ∈ M)
    {u : Euc3} (hu_norm : ‖u‖ = 1) (hu_mem : u ∈ (tangentSubspace M p)ᗮ) :
    (tangentSubspace M p)ᗮ = Submodule.span ℝ {u} := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; exact zero_ne_one hu_norm
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [Submodule.span_singleton_le_iff_mem]; exact hu_mem
  · rw [finrank_span_singleton hu_ne, finrank_orthogonal_tangentSubspace_one hM hp]

private theorem tangentSubspace_eq_orthogonal_span_of_unit {M : Set Euc3}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc3) 2 2 M) {p : Euc3} (hp : p ∈ M)
    {u : Euc3} (hu_norm : ‖u‖ = 1) (hu_mem : u ∈ (tangentSubspace M p)ᗮ) :
    tangentSubspace M p = (Submodule.span ℝ {u})ᗮ := by
  rw [← orthogonal_eq_span_of_unit hM hp hu_norm hu_mem, Submodule.orthogonal_orthogonal]

private theorem eq_inner_smul_of_mem_orthogonal {M : Set Euc3}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc3) 2 2 M) {p : Euc3} (hp : p ∈ M)
    {u : Euc3} (hu_norm : ‖u‖ = 1) (hu_mem : u ∈ (tangentSubspace M p)ᗮ)
    {w : Euc3} (hw : w ∈ (tangentSubspace M p)ᗮ) : w = ⟪u, w⟫_ℝ • u := by
  rw [orthogonal_eq_span_of_unit hM hp hu_norm hu_mem, Submodule.mem_span_singleton] at hw
  obtain ⟨c, rfl⟩ := hw
  rw [inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]

private theorem unit_mem_orthogonal_eq_or_neg {M : Set Euc3}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc3) 2 2 M) {p : Euc3} (hp : p ∈ M)
    {u v : Euc3} (hu_norm : ‖u‖ = 1) (hu_mem : u ∈ (tangentSubspace M p)ᗮ)
    (hv_norm : ‖v‖ = 1) (hv_mem : v ∈ (tangentSubspace M p)ᗮ) : v = u ∨ v = -u := by
  have hv_eq := eq_inner_smul_of_mem_orthogonal hM hp hu_norm hu_mem hv_mem
  have hnorm : |⟪u, v⟫_ℝ| = 1 := by
    have h1 : ‖⟪u, v⟫_ℝ • u‖ = 1 := hv_eq ▸ hv_norm
    rwa [norm_smul, Real.norm_eq_abs, hu_norm, mul_one] at h1
  rcases (abs_eq (zero_le_one' ℝ)).mp hnorm with hc | hc
  · left; rw [hv_eq, hc, one_smul]
  · right; rw [hv_eq, hc, neg_one_smul]

private theorem exists_unit_mem_orthogonal {M : Set Euc3}
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc3) 2 2 M) {p : Euc3} (hp : p ∈ M) :
    ∃ u : Euc3, ‖u‖ = 1 ∧ u ∈ (tangentSubspace M p)ᗮ := by
  let b := (stdOrthonormalBasis ℝ (tangentSubspace M p)ᗮ).reindex
    (finCongr (finrank_orthogonal_tangentSubspace_one hM hp))
  exact ⟨(b 0 : Euc3), by rw [Submodule.norm_coe]; exact b.orthonormal.1 0, (b 0).2⟩

private theorem det_linearIsometryEquiv_eq_one_or_neg_one (L : Euc3 ≃ₗᵢ[ℝ] Euc3) :
    LinearMap.det L.toLinearMap = 1 ∨ LinearMap.det L.toLinearMap = -1 := by
  have hnorm : ‖LinearMap.det L.toLinearMap‖ = 1 := by
    rw [← LinearMap.normDet_eq_norm_det]; exact L.toLinearIsometry.normDet_eq_one
  exact (abs_eq (zero_le_one' ℝ)).mp (Real.norm_eq_abs _ ▸ hnorm)

private noncomputable def orthonormalBasisFin3 {M : Set Euc3} {p : Euc3}
    {e₀ e₁ u : Euc3} (he₀ : e₀ ∈ tangentSubspace M p) (he₁ : e₁ ∈ tangentSubspace M p)
    (hn₀ : ‖e₀‖ = 1) (hn₁ : ‖e₁‖ = 1) (h01 : ⟪e₀, e₁⟫_ℝ = 0)
    (hu_norm : ‖u‖ = 1) (hu_orth : u ∈ (tangentSubspace M p)ᗮ) :
    OrthonormalBasis (Fin 3) ℝ Euc3 := by
  have hon : Orthonormal ℝ ![e₀, e₁, u] := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, Fin.zero_eq_one_iff, Fin.reduceEq]
    · rw [real_inner_self_eq_norm_sq, hn₀, one_pow]
    · exact h01
    · exact (Submodule.mem_orthogonal _ _).mp hu_orth e₀ he₀
    · rw [real_inner_comm, h01]
    · rw [real_inner_self_eq_norm_sq, hn₁, one_pow]
    · exact (Submodule.mem_orthogonal _ _).mp hu_orth e₁ he₁
    · exact (Submodule.mem_orthogonal' _ _).mp hu_orth e₀ he₀
    · exact (Submodule.mem_orthogonal' _ _).mp hu_orth e₁ he₁
    · rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  refine OrthonormalBasis.mk hon (Eq.ge (Submodule.eq_of_le_of_finrank_eq le_top ?_))
  rw [finrank_span_eq_card hon.linearIndependent, finrank_top, finrank_euclideanSpace_fin,
    Fintype.card_fin]

private theorem det_flip_third_orthonormalBasis (b : OrthonormalBasis (Fin 3) ℝ Euc3)
    {L : Euc3 →ₗ[ℝ] Euc3} (h0 : L (b 0) = b 0) (h1 : L (b 1) = b 1) (h2 : L (b 2) = -(b 2)) :
    LinearMap.det L = -1 := by
  rw [← LinearMap.det_toMatrix b.toBasis]
  have hM : LinearMap.toMatrix b.toBasis b.toBasis L =
      Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0], ![0, 0, -1]] := by
    ext i j; rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    fin_cases j <;> fin_cases i <;>
      simp [h0, h1, h2, OrthonormalBasis.coe_toBasis, b.inner_eq_ite]
  rw [hM, Matrix.det_fin_three]; norm_num

private theorem tripleProd_eq_stdBasis_det (u v w : Euc3) :
    EuclideanSpace.tripleProd u v w =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![u, v, w] := by
  rw [EuclideanSpace.tripleProd_eq_det, Module.Basis.det_apply, ← Matrix.det_transpose]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]

private theorem tripleProd_map_linearMap (L : Euc3 →ₗ[ℝ] Euc3) (u v w : Euc3) :
    EuclideanSpace.tripleProd (L u) (L v) (L w) =
      LinearMap.det L * EuclideanSpace.tripleProd u v w := by
  let std := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [tripleProd_eq_stdBasis_det, tripleProd_eq_stdBasis_det, ← LinearMap.det_toMatrix std L,
    Module.Basis.det_apply, Module.Basis.det_apply, ← Matrix.det_mul]
  congr 1; ext i j; rw [Matrix.mul_apply, Module.Basis.toMatrix_apply]
  have hrepr : ![L u, L v, L w] j = L (![u, v, w] j) := by fin_cases j <;> rfl
  rw [hrepr, ← LinearMap.toMatrix_mulVec_repr std std L (![u, v, w] j)]
  simp [Matrix.mulVec, dotProduct, std, Module.Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]

private theorem cross_sub_right (x y z : Euc3) : x.cross (y - z) = x.cross y - x.cross z := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ z, EuclideanSpace.cross_add_right,
    EuclideanSpace.cross_smul_right, neg_one_smul, ← sub_eq_add_neg]

private theorem isBoundedBilinearMap_cross :
    IsBoundedBilinearMap ℝ (fun p : Euc3 × Euc3 ↦ p.1.cross p.2) where
  add_left x₁ x₂ y := EuclideanSpace.cross_add_left x₁ x₂ y
  smul_left c x y := EuclideanSpace.cross_smul_left c x y
  add_right x y₁ y₂ := EuclideanSpace.cross_add_right x y₁ y₂
  smul_right c x y := EuclideanSpace.cross_smul_right c x y
  bound := ⟨1, zero_lt_one, fun x y ↦ by
    have hsq : ‖x.cross y‖ ^ 2 ≤ (1 * ‖x‖ * ‖y‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_cross]; nlinarith [sq_nonneg ⟪x, y⟫_ℝ]
    exact le_of_sq_le_sq hsq (by positivity)⟩

private theorem contDiffOn_cross {r : WithTop ℕ∞} {s : Set ℝ} {f g : ℝ → Euc3}
    (hf : ContDiffOn ℝ r f s) (hg : ContDiffOn ℝ r g s) :
    ContDiffOn ℝ r (fun t ↦ (f t).cross (g t)) s :=
  isBoundedBilinearMap_cross.contDiff.comp_contDiffOn (hf.prodMk hg)

private theorem hasDerivWithinAt_cross {s : Set ℝ} {f g : ℝ → Euc3} {df dg : Euc3} {t : ℝ}
    (hf : HasDerivWithinAt f df s t) (hg : HasDerivWithinAt g dg s t) :
    HasDerivWithinAt (fun τ ↦ (f τ).cross (g τ)) (df.cross (g t) + (f t).cross dg) s t := by
  have hB : HasFDerivAt (fun p : Euc3 × Euc3 ↦ p.1.cross p.2)
      (isBoundedBilinearMap_cross.deriv (f t, g t)) ((fun τ ↦ (f τ, g τ)) t) :=
    isBoundedBilinearMap_cross.hasFDerivAt (f t, g t)
  exact (hB.comp_hasDerivWithinAt t (hf.prodMk hg)).congr_deriv
    (add_comm ((f t).cross dg) (df.cross (g t)))

private theorem affineIsometryEquiv_eq_linear_add (Φ : Euc3 ≃ᵃⁱ[ℝ] Euc3) (p x : Euc3) :
    Φ x = Φ.linearIsometryEquiv (x - p) + Φ p := by
  simpa [vsub_eq_sub, vadd_eq_add] using Φ.map_vadd p (x - p)

private theorem contDiff_affineIsometryEquiv (Φ : Euc3 ≃ᵃⁱ[ℝ] Euc3) :
    ContDiff ℝ (⊤ : ℕ∞ω) (Φ : Euc3 → Euc3) := by
  rw [show (Φ : Euc3 → Euc3) = fun x ↦ Φ.linearIsometryEquiv.toContinuousLinearMap x + Φ 0 from
    funext fun x ↦ by simpa using affineIsometryEquiv_eq_linear_add Φ 0 x]
  exact Φ.linearIsometryEquiv.toContinuousLinearMap.contDiff.add contDiff_const

private theorem hasFDerivAt_affineIsometryEquiv (Φ : Euc3 ≃ᵃⁱ[ℝ] Euc3) (x : Euc3) :
    HasFDerivAt (Φ : Euc3 → Euc3) Φ.linearIsometryEquiv.toContinuousLinearMap x := by
  rw [show (Φ : Euc3 → Euc3) = fun y ↦ Φ.linearIsometryEquiv.toContinuousLinearMap y + Φ 0 from
    funext fun y ↦ by simpa using affineIsometryEquiv_eq_linear_add Φ 0 y]
  simpa using Φ.linearIsometryEquiv.toContinuousLinearMap.hasFDerivAt.add_const (Φ 0)

end PrivateHelpers

/-! ### Unique positive ambient rolling isometries on $\mathbb{R}^3$ -/

section AmbientRollingEquiv

variable {M : Set (EuclideanSpace ℝ (Fin 3))} {I : Set ℝ}
  {γ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- For a 2-dimensional $C^2$ embedded submanifold $M \subset \mathbb{R}^3$, a $C^1$ curve
$\gamma$ mapping a nondegenerate interval $I \subset \mathbb{R}$ into $M$, and $s, t \in I$, there
exists a unique orientation-preserving ambient affine isometry equivalence
$\Phi : \mathbb{R}^3 \simeqᵃⁱ[\mathbb{R}] \mathbb{R}^3$ whose restriction to the affine tangent
plane $H_t$ coincides with `rollingTangentMap M I γ s t`. -/
theorem existsUnique_ambientRollingEquiv
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    ∃! Φ : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3),
      LinearMap.det Φ.linearIsometryEquiv.toLinearMap = 1 ∧
        ∀ x ∈ affineTangentSpace M γ t, Φ x = rollingTangentMap M I γ s t x := by
  let bT : OrthonormalBasis (Fin 2) ℝ (tangentSubspace M (γ t)) :=
    (stdOrthonormalBasis ℝ (tangentSubspace M (γ t))).reindex
      (finCongr (finrank_tangentSubspace_two hM (hγM ht)))
  obtain ⟨nt, hnt_norm, hnt_orth⟩ := exists_unit_mem_orthogonal hM (hγM ht)
  obtain ⟨ns, hns_norm, hns_orth⟩ := exists_unit_mem_orthogonal hM (hγM hs)
  let e0 : Euc3 := bT 0
  let e1 : Euc3 := bT 1
  let f0 : Euc3 := parallelTransportVec M I γ s t e0
  let f1 : Euc3 := parallelTransportVec M I γ s t e1
  have he0_n : ‖e0‖ = 1 := by rw [Submodule.norm_coe]; exact bT.orthonormal.1 0
  have he1_n : ‖e1‖ = 1 := by rw [Submodule.norm_coe]; exact bT.orthonormal.1 1
  have he01 : ⟪e0, e1⟫_ℝ = 0 := by rw [← Submodule.coe_inner]; exact bT.inner_eq_ite 0 1
  have hf0_m := parallelTransportVec_mem_tangentSubspace hM hI hIn hγ hγM ht hs e0
  have hf1_m := parallelTransportVec_mem_tangentSubspace hM hI hIn hγ hγM ht hs e1
  have hf0_n := (norm_parallelTransportVec_eq hM hI hIn hγ hγM ht hs (bT 0).2).trans he0_n
  have hf1_n := (norm_parallelTransportVec_eq hM hI hIn hγ hγM ht hs (bT 1).2).trans he1_n
  have hf01 := (inner_parallelTransportVec_eq hM hI hIn hγ hγM ht hs (bT 0).2 (bT 1).2).trans he01
  let Bu := orthonormalBasisFin3 (bT 0).2 (bT 1).2 he0_n he1_n he01 hnt_norm hnt_orth
  let Bv_pos := orthonormalBasisFin3 hf0_m hf1_m hf0_n hf1_n hf01 hns_norm hns_orth
  let Bv_neg := orthonormalBasisFin3 hf0_m hf1_m hf0_n hf1_n hf01
    (by simpa using hns_norm) (Submodule.neg_mem _ hns_orth)
  have hBu : Bu 0 = e0 ∧ Bu 1 = e1 ∧ Bu 2 = nt := by simp [Bu, orthonormalBasisFin3, e0, e1]
  have hBvp : Bv_pos 0 = f0 ∧ Bv_pos 1 = f1 ∧ Bv_pos 2 = ns := by
    simp [Bv_pos, orthonormalBasisFin3, f0, f1]
  have hBvn : Bv_neg 0 = f0 ∧ Bv_neg 1 = f1 ∧ Bv_neg 2 = -ns := by
    simp [Bv_neg, orthonormalBasisFin3, f0, f1]
  let L_pos : Euc3 ≃ₗᵢ[ℝ] Euc3 := Bu.equiv Bv_pos (Equiv.refl (Fin 3))
  have hexL : ∃ L : Euc3 ≃ₗᵢ[ℝ] Euc3,
      LinearMap.det L.toLinearMap = 1 ∧ L e0 = f0 ∧ L e1 = f1 := by
    rcases det_linearIsometryEquiv_eq_one_or_neg_one L_pos with hdet | hdet
    · exact ⟨L_pos, hdet, hBu.1 ▸ hBvp.1 ▸ Bu.equiv_apply_basis Bv_pos (Equiv.refl _) 0,
        hBu.2.1 ▸ hBvp.2.1 ▸ Bu.equiv_apply_basis Bv_pos (Equiv.refl _) 1⟩
    · let J : Euc3 ≃ₗᵢ[ℝ] Euc3 := Bv_pos.equiv Bv_neg (Equiv.refl (Fin 3))
      have hJ0 : J (Bv_pos 0) = Bv_pos 0 := by
        simpa [J, hBvp.1, hBvn.1] using Bv_pos.equiv_apply_basis Bv_neg (Equiv.refl _) 0
      have hJ1 : J (Bv_pos 1) = Bv_pos 1 := by
        simpa [J, hBvp.2.1, hBvn.2.1] using Bv_pos.equiv_apply_basis Bv_neg (Equiv.refl _) 1
      have hJ2 : J (Bv_pos 2) = -(Bv_pos 2) := by
        simpa [J, hBvp.2.2, hBvn.2.2] using Bv_pos.equiv_apply_basis Bv_neg (Equiv.refl _) 2
      have hdetJ := det_flip_third_orthonormalBasis Bv_pos hJ0 hJ1 hJ2
      refine ⟨L_pos.trans J, ?_, ?_, ?_⟩
      · change LinearMap.det (J.toLinearMap.comp L_pos.toLinearMap) = 1
        rw [LinearMap.det_comp, hdetJ, hdet]; ring
      · change J (L_pos e0) = f0
        rw [← hBu.1, Bu.equiv_apply_basis Bv_pos (Equiv.refl _) 0, Equiv.refl_apply, hJ0, hBvp.1]
      · change J (L_pos e1) = f1
        rw [← hBu.2.1, Bu.equiv_apply_basis Bv_pos (Equiv.refl _) 1, Equiv.refl_apply, hJ1,
          hBvp.2.1]
  obtain ⟨L, hL_det, hL0, hL1⟩ := hexL
  have hL_tan : ∀ w ∈ tangentSubspace M (γ t), L w = parallelTransportVec M I γ s t w := by
    intro w hw; let wT : tangentSubspace M (γ t) := ⟨w, hw⟩
    have hw_rep : w = (bT.repr wT 0) • e0 + (bT.repr wT 1) • e1 := by
      simpa [Fin.sum_univ_two, e0, e1] using
        congrArg (Subtype.val : tangentSubspace M (γ t) → Euc3) (bT.sum_repr wT).symm
    rw [hw_rep, map_add, map_smul, map_smul, hL0, hL1,
      parallelTransportVec_add hM hI hIn hγ hγM ht hs,
      parallelTransportVec_smul hM hI hIn hγ hγM ht hs,
      parallelTransportVec_smul hM hI hIn hγ hγM ht hs]
  let Φ₀ : Euc3 ≃ᵃⁱ[ℝ] Euc3 :=
    AffineIsometryEquiv.mk' (fun x ↦ L (x - γ t) + rollingTangentMap M I γ s t (γ t))
      L (γ t) (fun x ↦ by simp [vsub_eq_sub, vadd_eq_add])
  have hΦ₀_spec : LinearMap.det Φ₀.linearIsometryEquiv.toLinearMap = 1 ∧
      ∀ x ∈ affineTangentSpace M γ t, Φ₀ x = rollingTangentMap M I γ s t x := by
    refine ⟨by simpa [Φ₀] using hL_det, fun x hx ↦ ?_⟩
    change L (x - γ t) + rollingTangentMap M I γ s t (γ t) = rollingTangentMap M I γ s t x
    rw [hL_tan (x - γ t) (mem_affineTangentSpace_iff.mp hx), add_comm,
      ← rollingTangentMap_eq_add_parallelTransportVec hM hI hIn hγ hγM ht hs hx
        (self_mem_affineTangentSpace M γ t)]
  refine ⟨Φ₀, hΦ₀_spec, fun Ψ ⟨hΨ_det, hΨ_eq⟩ ↦ ?_⟩
  let LΨ : Euc3 ≃ₗᵢ[ℝ] Euc3 := Ψ.linearIsometryEquiv
  have hΨ_base := hΨ_eq (γ t) (self_mem_affineTangentSpace M γ t)
  have hLΨ_tan : ∀ w ∈ tangentSubspace M (γ t), LΨ w = L w := fun w hw ↦ by
    have hmem := add_mem_affineTangentSpace (self_mem_affineTangentSpace M γ t) hw
    have h1 := affineIsometryEquiv_eq_linear_add Ψ (γ t) (γ t + w)
    rw [add_sub_cancel_left, hΨ_eq (γ t + w) hmem, hΨ_base,
      rollingTangentMap_eq_add_parallelTransportVec hM hI hIn hγ hγM ht hs hmem
        (self_mem_affineTangentSpace M γ t), add_sub_cancel_left, ← hL_tan w hw] at h1
    exact add_right_cancel (by rw [← h1, add_comm])
  let K : Euc3 ≃ₗᵢ[ℝ] Euc3 := LΨ.trans L.symm
  have hK_tan : ∀ w ∈ tangentSubspace M (γ t), K w = w := fun w hw ↦ by
    change L.symm (LΨ w) = w; rw [hLΨ_tan w hw, L.symm_apply_apply]
  have hK0 : K (Bu 0) = Bu 0 := hBu.1.symm ▸ hK_tan e0 (bT 0).2
  have hK1 : K (Bu 1) = Bu 1 := hBu.2.1.symm ▸ hK_tan e1 (bT 1).2
  have hK_det : LinearMap.det K.toLinearMap = 1 := by
    have hid : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ L.symm_apply_apply v
    have hcomp : LinearMap.det (L.symm.toLinearMap.comp L.toLinearMap) = 1 := by
      rw [hid, LinearMap.det_id]
    rw [LinearMap.det_comp, hL_det, mul_one] at hcomp
    change LinearMap.det (L.symm.toLinearMap.comp LΨ.toLinearMap) = 1
    rw [LinearMap.det_comp, hcomp, hΨ_det, mul_one]
  have hK_nt_orth : K nt ∈ (tangentSubspace M (γ t))ᗮ :=
    (Submodule.mem_orthogonal' _ _).mpr fun w hw ↦ by
      rw [← hK_tan w hw, K.inner_map_map]; exact (Submodule.mem_orthogonal' _ _).mp hnt_orth w hw
  have hK2 : K (Bu 2) = Bu 2 := by
    rw [hBu.2.2]
    rcases unit_mem_orthogonal_eq_or_neg hM (hγM ht) hnt_norm hnt_orth
        (by rw [K.norm_map, hnt_norm]) hK_nt_orth with hpos | hneg
    · exact hpos
    · exfalso
      linarith [det_flip_third_orthonormalBasis Bu hK0 hK1 (by rw [hBu.2.2]; exact hneg)]
  have hK_id : ∀ v : Euc3, K v = v := fun v ↦ by
    rw [← Bu.sum_repr v, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]; fin_cases i <;> simp [hK0, hK1, hK2]
  have hLΨ_eq : ∀ v : Euc3, LΨ v = L v := fun v ↦ by simpa [K] using congrArg L (hK_id v)
  refine AffineIsometryEquiv.ext fun x ↦ ?_
  rw [affineIsometryEquiv_eq_linear_add Ψ (γ t) x, hLΨ_eq (x - γ t), hΨ_base]; rfl

/-- The unique orientation-preserving ambient affine isometry equivalence extending
`rollingTangentMap M I γ s t` from $H_t$ to $\mathbb{R}^3$, defaulting to `refl` off domain. -/
noncomputable def ambientRollingEquiv (M : Set (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) := by
  classical
  exact if h : ∃ Φ : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3),
      LinearMap.det Φ.linearIsometryEquiv.toLinearMap = 1 ∧
        ∀ x ∈ affineTangentSpace M γ t, Φ x = rollingTangentMap M I γ s t x
    then Classical.choose h else AffineIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))

/-- Defining specification of `ambientRollingEquiv` on $H_t$ with determinant $1$. -/
theorem ambientRollingEquiv_spec
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    LinearMap.det (ambientRollingEquiv M I γ s t).linearIsometryEquiv.toLinearMap = 1 ∧
      ∀ x ∈ affineTangentSpace M γ t,
        ambientRollingEquiv M I γ s t x = rollingTangentMap M I γ s t x := by
  classical
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_ambientRollingEquiv hM hI hIn hγ hγM hs ht
  have hex : ∃ Ψ : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3),
      LinearMap.det Ψ.linearIsometryEquiv.toLinearMap = 1 ∧
        ∀ x ∈ affineTangentSpace M γ t, Ψ x = rollingTangentMap M I γ s t x := ⟨Φ, hΦ⟩
  have heq : ambientRollingEquiv M I γ s t = Classical.choose hex := by
    unfold ambientRollingEquiv; simp only [hex, ↓reduceDIte]
  exact heq ▸ Classical.choose_spec hex

/-- The linear part of `ambientRollingEquiv M I γ s t` has determinant $1$. -/
theorem ambientRollingEquiv_det
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    LinearMap.det (ambientRollingEquiv M I γ s t).linearIsometryEquiv.toLinearMap = 1 :=
  (ambientRollingEquiv_spec hM hI hIn hγ hγM hs ht).1

/-- On $H_t$, `ambientRollingEquiv M I γ s t` evaluates to `rollingTangentMap M I γ s t`. -/
theorem ambientRollingEquiv_apply_of_mem
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ affineTangentSpace M γ t) :
    ambientRollingEquiv M I γ s t x = rollingTangentMap M I γ s t x :=
  (ambientRollingEquiv_spec hM hI hIn hγ hγM hs ht).2 x hx

/-- On $T_{\gamma(t)} M$, the linear part of `ambientRollingEquiv M I γ s t` coincides with
`parallelTransportVec M I γ s t`. -/
theorem linearIsometryEquiv_ambientRollingEquiv_of_mem
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ tangentSubspace M (γ t)) :
    (ambientRollingEquiv M I γ s t).linearIsometryEquiv v =
      parallelTransportVec M I γ s t v := by
  have hmem := add_mem_affineTangentSpace (self_mem_affineTangentSpace M γ t) hv
  have h1 := affineIsometryEquiv_eq_linear_add (ambientRollingEquiv M I γ s t) (γ t) (γ t + v)
  rw [add_sub_cancel_left, ambientRollingEquiv_apply_of_mem hM hI hIn hγ hγM hs ht hmem,
    ambientRollingEquiv_apply_of_mem hM hI hIn hγ hγM hs ht
      (self_mem_affineTangentSpace M γ t)] at h1
  rw [parallelTransportVec_of_mem hv, h1, add_sub_cancel_right]

/-- Uniqueness characterization of `ambientRollingEquiv`. -/
theorem ambientRollingEquiv_eq
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    {Φ : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hdet : LinearMap.det Φ.linearIsometryEquiv.toLinearMap = 1)
    (heq : ∀ x ∈ affineTangentSpace M γ t, Φ x = rollingTangentMap M I γ s t x) :
    Φ = ambientRollingEquiv M I γ s t := by
  obtain ⟨Ψ, -, huniq⟩ := existsUnique_ambientRollingEquiv hM hI hIn hγ hγM hs ht
  exact (huniq Φ ⟨hdet, heq⟩).trans
    (huniq (ambientRollingEquiv M I γ s t) (ambientRollingEquiv_spec hM hI hIn hγ hγM hs ht)).symm

/-- At $t = s \in I$, `ambientRollingEquiv M I γ s s` is the identity equivalence. -/
theorem ambientRollingEquiv_self
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s : ℝ} (hs : s ∈ I) :
    ambientRollingEquiv M I γ s s = AffineIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
  symm; refine ambientRollingEquiv_eq hM hI hIn hγ hγM hs hs ?_ fun x _ ↦ by simp
  have hid : (AffineIsometryEquiv.refl ℝ Euc3).linearIsometryEquiv.toLinearMap = LinearMap.id :=
    LinearMap.ext fun _ ↦ rfl
  rw [hid, LinearMap.det_id]

/-- Groupoid composition law $\widetilde{\mathrm{RTS}}(s, t) \circ
\widetilde{\mathrm{RTS}}(t, u) = \widetilde{\mathrm{RTS}}(s, u)$ across $s, t, u \in I$. -/
theorem ambientRollingEquiv_trans
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s t u : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hu : u ∈ I) :
    (ambientRollingEquiv M I γ t u).trans (ambientRollingEquiv M I γ s t) =
      ambientRollingEquiv M I γ s u := by
  let Φ₁ := ambientRollingEquiv M I γ t u
  let Φ₂ := ambientRollingEquiv M I γ s t
  refine ambientRollingEquiv_eq hM hI hIn hγ hγM hs hu ?_ fun x hx ↦ ?_
  · have hlin : (Φ₁.trans Φ₂).linearIsometryEquiv.toLinearMap =
        Φ₂.linearIsometryEquiv.toLinearMap.comp Φ₁.linearIsometryEquiv.toLinearMap :=
      LinearMap.ext fun _ ↦ rfl
    rw [hlin, LinearMap.det_comp, ambientRollingEquiv_det hM hI hIn hγ hγM hs ht,
      ambientRollingEquiv_det hM hI hIn hγ hγM ht hu, mul_one]
  · change Φ₂ (Φ₁ x) = rollingTangentMap M I γ s u x
    rw [ambientRollingEquiv_apply_of_mem hM hI hIn hγ hγM ht hu hx,
      ambientRollingEquiv_apply_of_mem hM hI hIn hγ hγM hs ht
        (rollingTangentMap_mem_affineTangentSpace hM hI hIn hγ hγM hu ht hx),
      rollingTangentMap_comp hM hI hIn hγ hγM hs ht hu hx]

/-- Inverting `ambientRollingEquiv M I γ s t` swaps its target and source parameters. -/
theorem ambientRollingEquiv_symm
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    (ambientRollingEquiv M I γ s t).symm = ambientRollingEquiv M I γ t s := by
  have hcomp := (ambientRollingEquiv_trans hM hI hIn hγ hγM hs ht hs).trans
    (ambientRollingEquiv_self hM hI hIn hγ hγM hs)
  exact AffineIsometryEquiv.ext fun x ↦
    (ambientRollingEquiv M I γ s t).symm_apply_eq.mpr (DFunLike.congr_fun hcomp x).symm

end AmbientRollingEquiv

/-! ### Rolling surfaces $M_t = \widetilde{\mathrm{RTS}}(s, t)(M)$ in $\mathbb{R}^3$ -/

section RollingSurface

variable {M : Set (EuclideanSpace ℝ (Fin 3))} {I : Set ℝ}
  {γ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The rolling surface $M_t = \widetilde{\mathrm{RTS}}(s, t)(M) \subset \mathbb{R}^3$ obtained by
transporting $M$ via `ambientRollingEquiv M I γ s t`. -/
noncomputable def rollingSurface (M : Set (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ambientRollingEquiv M I γ s t '' M

/-- Definitional image formula for `rollingSurface`. -/
theorem rollingSurface_def (M : Set (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    rollingSurface M I γ s t = ambientRollingEquiv M I γ s t '' M := by
  rfl

private theorem isEmbeddedSubmanifold_image_affineIsometryEquiv {r : ℕ∞ω} {d : ℕ}
    (Φ : Euc3 ≃ᵃⁱ[ℝ] Euc3) (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc3) r d M) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc3) r d (Φ '' M) := by
  rw [Manifold.isEmbeddedSubmanifold_iff] at hM ⊢
  refine ⟨hM.1, fun y ⟨y₀, hy₀M, hyeq⟩ ↦ ?_⟩
  subst hyeq
  obtain ⟨e, hy₀src, hslice, he_mdiff, hesymm_mdiff⟩ := hM.2 y₀ hy₀M
  refine ⟨Φ.symm.toHomeomorph.transOpenPartialHomeomorph e, ?_, ?_, ?_, ?_⟩
  · change Φ.symm (Φ y₀) ∈ e.source; rwa [Φ.symm_apply_apply]
  · intro z hz
    change z ∈ Φ '' M ↔ (e (Φ.symm z)).2 = 0
    rw [← hslice (Φ.symm z) hz]
    exact ⟨by rintro ⟨w, hw, rfl⟩; rwa [Φ.symm_apply_apply],
      fun h ↦ ⟨Φ.symm z, h, Φ.apply_symm_apply z⟩⟩
  · rw [contMDiffOn_iff_contDiffOn] at he_mdiff ⊢
    exact he_mdiff.comp ((contDiff_affineIsometryEquiv Φ.symm).of_le le_top).contDiffOn
      fun _ hz ↦ hz
  · rw [contMDiffOn_iff_contDiffOn] at hesymm_mdiff ⊢
    exact ((contDiff_affineIsometryEquiv Φ).of_le le_top).comp_contDiffOn hesymm_mdiff

private theorem tangentSubspace_image_affineIsometryEquiv (Φ : Euc3 ≃ᵃⁱ[ℝ] Euc3) (p : Euc3) :
    tangentSubspace (Φ '' M) (Φ p) =
      Submodule.map Φ.linearIsometryEquiv.toLinearMap (tangentSubspace M p) := by
  let L : Euc3 →L[ℝ] Euc3 := Φ.linearIsometryEquiv.toContinuousLinearMap
  let Lsymm : Euc3 →L[ℝ] Euc3 := Φ.symm.linearIsometryEquiv.toContinuousLinearMap
  have hcone : tangentConeAt ℝ (Φ '' M) (Φ p) = L '' tangentConeAt ℝ M p := by
    apply Subset.antisymm
    · intro w hw
      have hw' :=
        (hasFDerivAt_affineIsometryEquiv Φ.symm (Φ p)).hasFDerivWithinAt.mapsTo_tangent_cone hw
      have himg : Φ.symm '' (Φ '' M) = M := by ext z; simp [Φ.symm_apply_eq]
      rw [himg, Φ.symm_apply_apply] at hw'
      refine ⟨Lsymm w, hw', ?_⟩
      have h1 := affineIsometryEquiv_eq_linear_add Φ (Φ.symm (Φ p)) (Φ.symm (Φ p + w))
      have h2 := affineIsometryEquiv_eq_linear_add Φ.symm (Φ p) (Φ p + w)
      rw [add_sub_cancel_left] at h2
      rw [Φ.apply_symm_apply, Φ.apply_symm_apply, h2, add_sub_cancel_right] at h1
      exact (add_left_cancel (by simpa [L, Lsymm, add_comm] using h1)).symm
    · rintro _ ⟨v, hv, rfl⟩
      exact (hasFDerivAt_affineIsometryEquiv Φ p).hasFDerivWithinAt.mapsTo_tangent_cone hv
  rw [tangentSubspace_eq_span_tangentConeAt, tangentSubspace_eq_span_tangentConeAt, hcone,
    Submodule.map_span]
  rfl

/-- Every rolling surface $M_t = \widetilde{\mathrm{RTS}}(s, t)(M)$ of a 2-dimensional $C^2$
embedded submanifold $M \subset \mathbb{R}^3$ is a 2-dimensional $C^2$ embedded submanifold of
$\mathbb{R}^3$. -/
theorem isEmbeddedSubmanifold_rollingSurface
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M) (s t : ℝ) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2
      (rollingSurface M I γ s t) :=
  isEmbeddedSubmanifold_image_affineIsometryEquiv (ambientRollingEquiv M I γ s t) hM

/-- For $s, t \in I$, the trace point $(\mathcal{T}_s \gamma)(t)$ lies simultaneously on the
rolling surface $M_t$ and in the fixed affine tangent plane $H_s$. -/
theorem traceCurve_mem_rollingSurface
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    traceCurve M I γ s t ∈
      rollingSurface M I γ s t ∩
        (affineTangentSpace M γ s : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨?_, traceCurve_mem_affineTangentSpace hM hI hIn hγ hγM hs ht⟩
  rw [rollingSurface_def, traceCurve_def,
    ← ambientRollingEquiv_apply_of_mem hM hI hIn hγ hγM hs ht
      (self_mem_affineTangentSpace M γ t)]
  exact Set.mem_image_of_mem _ (hγM ht)

/-- At the trace point $(\mathcal{T}_s \gamma)(t)$, the affine tangent plane to the rolling
surface $M_t$ equals the fixed affine tangent plane $H_s$. -/
theorem affineTangentSpace_rollingSurface_at_traceCurve
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    AffineSubspace.mk' (traceCurve M I γ s t)
        (tangentSubspace (rollingSurface M I γ s t) (traceCurve M I γ s t)) =
      affineTangentSpace M γ s := by
  let p := traceCurve M I γ s t
  have hp_eq : p = ambientRollingEquiv M I γ s t (γ t) := by
    dsimp only [p]
    rw [traceCurve_def, ambientRollingEquiv_apply_of_mem hM hI hIn hγ hγM hs ht
      (self_mem_affineTangentSpace M γ t)]
  have htan : tangentSubspace (rollingSurface M I γ s t) p = tangentSubspace M (γ s) := by
    rw [rollingSurface_def, hp_eq, tangentSubspace_image_affineIsometryEquiv]
    ext w; rw [Submodule.mem_map]; constructor
    · rintro ⟨v, hv, rfl⟩
      change (ambientRollingEquiv M I γ s t).linearIsometryEquiv v ∈ tangentSubspace M (γ s)
      rw [linearIsometryEquiv_ambientRollingEquiv_of_mem hM hI hIn hγ hγM hs ht hv]
      exact parallelTransportVec_mem_tangentSubspace hM hI hIn hγ hγM ht hs v
    · intro hw
      refine ⟨parallelTransportVec M I γ t s w,
        parallelTransportVec_mem_tangentSubspace hM hI hIn hγ hγM hs ht w, ?_⟩
      change (ambientRollingEquiv M I γ s t).linearIsometryEquiv
          (parallelTransportVec M I γ t s w) = w
      rw [linearIsometryEquiv_ambientRollingEquiv_of_mem hM hI hIn hγ hγM hs ht
          (parallelTransportVec_mem_tangentSubspace hM hI hIn hγ hγM hs ht w),
        parallelTransportVec_symm_apply hM hI hIn hγ hγM hs ht hw]
  refine (AffineSubspace.eq_iff_direction_eq_of_mem
    (AffineSubspace.self_mem_mk' p _)
    (traceCurve_mem_affineTangentSpace hM hI hIn hγ hγM hs ht)).mpr ?_
  rw [AffineSubspace.direction_mk', direction_affineTangentSpace, htan]

end RollingSurface

/-! ### Global $C^1$ unit normal vector fields along curves on surfaces in $\mathbb{R}^3$ -/

section UnitNormalAlong

variable {M : Set (EuclideanSpace ℝ (Fin 3))} {I : Set ℝ}
  {γ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A map $\mathbf{n} : \mathbb{R} \to \mathbb{R}^3$ is a unit normal vector field along $\gamma$
on $I$ relative to $M \subset \mathbb{R}^3$ if $\|\mathbf{n}(t)\| = 1$ and
$\mathbf{n}(t) \in (T_{\gamma(t)} M)^\perp$ for all $t \in I$. -/
def IsUnitNormalAlong (M : Set (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (γ n : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t ∈ I, ‖n t‖ = 1 ∧ n t ∈ (tangentSubspace M (γ t))ᗮ

/-- Definitional unfolding of `IsUnitNormalAlong`. -/
theorem isUnitNormalAlong_def (M : Set (EuclideanSpace ℝ (Fin 3))) (I : Set ℝ)
    (γ n : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsUnitNormalAlong M I γ n ↔
      ∀ t ∈ I, ‖n t‖ = 1 ∧ n t ∈ (tangentSubspace M (γ t))ᗮ := by
  rfl

private theorem IsUnitNormalAlong.neg {n : ℝ → Euc3} (hn : IsUnitNormalAlong M I γ n) :
    IsUnitNormalAlong M I γ (fun t ↦ -n t) := by
  rw [isUnitNormalAlong_def] at hn ⊢
  exact fun t ht ↦ ⟨by rw [norm_neg, (hn t ht).1], Submodule.neg_mem _ (hn t ht).2⟩

/-- Global sign dichotomy for continuous unit normal fields: on any order-connected set
$I \subset \mathbb{R}$, any two continuous unit normal vector fields along $\gamma$ either agree
everywhere on $I$ or are negatives of one another everywhere on $I$. -/
theorem eq_or_eq_neg_of_continuousOn_unitNormalAlong
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M)
    (hI : I.OrdConnected) (hγM : Set.MapsTo γ I M)
    {n₁ n₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hn₁ : IsUnitNormalAlong M I γ n₁) (hn₂ : IsUnitNormalAlong M I γ n₂)
    (hc₁ : ContinuousOn n₁ I) (hc₂ : ContinuousOn n₂ I) :
    (∀ t ∈ I, n₂ t = n₁ t) ∨ (∀ t ∈ I, n₂ t = -n₁ t) := by
  rw [isUnitNormalAlong_def] at hn₁ hn₂
  by_cases hne : I.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    have hpt : ∀ t ∈ I, n₂ t = n₁ t ∨ n₂ t = -n₁ t := fun t ht ↦
      unit_mem_orthogonal_eq_or_neg hM (hγM ht) (hn₁ t ht).1 (hn₁ t ht).2
        (hn₂ t ht).1 (hn₂ t ht).2
    let f : ℝ → ℝ := fun t ↦ ⟪n₁ t, n₂ t⟫_ℝ
    have hf_cont : ContinuousOn f I := hc₁.inner hc₂
    have hf_pos : ∀ t ∈ I, n₂ t = n₁ t → f t = 1 := fun t ht h ↦ by
      dsimp [f]; rw [h, real_inner_self_eq_norm_sq, (hn₁ t ht).1, one_pow]
    have hf_neg : ∀ t ∈ I, n₂ t = -n₁ t → f t = -1 := fun t ht h ↦ by
      dsimp [f]; rw [h, inner_neg_right, real_inner_self_eq_norm_sq, (hn₁ t ht).1, one_pow]
    have hno_jump : ∀ a ∈ I, ∀ b ∈ I, f a = 1 → f b = -1 → False := fun a ha b hb hfa hfb ↦ by
      have hsub : Set.uIcc a b ⊆ I := hI.uIcc_subset ha hb
      have h0 : (0 : ℝ) ∈ Set.uIcc (f a) (f b) := by
        rw [hfa, hfb, Set.uIcc_of_ge (by norm_num)]; exact ⟨by norm_num, by norm_num⟩
      obtain ⟨c, hc_mem, hfc⟩ := intermediate_value_uIcc (hf_cont.mono hsub) h0
      rcases hpt c (hsub hc_mem) with hc_p | hc_n
      · linarith [hf_pos c (hsub hc_mem) hc_p]
      · linarith [hf_neg c (hsub hc_mem) hc_n]
    rcases hpt s₀ hs₀ with hs_pos | hs_neg
    · exact Or.inl fun t ht ↦ (hpt t ht).resolve_right fun hn ↦
        hno_jump s₀ hs₀ t ht (hf_pos s₀ hs₀ hs_pos) (hf_neg t ht hn)
    · exact Or.inr fun t ht ↦ (hpt t ht).resolve_left fun hp ↦
        hno_jump t ht s₀ hs₀ (hf_pos t ht hp) (hf_neg s₀ hs₀ hs_neg)
  · exact Or.inl fun t ht ↦ False.elim (hne ⟨t, ht⟩)

private theorem eqOn_of_unitNormalAlong_eq_at
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc3) 2 2 M)
    (hI : I.OrdConnected) (hγM : Set.MapsTo γ I M)
    {n₁ n₂ : ℝ → Euc3} (hn₁ : IsUnitNormalAlong M I γ n₁) (hn₂ : IsUnitNormalAlong M I γ n₂)
    (hc₁ : ContinuousOn n₁ I) (hc₂ : ContinuousOn n₂ I)
    {r : ℝ} (hr : r ∈ I) (heq : n₂ r = n₁ r) :
    EqOn n₂ n₁ I := by
  rcases eq_or_eq_neg_of_continuousOn_unitNormalAlong hM hI hγM hn₁ hn₂ hc₁ hc₂ with h | h
  · exact h
  · exfalso
    have h0 : (2 : ℝ) • n₁ r = 0 :=
      (two_smul ℝ (n₁ r)).trans (add_eq_zero_iff_eq_neg.mpr (heq.symm.trans (h r hr)))
    have hnorm := congrArg norm h0
    rw [norm_smul, Real.norm_ofNat, ((isUnitNormalAlong_def _ _ _ _).mp hn₁ r hr).1,
      mul_one, norm_zero] at hnorm
    norm_num at hnorm

private theorem exists_parallelCross_unitNormalAlong
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc3) 2 2 M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s : ℝ} (hs : s ∈ I) :
    ∃ (e₀ e₁ : Euc3), e₀ ∈ tangentSubspace M (γ s) ∧ e₁ ∈ tangentSubspace M (γ s) ∧
      ContDiffOn ℝ 1
        (fun τ ↦ (parallelTransportVec M I γ τ s e₀).cross
          (parallelTransportVec M I γ τ s e₁)) I ∧
      IsUnitNormalAlong M I γ
        (fun τ ↦ (parallelTransportVec M I γ τ s e₀).cross
          (parallelTransportVec M I γ τ s e₁)) := by
  let bS : OrthonormalBasis (Fin 2) ℝ (tangentSubspace M (γ s)) :=
    (stdOrthonormalBasis ℝ (tangentSubspace M (γ s))).reindex
      (finCongr (finrank_tangentSubspace_two hM (hγM hs)))
  let e₀ : Euc3 := bS 0
  let e₁ : Euc3 := bS 1
  let f₀ : ℝ → Euc3 := fun τ ↦ parallelTransportVec M I γ τ s e₀
  let f₁ : ℝ → Euc3 := fun τ ↦ parallelTransportVec M I γ τ s e₁
  have hw_cd : ContDiffOn ℝ 1 (fun τ ↦ (f₀ τ).cross (f₁ τ)) I :=
    contDiffOn_cross (contDiffOn_parallelTransportVec hM hI hIn hγ hγM hs e₀)
      (contDiffOn_parallelTransportVec hM hI hIn hγ hγM hs e₁)
  refine ⟨e₀, e₁, (bS 0).2, (bS 1).2, hw_cd, (isUnitNormalAlong_def _ _ _ _).mpr fun τ hτ ↦ ?_⟩
  have hf₀_m := parallelTransportVec_mem_tangentSubspace hM hI hIn hγ hγM hs hτ e₀
  have hf₁_m := parallelTransportVec_mem_tangentSubspace hM hI hIn hγ hγM hs hτ e₁
  have hf₀_n : ‖f₀ τ‖ = 1 := by
    rw [norm_parallelTransportVec_eq hM hI hIn hγ hγM hs hτ (bS 0).2, Submodule.norm_coe]
    exact bS.orthonormal.1 0
  have hf₁_n : ‖f₁ τ‖ = 1 := by
    rw [norm_parallelTransportVec_eq hM hI hIn hγ hγM hs hτ (bS 1).2, Submodule.norm_coe]
    exact bS.orthonormal.1 1
  have hf₀₁ : ⟪f₀ τ, f₁ τ⟫_ℝ = 0 := by
    rw [inner_parallelTransportVec_eq hM hI hIn hγ hγM hs hτ (bS 0).2 (bS 1).2,
      ← Submodule.coe_inner]
    exact bS.inner_eq_ite 0 1
  have hw_n : ‖(f₀ τ).cross (f₁ τ)‖ = 1 := by
    have hsq : ‖(f₀ τ).cross (f₁ τ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_cross, hf₀_n, hf₁_n, hf₀₁]; ring
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg ((f₀ τ).cross (f₁ τ))])
  have horth_f : Orthonormal ℝ ![f₀ τ, f₁ τ] := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hf₀_n, hf₁_n, hf₀₁, real_inner_comm (f₀ τ) (f₁ τ)]
  have hspan_f : Submodule.span ℝ (Set.range ![f₀ τ, f₁ τ]) = tangentSubspace M (γ τ) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
    · rw [finrank_span_eq_card horth_f.linearIndependent, Fintype.card_fin,
        finrank_tangentSubspace_two hM (hγM hτ)]
  refine ⟨hw_n, ?_⟩
  rw [← hspan_f, Submodule.mem_orthogonal]
  intro v hv
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hv
  rintro _ ⟨i, rfl⟩; fin_cases i
  · exact EuclideanSpace.inner_self_cross (f₀ τ) (f₁ τ)
  · exact EuclideanSpace.inner_cross_self (f₀ τ) (f₁ τ)

/-- Global existence of a $C^1$ unit normal vector field along a $C^1$ curve $\gamma$ on any
nondegenerate interval $I \subset \mathbb{R}$ mapping into a 2-dimensional $C^2$ embedded
submanifold $M \subset \mathbb{R}^3$. -/
theorem exists_contDiffOn_unitNormalAlong
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) :
    ∃ n : ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiffOn ℝ 1 n I ∧ IsUnitNormalAlong M I γ n := by
  obtain ⟨s, hs⟩ := hIn.nonempty
  obtain ⟨e₀, e₁, -, -, hw_cd, hw_unit⟩ :=
    exists_parallelCross_unitNormalAlong hM hI hIn hγ hγM hs
  exact ⟨_, hw_cd, hw_unit⟩

end UnitNormalAlong

/-! ### Developable ruled surface along a curve -/

section DevelopableRuledSurface

variable {M : Set (EuclideanSpace ℝ (Fin 3))} {I : Set ℝ}
  {γ n : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Parametric description $(t, u) \mapsto \gamma(t) + u \bigl(\mathbf{n}(t) \times
\mathbf{n}'(t)\bigr)$ of the developable ruled surface enveloping the affine tangent planes $H_t$
along $\gamma$. -/
noncomputable def ruledSurfaceParam (I : Set ℝ) (γ n : ℝ → EuclideanSpace ℝ (Fin 3))
    (t u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  γ t + u • (n t).cross (derivWithin n I t)

/-- Definitional formula for `ruledSurfaceParam`. -/
theorem ruledSurfaceParam_def (I : Set ℝ) (γ n : ℝ → EuclideanSpace ℝ (Fin 3)) (t u : ℝ) :
    ruledSurfaceParam I γ n t u = γ t + u • (n t).cross (derivWithin n I t) := by
  rfl

/-- At ruling coordinate $u = 0$, `ruledSurfaceParam` traces the base curve $\gamma$. -/
@[simp]
theorem ruledSurfaceParam_zero (I : Set ℝ) (γ n : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ruledSurfaceParam I γ n t 0 = γ t := by
  rw [ruledSurfaceParam_def, zero_smul, add_zero]

private theorem cross_unitNormal_mem_tangentSubspace
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc3) 2 2 M)
    (hγM : Set.MapsTo γ I M) (hn : IsUnitNormalAlong M I γ n)
    {t : ℝ} (ht : t ∈ I) (v : Euc3) :
    (n t).cross v ∈ tangentSubspace M (γ t) := by
  obtain ⟨hn_norm, hn_orth⟩ := (isUnitNormalAlong_def _ _ _ _).mp hn t ht
  rw [tangentSubspace_eq_orthogonal_span_of_unit hM (hγM ht) hn_norm hn_orth,
    Submodule.mem_orthogonal_singleton_iff_inner_right]
  exact EuclideanSpace.inner_self_cross (n t) v

/-- Every ruling line $u \mapsto R(t, u)$ ($t \in I$) of `ruledSurfaceParam` lies inside the
affine tangent plane $H_t$. -/
theorem ruledSurfaceParam_mem_affineTangentSpace
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M)
    (hγM : Set.MapsTo γ I M) (hn : IsUnitNormalAlong M I γ n)
    {t : ℝ} (ht : t ∈ I) (u : ℝ) :
    ruledSurfaceParam I γ n t u ∈ affineTangentSpace M γ t := by
  rw [ruledSurfaceParam_def]
  exact add_mem_affineTangentSpace (self_mem_affineTangentSpace M γ t)
    (Submodule.smul_mem _ u (cross_unitNormal_mem_tangentSubspace hM hγM hn ht _))

/-- Partial derivative of `ruledSurfaceParam` in the ruling parameter $u$. -/
theorem deriv_ruledSurfaceParam_right (I : Set ℝ) (γ n : ℝ → EuclideanSpace ℝ (Fin 3))
    (t u : ℝ) :
    deriv (fun v ↦ ruledSurfaceParam I γ n t v) u = (n t).cross (derivWithin n I t) := by
  have hd : HasDerivAt (fun v ↦ γ t + v • (n t).cross (derivWithin n I t))
      ((n t).cross (derivWithin n I t)) u := by
    simpa using ((hasDerivAt_id u).smul_const ((n t).cross (derivWithin n I t))).const_add (γ t)
  exact hd.deriv

/-- Partial derivative of `ruledSurfaceParam` in the base parameter $t$ for a $C^1$ curve $\gamma$
and $C^2$ normal field $\mathbf{n}$ on a nondegenerate interval $I$. -/
theorem derivWithin_ruledSurfaceParam_left
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hn_cd : ContDiffOn ℝ 2 n I) {t : ℝ} (ht : t ∈ I) (u : ℝ) :
    derivWithin (fun τ ↦ ruledSurfaceParam I γ n τ u) I t =
      derivWithin γ I t + u • (n t).cross (derivWithin (derivWithin n I) I t) := by
  have huI : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial hI hIn
  have hdn_cd : ContDiffOn ℝ 1 (derivWithin n I) I :=
    hn_cd.derivWithin huI (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)
  have hdn := ((hn_cd.of_le one_le_two).differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hddn := (hdn_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hdcross := hasDerivWithinAt_cross hdn hddn
  rw [EuclideanSpace.cross_self, zero_add] at hdcross
  exact (((hγ.differentiableOn one_ne_zero t ht).hasDerivWithinAt).add
    (hdcross.const_smul u)).derivWithin (huI t ht)

/-- Both partial derivatives $\partial_t R(t, u)$ and $\partial_u R(t, u)$ of the ruled surface
belong to $T_{\gamma(t)} M$ for every $u \in \mathbb{R}$. -/
theorem deriv_ruledSurfaceParam_mem_tangentSubspace
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) (hn_cd : ContDiffOn ℝ 2 n I)
    (hn : IsUnitNormalAlong M I γ n) {t : ℝ} (ht : t ∈ I) (u : ℝ) :
    derivWithin (fun τ ↦ ruledSurfaceParam I γ n τ u) I t ∈ tangentSubspace M (γ t) ∧
      deriv (fun v ↦ ruledSurfaceParam I γ n t v) u ∈ tangentSubspace M (γ t) := by
  refine ⟨?_, ?_⟩
  · rw [derivWithin_ruledSurfaceParam_left hI hIn hγ hn_cd ht u]
    exact Submodule.add_mem _
      (derivWithin_mem_tangentSubspace hγM (hγ.differentiableOn one_ne_zero t ht))
      (Submodule.smul_mem _ u (cross_unitNormal_mem_tangentSubspace hM hγM hn ht _))
  · rw [deriv_ruledSurfaceParam_right]
    exact cross_unitNormal_mem_tangentSubspace hM hγM hn ht _

/-- Developability of `ruledSurfaceParam`: at any regular point $(t, u)$ where the coordinate
velocity vectors $\partial_t R(t, u)$ and $\partial_u R(t, u)$ are linearly independent, their
linear span equals the tangent plane $T_{\gamma(t)} M$, independent of $u$. -/
theorem span_deriv_ruledSurfaceParam_eq_tangentSubspace
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) (hn_cd : ContDiffOn ℝ 2 n I)
    (hn : IsUnitNormalAlong M I γ n) {t : ℝ} (ht : t ∈ I) {u : ℝ}
    (hli : LinearIndependent ℝ
      ![derivWithin (fun τ ↦ ruledSurfaceParam I γ n τ u) I t,
        deriv (fun v ↦ ruledSurfaceParam I γ n t v) u]) :
    Submodule.span ℝ
      {derivWithin (fun τ ↦ ruledSurfaceParam I γ n τ u) I t,
        deriv (fun v ↦ ruledSurfaceParam I γ n t v) u} =
      tangentSubspace M (γ t) := by
  let dt := derivWithin (fun τ ↦ ruledSurfaceParam I γ n τ u) I t
  let du := deriv (fun v ↦ ruledSurfaceParam I γ n t v) u
  obtain ⟨hdt, hdu⟩ := deriv_ruledSurfaceParam_mem_tangentSubspace hM hI hIn hγ hγM hn_cd hn ht u
  have hrange : Set.range ![dt, du] = {dt, du} := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp, fun h ↦ ?_⟩
    rcases h with rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  rw [← hrange]
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le, hrange]; rintro x (rfl | rfl) <;> assumption
  · rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_tangentSubspace_two hM (hγM ht)]

end DevelopableRuledSurface

/-! ### Ambient rolling ODE and homogeneous Levi-Civita parallel-transport equation -/

section AmbientRollingODE

variable {M : Set (EuclideanSpace ℝ (Fin 3))} {I : Set ℝ}
  {γ n : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- For any continuous unit normal field $\mathbf{n}$ along $\gamma$ on $I$ and any $s, t \in I$,
the linear part of `ambientRollingEquiv M I γ t s` transports $\mathbf{n}(s)$ to $\mathbf{n}(t)$.
-/
theorem linearIsometryEquiv_ambientRollingEquiv_unitNormal
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) (hn : IsUnitNormalAlong M I γ n)
    (hn_cont : ContinuousOn n I) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    (ambientRollingEquiv M I γ t s).linearIsometryEquiv (n s) = n t := by
  obtain ⟨e₀, e₁, he₀, he₁, hw_cd, hw_unit⟩ :=
    exists_parallelCross_unitNormalAlong hM hI hIn hγ hγM hs
  let w : ℝ → Euc3 := fun τ ↦
    (parallelTransportVec M I γ τ s e₀).cross (parallelTransportVec M I γ τ s e₁)
  let σ : ℝ := ⟪w s, n s⟫_ℝ
  obtain ⟨hws_n, hws_o⟩ := (isUnitNormalAlong_def _ _ _ _).mp hw_unit s hs
  obtain ⟨hns_n, hns_o⟩ := (isUnitNormalAlong_def _ _ _ _).mp hn s hs
  have hσ_abs : σ = 1 ∨ σ = -1 := by
    rcases unit_mem_orthogonal_eq_or_neg hM (hγM hs) hws_n hws_o hns_n hns_o with h | h
    · left; change ⟪w s, n s⟫_ℝ = 1; rw [h, real_inner_self_eq_norm_sq, hws_n, one_pow]
    · right; change ⟪w s, n s⟫_ℝ = -1
      rw [h, inner_neg_right, real_inner_self_eq_norm_sq, hws_n, one_pow]
  let m : ℝ → Euc3 := fun τ ↦ σ • w τ
  have hm_unit : IsUnitNormalAlong M I γ m := by
    rcases hσ_abs with h1 | h1
    · simpa [m, h1] using hw_unit
    · simpa [m, h1] using hw_unit.neg
  have hm_s : m s = n s := (eq_inner_smul_of_mem_orthogonal hM (hγM hs) hws_n hws_o hns_o).symm
  have hm_eq_n : EqOn m n I :=
    (eqOn_of_unitNormalAlong_eq_at hM hI hγM hm_unit hn
      (hw_cd.continuousOn.const_smul σ) hn_cont hs hm_s.symm).symm
  let Lt := (ambientRollingEquiv M I γ t s).linearIsometryEquiv
  have hLt_orth : Lt (n s) ∈ (tangentSubspace M (γ t))ᗮ := by
    rw [Submodule.mem_orthogonal']; intro u hu
    have hv := parallelTransportVec_mem_tangentSubspace hM hI hIn hγ hγM ht hs u
    have hLtu : Lt (parallelTransportVec M I γ s t u) = u := by
      rw [linearIsometryEquiv_ambientRollingEquiv_of_mem hM hI hIn hγ hγM ht hs hv,
        parallelTransportVec_symm_apply hM hI hIn hγ hγM ht hs hu]
    rw [← hLtu, Lt.inner_map_map]; exact (Submodule.mem_orthogonal' _ _).mp hns_o _ hv
  have hws_eq : w s = e₀.cross e₁ := by
    change (parallelTransportVec M I γ s s e₀).cross (parallelTransportVec M I γ s s e₁) = _
    rw [parallelTransportVec_self_of_mem he₀, parallelTransportVec_self_of_mem he₁]
  have hinner_Lt : ⟪w t, Lt (n s)⟫_ℝ = σ := by
    rw [real_inner_comm, ← EuclideanSpace.tripleProd_def,
      ← linearIsometryEquiv_ambientRollingEquiv_of_mem hM hI hIn hγ hγM ht hs he₀,
      ← linearIsometryEquiv_ambientRollingEquiv_of_mem hM hI hIn hγ hγM ht hs he₁]
    change EuclideanSpace.tripleProd (Lt.toLinearMap (n s))
      (Lt.toLinearMap e₀) (Lt.toLinearMap e₁) = σ
    rw [tripleProd_map_linearMap Lt.toLinearMap, ambientRollingEquiv_det hM hI hIn hγ hγM ht hs,
      one_mul, EuclideanSpace.tripleProd_def, real_inner_comm, ← hws_eq]
  obtain ⟨hwt_n, hwt_o⟩ := (isUnitNormalAlong_def _ _ _ _).mp hw_unit t ht
  rw [eq_inner_smul_of_mem_orthogonal hM (hγM ht) hwt_n hwt_o hLt_orth, hinner_Lt]
  exact hm_eq_n ht

private theorem ambientRollingEquiv_decomp
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc3) 2 2 M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) (hn : IsUnitNormalAlong M I γ n)
    (hn_cont : ContinuousOn n I) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (x₀ : Euc3) :
    ambientRollingEquiv M I γ t s x₀ =
      rollingCurve M I γ s (γ s + tangentProj M γ s (x₀ - γ s)) t +
        ⟪n s, x₀ - γ s⟫_ℝ • n t := by
  obtain ⟨hns_norm, hns_orth⟩ := (isUnitNormalAlong_def _ _ _ _).mp hn s hs
  let uT : Euc3 := tangentProj M γ s (x₀ - γ s)
  have hd_eq : (x₀ - γ s) - uT = ⟪n s, x₀ - γ s⟫_ℝ • n s := by
    rw [eq_inner_smul_of_mem_orthogonal hM (hγM hs) hns_norm hns_orth
      (sub_tangentProj_mem_orthogonal M γ s (x₀ - γ s)), inner_sub_right,
      (Submodule.mem_orthogonal' _ _).mp hns_orth uT (tangentProj_mem M γ s (x₀ - γ s)), sub_zero]
  have hx₀_eq : x₀ = ⟪n s, x₀ - γ s⟫_ℝ • n s + (γ s + uT) :=
    (show x₀ = ((x₀ - γ s) - uT) + (γ s + uT) by abel).trans (by rw [hd_eq])
  have hmem := add_mem_affineTangentSpace (self_mem_affineTangentSpace M γ s)
    (tangentProj_mem M γ s (x₀ - γ s))
  conv_lhs => rw [hx₀_eq]
  rw [affineIsometryEquiv_eq_linear_add (ambientRollingEquiv M I γ t s) (γ s + uT),
    add_sub_cancel_right, map_smul,
    linearIsometryEquiv_ambientRollingEquiv_unitNormal hM hI hIn hγ hγM hn hn_cont hs ht,
    ambientRollingEquiv_apply_of_mem hM hI hIn hγ hγM ht hs hmem, rollingTangentMap_def, add_comm]

/-- For fixed $s \in I$ and $x_0 \in \mathbb{R}^3$, the trajectory
$t \mapsto \widetilde{\mathrm{RTS}}(t, s)(x_0)$ is of class $C^1$ on $I$. -/
theorem contDiffOn_ambientRollingEquiv
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) {s : ℝ} (hs : s ∈ I) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ContDiffOn ℝ 1 (fun t ↦ ambientRollingEquiv M I γ t s x₀) I := by
  obtain ⟨n, hn_cd, hn⟩ := exists_contDiffOn_unitNormalAlong hM hI hIn hγ hγM
  have hrc := contDiffOn_rollingCurve hM hI hIn hγ hγM hs
    (add_mem_affineTangentSpace (self_mem_affineTangentSpace M γ s)
      (tangentProj_mem M γ s (x₀ - γ s)))
  exact (hrc.add (hn_cd.const_smul ⟪n s, x₀ - γ s⟫_ℝ)).congr fun t ht ↦
    ambientRollingEquiv_decomp hM hI hIn hγ hγM hn hn_cd.continuousOn hs ht x₀

/-- Ambient rolling differential equation $x'(t) = (\mathbf{n}(t) \times \mathbf{n}'(t)) \times
(x(t) - \gamma(t))$ on $I$ for $x(t) = \widetilde{\mathrm{RTS}}(t, s)(x_0)$. -/
theorem derivWithin_ambientRollingEquiv_eq
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) (hn_cd : ContDiffOn ℝ 1 n I)
    (hn : IsUnitNormalAlong M I γ n) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    derivWithin (fun τ ↦ ambientRollingEquiv M I γ τ s x₀) I t =
      ((n t).cross (derivWithin n I t)).cross (ambientRollingEquiv M I γ t s x₀ - γ t) := by
  have huI : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial hI hIn
  let y : ℝ → Euc3 := rollingCurve M I γ s (γ s + tangentProj M γ s (x₀ - γ s))
  let c : ℝ := ⟪n s, x₀ - γ s⟫_ℝ
  obtain ⟨hy_d, hy_m, hy_o⟩ := (isRollingCurve_def M I γ y).mp (isRollingCurve_rollingCurve hM hI
    hIn hγ hγM hs (add_mem_affineTangentSpace (self_mem_affineTangentSpace M γ s)
      (tangentProj_mem M γ s (x₀ - γ s))))
  have hdn := (hn_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hdy := (hy_d t ht).hasDerivWithinAt
  have hdγ := (hγ.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have heq : EqOn (fun τ ↦ ambientRollingEquiv M I γ τ s x₀) (fun τ ↦ y τ + c • n τ) I :=
    fun τ hτ ↦ ambientRollingEquiv_decomp hM hI hIn hγ hγM hn hn_cd.continuousOn hs hτ x₀
  have heq_t : ambientRollingEquiv M I γ t s x₀ = y t + c • n t := heq ht
  have hdx := ((hdy.add (hdn.const_smul c)).congr heq heq_t).derivWithin (huI t ht)
  obtain ⟨hnt_norm, hnt_orth⟩ := (isUnitNormalAlong_def _ _ _ _).mp hn t ht
  have hnn_eq : EqOn (fun τ ↦ ⟪n τ, n τ⟫_ℝ) (fun _ ↦ (1 : ℝ)) I := fun τ hτ ↦ by
    change ⟪n τ, n τ⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, ((isUnitNormalAlong_def _ _ _ _).mp hn τ hτ).1, one_pow]
  have hnn_deriv : ⟪n t, derivWithin n I t⟫_ℝ = 0 := by
    have h1 : HasDerivWithinAt (fun τ ↦ ⟪n τ, n τ⟫_ℝ)
        (⟪n t, derivWithin n I t⟫_ℝ + ⟪derivWithin n I t, n t⟫_ℝ) I t := hdn.inner ℝ hdn
    have hc0 := (hasDerivWithinAt_const t I (1 : ℝ)).congr hnn_eq (hnn_eq ht)
    have h0 := (HasDerivWithinAt.derivWithin h1 (huI t ht)).symm.trans
      (HasDerivWithinAt.derivWithin hc0 (huI t ht))
    rw [real_inner_comm (n t) (derivWithin n I t)] at h0; linarith
  have hy_orth : EqOn (fun τ ↦ ⟪n τ, y τ - γ τ⟫_ℝ) (fun _ ↦ (0 : ℝ)) I := fun τ hτ ↦
    (Submodule.mem_orthogonal' _ _).mp ((isUnitNormalAlong_def _ _ _ _).mp hn τ hτ).2
      (y τ - γ τ) (mem_affineTangentSpace_iff.mp (hy_m τ hτ))
  have hny_deriv : ⟪n t, derivWithin y I t⟫_ℝ = -⟪derivWithin n I t, y t - γ t⟫_ℝ := by
    have h1 : HasDerivWithinAt (fun τ ↦ ⟪n τ, y τ - γ τ⟫_ℝ)
        (⟪n t, derivWithin y I t - derivWithin γ I t⟫_ℝ +
          ⟪derivWithin n I t, y t - γ t⟫_ℝ) I t := hdn.inner ℝ (hdy.sub hdγ)
    have hc0 := (hasDerivWithinAt_const t I (0 : ℝ)).congr hy_orth (hy_orth ht)
    have h0 := (HasDerivWithinAt.derivWithin h1 (huI t ht)).symm.trans
      (HasDerivWithinAt.derivWithin hc0 (huI t ht))
    have hγ_orth : ⟪n t, derivWithin γ I t⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' _ _).mp hnt_orth (derivWithin γ I t)
        (derivWithin_mem_tangentSubspace hγM (hγ.differentiableOn one_ne_zero t ht))
    rw [inner_sub_right, hγ_orth, sub_zero] at h0; linarith
  have hdy_eq : derivWithin y I t = (-⟪derivWithin n I t, y t - γ t⟫_ℝ) • n t := by
    rw [eq_inner_smul_of_mem_orthogonal hM (hγM ht) hnt_norm hnt_orth
      ((Submodule.mem_orthogonal' _ _).mpr (hy_o t ht)), hny_deriv]
  have hy_orth_t : ⟪n t, y t - γ t⟫_ℝ = 0 := hy_orth ht
  rw [hdx, heq_t, show y t + c • n t - γ t = (y t - γ t) + c • n t by abel,
    EuclideanSpace.cross_cross_left, inner_add_right, inner_smul_right, hy_orth_t,
    real_inner_self_eq_norm_sq, hnt_norm, one_pow, mul_one, zero_add,
    inner_add_right, inner_smul_right, real_inner_comm (n t) (derivWithin n I t),
    hnn_deriv, mul_zero, add_zero, hdy_eq, neg_smul, add_comm, ← sub_eq_add_neg]

private theorem eqOn_of_cross_affine_ode (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {a b y₁ y₂ : ℝ → Euc3} (hy₁ : DifferentiableOn ℝ y₁ I) (hy₂ : DifferentiableOn ℝ y₂ I)
    {s : ℝ} (hs : s ∈ I) (hinit : y₁ s = y₂ s)
    (hode₁ : ∀ t ∈ I, derivWithin y₁ I t = (a t).cross (y₁ t - b t))
    (hode₂ : ∀ t ∈ I, derivWithin y₂ I t = (a t).cross (y₂ t - b t)) : Set.EqOn y₁ y₂ I := by
  have huI : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial hI hIn
  let f : ℝ → ℝ := fun t ↦ ‖y₁ t - y₂ t‖ ^ 2
  have hdf : ∀ t ∈ I, HasDerivWithinAt f 0 I t := fun t ht ↦ by
    have hd : HasDerivWithinAt (fun τ ↦ y₁ τ - y₂ τ) ((a t).cross (y₁ t - y₂ t)) I t := by
      refine ((hy₁ t ht).hasDerivWithinAt.sub (hy₂ t ht).hasDerivWithinAt).congr_deriv ?_
      rw [hode₁ t ht, hode₂ t ht, ← cross_sub_right]; congr 1; abel
    have hinner : HasDerivWithinAt (fun τ ↦ ⟪y₁ τ - y₂ τ, y₁ τ - y₂ τ⟫_ℝ)
        (⟪y₁ t - y₂ t, (a t).cross (y₁ t - y₂ t)⟫_ℝ +
          ⟪(a t).cross (y₁ t - y₂ t), y₁ t - y₂ t⟫_ℝ) I t := hd.inner ℝ hd
    rw [real_inner_comm (y₁ t - y₂ t) ((a t).cross (y₁ t - y₂ t)),
      EuclideanSpace.inner_cross_self, add_zero] at hinner
    exact hinner.congr (fun _ _ ↦ (real_inner_self_eq_norm_sq _).symm)
      (real_inner_self_eq_norm_sq _).symm
  have hf_eq : ∀ t ∈ I, f t = f s := fun t ht ↦
    (Set.OrdConnected.convex hI).is_const_of_fderivWithin_eq_zero
      (fun τ hτ ↦ (hdf τ hτ).differentiableWithinAt) (fun τ hτ ↦ by
        ext1; simp [fderivWithin_derivWithin, HasDerivWithinAt.derivWithin (hdf τ hτ) (huI τ hτ)])
      ht hs
  intro t ht; have hsq : ‖y₁ t - y₂ t‖ ^ 2 = 0 := by simpa [f, hinit] using hf_eq t ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Uniqueness for the ambient rolling ODE on $I$. -/
theorem eqOn_ambientRollingEquiv_of_ode
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) (hn_cd : ContDiffOn ℝ 1 n I)
    (hn : IsUnitNormalAlong M I γ n) {s : ℝ} (hs : s ∈ I)
    {x₀ : EuclideanSpace ℝ (Fin 3)} {y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hy_diff : DifferentiableOn ℝ y I) (hys : y s = x₀)
    (hy_ode : ∀ t ∈ I, derivWithin y I t =
      ((n t).cross (derivWithin n I t)).cross (y t - γ t)) :
    Set.EqOn y (fun t ↦ ambientRollingEquiv M I γ t s x₀) I :=
  eqOn_of_cross_affine_ode hI hIn hy_diff
    ((contDiffOn_ambientRollingEquiv hM hI hIn hγ hγM hs x₀).differentiableOn one_ne_zero) hs
    (by rw [hys, ambientRollingEquiv_self hM hI hIn hγ hγM hs]; rfl) hy_ode
    fun t ht ↦ derivWithin_ambientRollingEquiv_eq hM hI hIn hγ hγM hn_cd hn hs ht x₀

/-- Complete ODE characterization of ambient rolling trajectories
$x(t) = \widetilde{\mathrm{RTS}}(t, s)(x_0)$ on $I$. -/
theorem ambientRollingEquiv_trajectory_ode_unique
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) (hn_cd : ContDiffOn ℝ 1 n I)
    (hn : IsUnitNormalAlong M I γ n) {s : ℝ} (hs : s ∈ I) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ContDiffOn ℝ 1 (fun t ↦ ambientRollingEquiv M I γ t s x₀) I ∧
      ambientRollingEquiv M I γ s s x₀ = x₀ ∧
      (∀ t ∈ I, derivWithin (fun τ ↦ ambientRollingEquiv M I γ τ s x₀) I t =
        ((n t).cross (derivWithin n I t)).cross (ambientRollingEquiv M I γ t s x₀ - γ t)) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 3), DifferentiableOn ℝ y I → y s = x₀ →
        (∀ t ∈ I, derivWithin y I t = ((n t).cross (derivWithin n I t)).cross (y t - γ t)) →
        Set.EqOn y (fun t ↦ ambientRollingEquiv M I γ t s x₀) I :=
  ⟨contDiffOn_ambientRollingEquiv hM hI hIn hγ hγM hs x₀,
    by rw [ambientRollingEquiv_self hM hI hIn hγ hγM hs]; rfl,
    fun t ht ↦ derivWithin_ambientRollingEquiv_eq hM hI hIn hγ hγM hn_cd hn hs ht x₀,
    fun _ hy_diff hys hy_ode ↦
      eqOn_ambientRollingEquiv_of_ode hM hI hIn hγ hγM hn_cd hn hs hy_diff hys hy_ode⟩

/-- Homogeneous Levi-Civita equation and uniqueness for ambient parallel transport
$v(t) = \widetilde{\mathrm{PT}}(t, s)(v_0)$ on $I$. -/
theorem derivWithin_linearIsometryEquiv_ambientRollingEquiv_eq
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) (hn_cd : ContDiffOn ℝ 1 n I)
    (hn : IsUnitNormalAlong M I γ n) {s : ℝ} (hs : s ∈ I) (v₀ : EuclideanSpace ℝ (Fin 3)) :
    ContDiffOn ℝ 1 (fun t ↦ (ambientRollingEquiv M I γ t s).linearIsometryEquiv v₀) I ∧
      (ambientRollingEquiv M I γ s s).linearIsometryEquiv v₀ = v₀ ∧
      (∀ t ∈ I,
        derivWithin (fun τ ↦ (ambientRollingEquiv M I γ τ s).linearIsometryEquiv v₀) I t =
          ((n t).cross (derivWithin n I t)).cross
            ((ambientRollingEquiv M I γ t s).linearIsometryEquiv v₀)) ∧
      ∀ w : ℝ → EuclideanSpace ℝ (Fin 3), DifferentiableOn ℝ w I → w s = v₀ →
        (∀ t ∈ I, derivWithin w I t = ((n t).cross (derivWithin n I t)).cross (w t)) →
        Set.EqOn w (fun t ↦ (ambientRollingEquiv M I γ t s).linearIsometryEquiv v₀) I := by
  have huI : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial hI hIn
  let x₁ : ℝ → Euc3 := fun t ↦ ambientRollingEquiv M I γ t s (γ s + v₀)
  let x₂ : ℝ → Euc3 := fun t ↦ ambientRollingEquiv M I γ t s (γ s)
  let v : ℝ → Euc3 := fun t ↦ (ambientRollingEquiv M I γ t s).linearIsometryEquiv v₀
  have hv_eq : ∀ t : ℝ, v t = x₁ t - x₂ t := fun t ↦ by
    have h := affineIsometryEquiv_eq_linear_add (ambientRollingEquiv M I γ t s) (γ s) (γ s + v₀)
    rw [add_sub_cancel_left] at h; dsimp [v, x₁, x₂]; rw [h, add_sub_cancel_right]
  have hx₁_cd := contDiffOn_ambientRollingEquiv hM hI hIn hγ hγM hs (γ s + v₀)
  have hx₂_cd := contDiffOn_ambientRollingEquiv hM hI hIn hγ hγM hs (γ s)
  have hv_cd : ContDiffOn ℝ 1 v I := (hx₁_cd.sub hx₂_cd).congr fun t _ ↦ hv_eq t
  have hvs : v s = v₀ := by dsimp [v]; rw [ambientRollingEquiv_self hM hI hIn hγ hγM hs]; rfl
  have hv_ode : ∀ t ∈ I, derivWithin v I t =
      ((n t).cross (derivWithin n I t)).cross (v t) := fun t ht ↦ by
    have hd := (((hx₁_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt.sub
      (hx₂_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt).congr
      (fun τ _ ↦ hv_eq τ) (hv_eq t))
    rw [HasDerivWithinAt.derivWithin hd (huI t ht),
      derivWithin_ambientRollingEquiv_eq hM hI hIn hγ hγM hn_cd hn hs ht (γ s + v₀),
      derivWithin_ambientRollingEquiv_eq hM hI hIn hγ hγM hn_cd hn hs ht (γ s),
      hv_eq t, ← cross_sub_right]
    congr 1; abel
  refine ⟨hv_cd, hvs, hv_ode, fun w hw_diff hws hw_ode ↦
    eqOn_of_cross_affine_ode (b := fun _ ↦ 0) hI hIn hw_diff
      (hv_cd.differentiableOn one_ne_zero) hs (hws.trans hvs.symm)
      (fun t ht ↦ by simpa using hw_ode t ht) (fun t ht ↦ by simpa using hv_ode t ht)⟩

/-- Homogeneous Levi-Civita equation $v'(t) = (\mathbf{n}(t) \times \mathbf{n}'(t)) \times v(t)$
for tangent parallel transport $v(t) = \mathrm{PT}(t, s)(v_0)$ ($v_0 \in T_{\gamma(s)} M$). -/
theorem derivWithin_parallelTransportVec_eq_cross
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2 M)
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hγ : ContDiffOn ℝ 1 γ I)
    (hγM : Set.MapsTo γ I M) (hn_cd : ContDiffOn ℝ 1 n I)
    (hn : IsUnitNormalAlong M I γ n) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    {v₀ : EuclideanSpace ℝ (Fin 3)} (hv₀ : v₀ ∈ tangentSubspace M (γ s)) :
    derivWithin (fun τ ↦ parallelTransportVec M I γ τ s v₀) I t =
      ((n t).cross (derivWithin n I t)).cross (parallelTransportVec M I γ t s v₀) := by
  have heq : EqOn (fun τ ↦ parallelTransportVec M I γ τ s v₀)
      (fun τ ↦ (ambientRollingEquiv M I γ τ s).linearIsometryEquiv v₀) I := fun τ hτ ↦
    (linearIsometryEquiv_ambientRollingEquiv_of_mem hM hI hIn hγ hγM hτ hs hv₀).symm
  have heq_t : parallelTransportVec M I γ t s v₀ =
      (ambientRollingEquiv M I γ t s).linearIsometryEquiv v₀ := heq ht
  rw [derivWithin_congr heq heq_t, heq_t]
  exact (derivWithin_linearIsometryEquiv_ambientRollingEquiv_eq
    hM hI hIn hγ hγM hn_cd hn hs v₀).2.2.1 t ht

end AmbientRollingODE

/-! ### Explicit equator and small-circle trace curves on $S^2 \subset \mathbb{R}^3$ -/

section SphereTraceExamples

private noncomputable def mkEuc3 (a b c : ℝ) : Euc3 := WithLp.toLp 2 ![a, b, c]

private theorem mkEuc3_eq_sum (a b c : ℝ) :
    mkEuc3 a b c = a • mkEuc3 1 0 0 + b • mkEuc3 0 1 0 + c • mkEuc3 0 0 1 := by
  ext i; fin_cases i <;> simp [mkEuc3]

private theorem contDiff_mkEuc3 {r : ℕ∞ω} {f₀ f₁ f₂ : ℝ → ℝ}
    (h0 : ContDiff ℝ r f₀) (h1 : ContDiff ℝ r f₁) (h2 : ContDiff ℝ r f₂) :
    ContDiff ℝ r (fun t ↦ mkEuc3 (f₀ t) (f₁ t) (f₂ t)) := by
  rw [contDiff_euclidean]; intro i; fin_cases i; exacts [h0, h1, h2]

private theorem hasDerivAt_mkEuc3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h0 : HasDerivAt f₀ d₀ t) (h1 : HasDerivAt f₁ d₁ t) (h2 : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun τ ↦ mkEuc3 (f₀ τ) (f₁ τ) (f₂ τ)) (mkEuc3 d₀ d₁ d₂) t := by
  have hsum := ((h0.smul_const (mkEuc3 1 0 0)).add
    (h1.smul_const (mkEuc3 0 1 0))).add (h2.smul_const (mkEuc3 0 0 1))
  rw [← mkEuc3_eq_sum d₀ d₁ d₂] at hsum
  exact hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ mkEuc3_eq_sum (f₀ τ) (f₁ τ) (f₂ τ))

private theorem inner_mkEuc3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪mkEuc3 a₀ a₁ a₂, mkEuc3 b₀ b₁ b₂⟫_ℝ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [mkEuc3, mkEuc3, PiLp.inner_apply, Fin.sum_univ_three]
  change b₀ * a₀ + b₁ * a₁ + b₂ * a₂ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂; ring

private theorem equatorFrameS2_zero_eq_mkEuc3 :
    equatorFrameS2 0 = fun t ↦ mkEuc3 (-Real.sin t) (Real.cos t) 0 := funext equatorFrameS2_zero

/-- Along `equatorS2` on $S^2 \subset \mathbb{R}^3$, the trace curve in $H_0$ is the straight line
$t \mapsto (1, t, 0)$. -/
theorem traceCurve_equatorS2 (t : ℝ) :
    traceCurve (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) Set.univ equatorS2 0 t =
      WithLp.toLp 2 ![1, t, 0] := by
  let S2 : Set Euc3 := Metric.sphere 0 1
  have hnt : (Set.univ : Set ℝ).Nontrivial :=
    nontrivial_of_isOpen_nonempty isOpen_univ ⟨0, Set.mem_univ 0⟩
  let c_t : Euc3 := WithLp.toLp 2 ![1, t, 0]
  let x : ℝ → Euc3 := fun τ ↦ equatorS2 τ + (t - τ) • equatorFrameS2 0 τ
  have hdx : ∀ τ : ℝ, HasDerivAt x ((τ - t) • equatorS2 τ) τ := fun τ ↦ by
    have hde0 : HasDerivAt (equatorFrameS2 0) (-equatorS2 τ) τ := by
      rw [equatorFrameS2_zero_eq_mkEuc3]
      refine (hasDerivAt_mkEuc3 (Real.hasDerivAt_sin τ).neg (Real.hasDerivAt_cos τ)
        (hasDerivAt_const τ (0 : ℝ))).congr_deriv ?_
      ext i; fin_cases i <;> simp [mkEuc3, equatorS2_def]
    have hdcoef : HasDerivAt (fun r ↦ t - r) (-1 : ℝ) τ :=
      ((hasDerivAt_const τ t).sub (hasDerivAt_id τ)).congr_deriv (by ring)
    refine ((hasDerivAt_equatorS2 τ).add (hdcoef.smul hde0)).congr_deriv ?_
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
  have hroll : IsRollingCurve S2 Set.univ equatorS2 x := by
    rw [isRollingCurve_def]
    refine ⟨fun τ _ ↦ (hdx τ).differentiableAt.differentiableWithinAt, fun τ _ ↦ ?_,
      fun τ _ w hw ↦ ?_⟩
    · rw [mem_affineTangentSpace_iff, show x τ - equatorS2 τ = (t - τ) • equatorFrameS2 0 τ from
        add_sub_cancel_left _ _]
      exact Submodule.smul_mem _ _
        ((((isMovingFrame_def _ _ _ _ _).mp isMovingFrame_equatorFrameS2).2 τ trivial).1 0)
    · rw [derivWithin_univ, (hdx τ).deriv, inner_smul_left, RCLike.conj_to_real,
        (mem_tangentSubspace_unitSphere_iff (equatorS2_mem_unitSphere τ) w).mp hw, mul_zero]
  have hx0 : x 0 = c_t := by
    ext i; fin_cases i <;> simp [x, c_t, equatorS2_def, equatorFrameS2_zero]
  have hc_mem : c_t ∈ affineTangentSpace S2 equatorS2 0 :=
    hx0 ▸ ((isRollingCurve_def S2 Set.univ equatorS2 x).mp hroll).2.1 0 trivial
  have hrtm : rollingTangentMap S2 Set.univ equatorS2 t 0 c_t = equatorS2 t :=
    (eqOn_rollingCurve_of_isRollingCurve Set.ordConnected_univ hnt (Set.mem_univ 0) hroll hx0
      (Set.mem_univ t)).trans (by simp [x])
  rw [traceCurve_def, ← hrtm]
  exact rollingTangentMap_symm_apply (isEmbeddedSubmanifold_unitSphere 2 2) Set.ordConnected_univ
    hnt (contDiff_equatorS2.of_le one_le_two).contDiffOn
    (fun τ _ ↦ equatorS2_mem_unitSphere τ) (Set.mem_univ 0) (Set.mem_univ t) hc_mem

/-- The small circle $\gamma_\alpha(t) = (\cos \alpha \cos t, \cos \alpha \sin t, \sin \alpha)$ at
latitude $\alpha$ on $S^2 \subset \mathbb{R}^3$. -/
noncomputable def smallCircleS2 (α t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos α * Real.cos t, Real.cos α * Real.sin t, Real.sin α]

/-- Definitional coordinate formula for `smallCircleS2`. -/
theorem smallCircleS2_def (α t : ℝ) :
    smallCircleS2 α t =
      WithLp.toLp 2 ![Real.cos α * Real.cos t, Real.cos α * Real.sin t, Real.sin α] := by rfl

/-- The northward unit meridian tangent vector along `smallCircleS2 α`. -/
noncomputable def smallCircleMeridianS2 (α t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-Real.sin α * Real.cos t, -Real.sin α * Real.sin t, Real.cos α]

/-- Definitional coordinate formula for `smallCircleMeridianS2`. -/
theorem smallCircleMeridianS2_def (α t : ℝ) :
    smallCircleMeridianS2 α t =
      WithLp.toLp 2 ![-Real.sin α * Real.cos t, -Real.sin α * Real.sin t, Real.cos α] := by rfl

/-- The apex center $C_\alpha = \gamma_\alpha(0) + (\cot \alpha) e_2(0) \in H_0$. -/
noncomputable def smallCircleCenterS2 (α : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  smallCircleS2 α 0 + Real.cot α • smallCircleMeridianS2 α 0

/-- Definitional formula for `smallCircleCenterS2`. -/
theorem smallCircleCenterS2_def (α : ℝ) :
    smallCircleCenterS2 α = smallCircleS2 α 0 + Real.cot α • smallCircleMeridianS2 α 0 := by rfl

/-- Every point of `smallCircleS2 α` lies on the unit 2-sphere $S^2 \subset \mathbb{R}^3$. -/
theorem smallCircleS2_mem_unitSphere (α t : ℝ) :
    smallCircleS2 α t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖smallCircleS2 α t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, smallCircleS2_def]
    change ⟪mkEuc3 (Real.cos α * Real.cos t) (Real.cos α * Real.sin t) (Real.sin α),
      mkEuc3 (Real.cos α * Real.cos t) (Real.cos α * Real.sin t) (Real.sin α)⟫_ℝ = 1
    rw [inner_mkEuc3]; nlinarith [Real.cos_sq_add_sin_sq t, Real.cos_sq_add_sin_sq α]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (smallCircleS2 α t)])

private theorem smallCircleMeridianS2_mem_tangentSubspace (α t : ℝ) :
    smallCircleMeridianS2 α t ∈
      tangentSubspace (Metric.sphere (0 : Euc3) 1) (smallCircleS2 α t) := by
  rw [mem_tangentSubspace_unitSphere_iff (smallCircleS2_mem_unitSphere α t),
    smallCircleS2_def, smallCircleMeridianS2_def]
  change ⟪mkEuc3 (Real.cos α * Real.cos t) (Real.cos α * Real.sin t) (Real.sin α),
    mkEuc3 (-Real.sin α * Real.cos t) (-Real.sin α * Real.sin t) (Real.cos α)⟫_ℝ = 0
  rw [inner_mkEuc3]
  calc
    Real.cos α * Real.cos t * (-Real.sin α * Real.cos t) +
        Real.cos α * Real.sin t * (-Real.sin α * Real.sin t) + Real.sin α * Real.cos α
      = -Real.cos α * Real.sin α * (Real.cos t ^ 2 + Real.sin t ^ 2) +
          Real.sin α * Real.cos α := by ring
    _ = -Real.cos α * Real.sin α * 1 + Real.sin α * Real.cos α := by rw [Real.cos_sq_add_sin_sq]
    _ = 0 := by ring

/-- The center $C_\alpha$ lies in the affine tangent plane $H_0$ at $\gamma_\alpha(0)$. -/
theorem smallCircleCenterS2_mem_affineTangentSpace (α : ℝ) :
    smallCircleCenterS2 α ∈ affineTangentSpace
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (smallCircleS2 α) 0 := by
  rw [smallCircleCenterS2_def]
  exact add_mem_affineTangentSpace (self_mem_affineTangentSpace _ _ 0)
    (Submodule.smul_mem _ _ (smallCircleMeridianS2_mem_tangentSubspace α 0))

private theorem sin_ne_zero_of_mem_Ioo_ne_zero {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hα0 : α ≠ 0) : Real.sin α ≠ 0 := fun hs ↦
  hα0 ((Real.sin_eq_zero_iff_of_lt_of_lt
    (by linarith [hα.1, Real.pi_pos]) (by linarith [hα.2, Real.pi_pos])).mp hs)

private theorem smallCircleCenterS2_eq_forall_t {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hα0 : α ≠ 0) (t : ℝ) :
    smallCircleCenterS2 α = smallCircleS2 α t + Real.cot α • smallCircleMeridianS2 α t := by
  have hsin : Real.sin α ≠ 0 := sin_ne_zero_of_mem_Ioo_ne_zero hα hα0
  rw [smallCircleCenterS2_def, smallCircleS2_def, smallCircleS2_def, smallCircleMeridianS2_def,
    smallCircleMeridianS2_def, Real.cot_eq_cos_div_sin, Real.cos_zero, Real.sin_zero]
  ext i; fin_cases i <;> dsimp
  · field_simp [hsin]; ring
  · field_simp [hsin]; ring

/-- Explicit circular trace formula in $H_0$ for a non-equatorial small circle $\gamma_\alpha$ on
$S^2$ ($\alpha \in (-\pi / 2, \pi / 2)$, $\alpha \ne 0$). -/
theorem traceCurve_smallCircleS2_eq {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hα0 : α ≠ 0) (t : ℝ) :
    traceCurve (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) Set.univ (smallCircleS2 α) 0 t =
      smallCircleCenterS2 α +
        Real.cot α • (-Real.cos (Real.sin α * t) • smallCircleMeridianS2 α 0 +
          Real.sin (Real.sin α * t) • equatorFrameS2 0 0) := by
  let S2 : Set Euc3 := Metric.sphere 0 1
  have hnt : (Set.univ : Set ℝ).Nontrivial :=
    nontrivial_of_isOpen_nonempty isOpen_univ ⟨0, Set.mem_univ 0⟩
  have hγ_cd : ContDiffOn ℝ 1 (smallCircleS2 α) Set.univ :=
    (contDiff_mkEuc3 (contDiff_const.mul Real.contDiff_cos)
      (contDiff_const.mul Real.contDiff_sin) contDiff_const).contDiffOn
  let c_t : Euc3 := smallCircleCenterS2 α +
    Real.cot α • (-Real.cos (Real.sin α * t) • smallCircleMeridianS2 α 0 +
      Real.sin (Real.sin α * t) • equatorFrameS2 0 0)
  let p : ℝ → Euc3 := fun τ ↦
    Real.cos (Real.sin α * (τ - t)) • smallCircleMeridianS2 α τ +
      Real.sin (Real.sin α * (τ - t)) • equatorFrameS2 0 τ
  let x : ℝ → Euc3 := fun τ ↦ smallCircleCenterS2 α - Real.cot α • p τ
  have hu_mem : ∀ τ : ℝ, equatorFrameS2 0 τ ∈ tangentSubspace S2 (smallCircleS2 α τ) := fun τ ↦ by
    rw [mem_tangentSubspace_unitSphere_iff (smallCircleS2_mem_unitSphere α τ),
      smallCircleS2_def, equatorFrameS2_zero]
    change ⟪mkEuc3 (Real.cos α * Real.cos τ) (Real.cos α * Real.sin τ) (Real.sin α),
      mkEuc3 (-Real.sin τ) (Real.cos τ) 0⟫_ℝ = 0
    rw [inner_mkEuc3]; ring
  have hdx : ∀ τ : ℝ, HasDerivAt x
      ((Real.cot α * Real.cos α * Real.sin (Real.sin α * (τ - t))) • smallCircleS2 α τ) τ := by
    intro τ
    have hdw : HasDerivAt (smallCircleMeridianS2 α) ((-Real.sin α) • equatorFrameS2 0 τ) τ := by
      refine (hasDerivAt_mkEuc3 ((Real.hasDerivAt_cos τ).const_mul (-Real.sin α))
        ((Real.hasDerivAt_sin τ).const_mul (-Real.sin α))
        (hasDerivAt_const τ (Real.cos α))).congr_deriv ?_
      rw [equatorFrameS2_zero]; ext i; fin_cases i <;> dsimp [mkEuc3]; ring
    have hdu : HasDerivAt (equatorFrameS2 0)
        (-Real.cos α • smallCircleS2 α τ + Real.sin α • smallCircleMeridianS2 α τ) τ := by
      rw [equatorFrameS2_zero_eq_mkEuc3]
      refine (hasDerivAt_mkEuc3 (Real.hasDerivAt_sin τ).neg (Real.hasDerivAt_cos τ)
        (hasDerivAt_const τ (0 : ℝ))).congr_deriv ?_
      rw [smallCircleS2_def, smallCircleMeridianS2_def]
      ext i; fin_cases i <;> dsimp [mkEuc3]
      · calc
          -Real.cos τ = -(Real.cos α ^ 2 + Real.sin α ^ 2) * Real.cos τ := by
            rw [Real.cos_sq_add_sin_sq]; ring
          _ = _ := by ring
      · calc
          -Real.sin τ = -(Real.cos α ^ 2 + Real.sin α ^ 2) * Real.sin τ := by
            rw [Real.cos_sq_add_sin_sq]; ring
          _ = _ := by ring
      · ring
    have hdth : HasDerivAt (fun r ↦ Real.sin α * (r - t)) (Real.sin α) τ := by
      simpa using ((hasDerivAt_id τ).sub_const t).const_mul (Real.sin α)
    have hdc := (Real.hasDerivAt_cos (Real.sin α * (τ - t))).comp τ hdth
    have hds := (Real.hasDerivAt_sin (Real.sin α * (τ - t))).comp τ hdth
    have hdp : HasDerivAt p
        ((-Real.cos α * Real.sin (Real.sin α * (τ - t))) • smallCircleS2 α τ) τ := by
      refine ((hdc.smul hdw).add (hds.smul hdu)).congr_deriv ?_
      ext i; dsimp; ring
    refine ((hasDerivAt_const τ (smallCircleCenterS2 α)).sub
      (hdp.const_smul (Real.cot α))).congr_deriv ?_
    ext i; dsimp; ring
  have hroll : IsRollingCurve S2 Set.univ (smallCircleS2 α) x := by
    rw [isRollingCurve_def]
    refine ⟨fun τ _ ↦ (hdx τ).differentiableAt.differentiableWithinAt, fun τ _ ↦ ?_,
      fun τ _ v hv ↦ ?_⟩
    · rw [mem_affineTangentSpace_iff]
      have hx_sub : x τ - smallCircleS2 α τ =
          Real.cot α • (smallCircleMeridianS2 α τ - p τ) := by
        dsimp only [x]; rw [smallCircleCenterS2_eq_forall_t hα hα0 τ]; ext i; dsimp; ring
      rw [hx_sub]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (smallCircleMeridianS2_mem_tangentSubspace α τ)
        (Submodule.add_mem _
          (Submodule.smul_mem _ _ (smallCircleMeridianS2_mem_tangentSubspace α τ))
          (Submodule.smul_mem _ _ (hu_mem τ))))
    · rw [derivWithin_univ, (hdx τ).deriv, inner_smul_left, RCLike.conj_to_real,
        (mem_tangentSubspace_unitSphere_iff (smallCircleS2_mem_unitSphere α τ) v).mp hv, mul_zero]
  have hx0 : x 0 = c_t := by
    ext i; dsimp [x, c_t, p]
    rw [zero_sub, mul_neg, Real.cos_neg, Real.sin_neg]; ring
  have hxt : x t = smallCircleS2 α t := by
    rw [show x t = smallCircleCenterS2 α - Real.cot α • smallCircleMeridianS2 α t by simp [x, p],
      smallCircleCenterS2_eq_forall_t hα hα0 t, add_sub_cancel_right]
  have hc_mem : c_t ∈ affineTangentSpace S2 (smallCircleS2 α) 0 :=
    hx0 ▸ ((isRollingCurve_def S2 Set.univ (smallCircleS2 α) x).mp hroll).2.1 0 trivial
  have hrtm : rollingTangentMap S2 Set.univ (smallCircleS2 α) t 0 c_t = smallCircleS2 α t :=
    (eqOn_rollingCurve_of_isRollingCurve Set.ordConnected_univ hnt (Set.mem_univ 0) hroll hx0
      (Set.mem_univ t)).trans hxt
  rw [traceCurve_def, ← hrtm]
  exact rollingTangentMap_symm_apply (isEmbeddedSubmanifold_unitSphere 2 2) Set.ordConnected_univ
    hnt hγ_cd (fun τ _ ↦ smallCircleS2_mem_unitSphere α τ) (Set.mem_univ 0) (Set.mem_univ t)
    hc_mem

/-- For $\alpha \in (-\pi / 2, \pi / 2)$ with $\alpha \ne 0$, the trace curve of `smallCircleS2 α`
in $H_0$ stays at constant positive Euclidean norm distance $|\cot \alpha| > 0$ from
`smallCircleCenterS2 α`. -/
theorem norm_traceCurve_smallCircleS2_sub_center {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hα0 : α ≠ 0) (t : ℝ) :
    ‖traceCurve (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) Set.univ (smallCircleS2 α) 0 t -
        smallCircleCenterS2 α‖ = |Real.cot α| ∧
      0 < |Real.cot α| := by
  have hcot_pos : 0 < |Real.cot α| := by
    rw [abs_pos, Real.cot_eq_cos_div_sin]
    exact div_ne_zero (Real.cos_pos_of_mem_Ioo hα).ne' (sin_ne_zero_of_mem_Ioo_ne_zero hα hα0)
  refine ⟨?_, hcot_pos⟩
  rw [traceCurve_smallCircleS2_eq hα hα0 t, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  let v : Euc3 := -Real.cos (Real.sin α * t) • smallCircleMeridianS2 α 0 +
    Real.sin (Real.sin α * t) • equatorFrameS2 0 0
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      have hv_eq : v = mkEuc3 (Real.cos (Real.sin α * t) * Real.sin α)
          (Real.sin (Real.sin α * t)) (-Real.cos (Real.sin α * t) * Real.cos α) := by
        ext i; fin_cases i <;>
          simp [v, mkEuc3, smallCircleMeridianS2_def, equatorFrameS2_zero]
      rw [hv_eq, inner_mkEuc3]
      nlinarith [Real.cos_sq_add_sin_sq α, Real.cos_sq_add_sin_sq (Real.sin α * t)]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg v])
  change |Real.cot α| * ‖v‖ = |Real.cot α|
  rw [hv_norm, mul_one]

/-- Metric-distance formulation: the trace curve of `smallCircleS2 α` in $H_0$ lies at constant
positive Euclidean distance $|\cot \alpha| > 0$ from `smallCircleCenterS2 α`. -/
theorem dist_traceCurve_smallCircleS2_center {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hα0 : α ≠ 0) (t : ℝ) :
    dist (traceCurve (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) Set.univ
        (smallCircleS2 α) 0 t) (smallCircleCenterS2 α) = |Real.cot α| ∧
      0 < |Real.cot α| := by
  rw [dist_eq_norm]
  exact norm_traceCurve_smallCircleS2_sub_center hα hα0 t

end SphereTraceExamples

end Papers.arxiv_2510_10247
