module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Schäfer, Tino Ullrich, "Beyond
   Tchakaloff Quadrature: Positive Functionals, Frames and Widths", arXiv:2511.15425v1,
   https://arxiv.org/abs/2511.15425v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15425.ConvexHulls
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Continuous Frames, Orthonormal Discretization, and Frame Operators

Formalization of rank-one Hermitian outer products, real vs. scalar span dimensions of Hermitian
matrices, positive definite matrix square roots, orthonormal discretization of function systems,
continuous and discrete `μ`-frames in finite-dimensional Hilbert spaces, optimal frame bounds,
discrete scalability, and frame analysis/synthesis/frame operators under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_15425.rankOneOuter`, `finrank_real_span_eq_finrank_span_of_isHermitian`,
  `posDefSqrt`, `posDefInvSqrt`, `exists_pos_convex_sum_eq_of_mem_convexHull`.
* `Papers.arxiv_2511_15425.orthonormal_discretization_tfae`,
  `orthonormal_prob_discretization_tfae`.
* `Papers.arxiv_2511_15425.IsMuFrameWithBounds`, `IsMuFrame`, `IsParsevalMuFrame`,
  `lowerFrameBound`, `upperFrameBound`, `exists_optimal_frame_bounds`, `IsDiscreteParsevalSeq`,
  `IsDiscretelyScalable`, `isDiscretelyScalable_iff_nonneg`.
* `Papers.arxiv_2511_15425.muFrameAnalysis`, `muFrameSynthesis`, `muFrameOperator`,
  `muFrameMatrix`, `posDef_muFrameMatrix_of_isMuFrame`, `isMuFrameWithBounds_iff_loewner`,
  `isMuFrameWithBounds_iff_linearMap_loewner`, `orthonormal_iff_isParsevalMuFrame`.

## Source correspondence

* `arXiv:2511.15425v1`, Section 6 (`prop:discr_orth`, `eq:ortho_cond`, `rem:discr_orth`):
  `rankOneOuter`, `finrank_real_span_eq_finrank_span_of_isHermitian`, `posDefSqrt`, `posDefInvSqrt`,
  `exists_pos_convex_sum_eq_of_mem_convexHull`, `orthonormal_discretization_tfae`,
  `orthonormal_prob_discretization_tfae`.
* `arXiv:2511.15425v1`, Section 6 (`def:mu-frame`, `K1FS`, `def:discr_scalable`,
  `eq:spectral_frameop`, `lem:ortho_equiv_Pars`): `IsMuFrameWithBounds`, `IsMuFrame`,
  `IsParsevalMuFrame`, `lowerFrameBound`, `upperFrameBound`, `exists_optimal_frame_bounds`,
  `IsDiscreteParsevalSeq`, `IsDiscretelyScalable`, `isDiscretelyScalable_iff_nonneg`,
  `muFrameAnalysis`, `muFrameSynthesis`, `muFrameOperator`, `muFrameMatrix`,
  `isMuFrameWithBounds_iff_loewner`, `isMuFrameWithBounds_iff_linearMap_loewner`,
  `orthonormal_iff_isParsevalMuFrame`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15425

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology Function ComplexOrder Matrix MatrixOrder
  InnerProductSpace

/-! ### 1. Rank-One Outer Products, Hermitian Span Dimension, and Matrix Square Roots -/

section OuterProductAndSpan

private lemma mul_star_self_eq_norm_sq {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    z * star z = (‖z‖ ^ 2 : 𝕜) := by
  rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow]

private lemma star_mul_self_eq_norm_sq {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    star z * z = (‖z‖ ^ 2 : 𝕜) := by rw [mul_comm, mul_star_self_eq_norm_sq]

/-- Rank-one Hermitian outer product `v v^*` in `Matrix (Fin n) (Fin n) 𝕜`, with `(k, l)` entry
`v k * star (v l)`. -/
def rankOneOuter {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (v : Fin n → 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun k l ↦ v k * star (v l)

theorem rankOneOuter_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (v : Fin n → 𝕜) :
    rankOneOuter v = Matrix.of fun k l ↦ v k * star (v l) := by rw [rankOneOuter]

@[simp, grind =]
theorem rankOneOuter_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (v : Fin n → 𝕜) (k l : Fin n) :
    rankOneOuter v k l = v k * star (v l) := by rw [rankOneOuter, Matrix.of_apply]

theorem rankOneOuter_eq_vecMulVec {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (v : Fin n → 𝕜) :
    rankOneOuter v = Matrix.vecMulVec v (star v) := by ext k l; simp [Matrix.vecMulVec_apply]

theorem isHermitian_rankOneOuter {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (v : Fin n → 𝕜) :
    (rankOneOuter v).IsHermitian := by ext k l; simp [Matrix.conjTranspose_apply, mul_comm]

theorem posSemidef_rankOneOuter {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (v : Fin n → 𝕜) :
    (rankOneOuter v).PosSemidef := by
  rw [rankOneOuter_eq_vecMulVec]; exact Matrix.posSemidef_vecMulVec_self_star v

theorem rankOneOuter_smul {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) (v : Fin n → 𝕜) :
    rankOneOuter (c • v) = (‖c‖ ^ 2 : 𝕜) • rankOneOuter v := by
  ext k l; simp only [rankOneOuter_apply, Pi.smul_apply, smul_eq_mul, star_mul, Matrix.smul_apply]
  calc c * v k * (star (v l) * star c) = (c * star c) * (v k * star (v l)) := by ring
    _ = (‖c‖ ^ 2 : 𝕜) * (v k * star (v l)) := by rw [mul_star_self_eq_norm_sq]

theorem rankOneOuter_real_smul {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) (v : Fin n → 𝕜) :
    rankOneOuter ((r : 𝕜) • v) = (r ^ 2) • rankOneOuter v := by
  ext k l; simp only [rankOneOuter_apply, Pi.smul_apply, smul_eq_mul, star_mul, RCLike.star_def,
    RCLike.conj_ofReal, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]; push_cast; ring

theorem trace_rankOneOuter {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (v : Fin n → 𝕜) :
    (rankOneOuter v).trace = ∑ k, (‖v k‖ ^ 2 : 𝕜) := by
  simp only [Matrix.trace, Matrix.diag, rankOneOuter_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_star_self_eq_norm_sq (v k)

theorem mulVec_rankOneOuter {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (v u : Fin n → 𝕜) :
    rankOneOuter v *ᵥ u = (∑ l, u l * star (v l)) • v := by
  ext k; simp only [Matrix.mulVec, dotProduct, rankOneOuter_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem dotProduct_rankOneOuter_mulVec {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (v u : Fin n → 𝕜) :
    star u ⬝ᵥ (rankOneOuter v *ᵥ u) = (‖∑ l, u l * star (v l)‖ ^ 2 : 𝕜) := by
  rw [mulVec_rankOneOuter, dotProduct_smul, smul_eq_mul]
  have hsum : star u ⬝ᵥ v = star (∑ l, u l * star (v l)) := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  rw [hsum, mul_star_self_eq_norm_sq]

theorem dotProduct_rankOneOuter_mulVec_euclid {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (v u : EuclideanSpace 𝕜 (Fin n)) :
    star u.ofLp ⬝ᵥ (rankOneOuter v.ofLp *ᵥ u.ofLp) = (‖⟪u, v⟫_𝕜‖ ^ 2 : 𝕜) := by
  rw [dotProduct_rankOneOuter_mulVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; congr 2
  have hstar : star (∑ l, u.ofLp l * star (v.ofLp l)) = ∑ l, v.ofLp l * star u.ofLp l := by
    simp only [star_sum, star_mul, star_star, Pi.star_apply]
  rw [← norm_star, hstar]

theorem mul_rankOneOuter_conjTranspose {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (v : Fin n → 𝕜) :
    A * rankOneOuter v * Aᴴ = rankOneOuter (A *ᵥ v) := by
  ext i j; simp only [Matrix.mul_apply, rankOneOuter_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem hermitian_mul_rankOneOuter_mul {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (v : Fin n → 𝕜) :
    A * rankOneOuter v * A = rankOneOuter (A *ᵥ v) := by
  conv_lhs => rhs; rw [← hA.eq]
  exact mul_rankOneOuter_conjTranspose A v

/-- Real and `𝕜` span dimensions coincide for any set of Hermitian matrices. -/
theorem finrank_real_span_eq_finrank_span_of_isHermitian {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (S : Set (Matrix (Fin n) (Fin n) 𝕜)) (hS : ∀ A ∈ S, A.IsHermitian) :
    Module.finrank ℝ (Submodule.span ℝ S) = Module.finrank 𝕜 (Submodule.span 𝕜 S) := by
  let V_R : Submodule ℝ (Matrix (Fin n) (Fin n) 𝕜) := Submodule.span ℝ S
  let V_K : Submodule 𝕜 (Matrix (Fin n) (Fin n) 𝕜) := Submodule.span 𝕜 S
  have hV_R_herm : ∀ B ∈ V_R, B.IsHermitian := fun B hB ↦
    Submodule.span_induction (fun A hA ↦ hS A hA) Matrix.isHermitian_zero
      (fun _ _ _ _ h1 h2 ↦ h1.add h2) (fun r A _ hA ↦ by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]) hB
  let b := Module.finBasis ℝ V_R
  let m := Module.finrank ℝ V_R
  let B : Fin m → Matrix (Fin n) (Fin n) 𝕜 := fun j ↦ b j
  let bK : Fin m → V_K := fun i ↦ ⟨B i, Submodule.span_subset_span ℝ 𝕜 S (b i).2⟩
  have hbK_span : ⊤ ≤ Submodule.span 𝕜 (Set.range bK) := by
    rintro ⟨A, hA⟩ _
    have hsub : V_K ≤ (Submodule.span 𝕜 (Set.range bK)).map V_K.subtype := by
      refine Submodule.span_le.mpr fun A₀ hA₀ ↦ ?_
      have hA₀R : A₀ ∈ V_R := Submodule.subset_span hA₀
      have hrepr := congrArg Subtype.val (b.sum_repr ⟨A₀, hA₀R⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hrepr
      refine ⟨∑ i, (b.repr ⟨A₀, hA₀R⟩ i : 𝕜) • bK i,
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
      simp only [map_sum, Submodule.subtype_apply, bK, B, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      exact hrepr
    obtain ⟨u, hu, hu_eq⟩ := Submodule.mem_map.mp (hsub hA)
    exact (Subtype.ext hu_eq : u = ⟨A, hA⟩) ▸ hu
  have hreal_li (g : Fin m → ℝ) (hg : (∑ j, (g j : 𝕜) • B j) = 0) (i : Fin m) : g i = 0 := by
    refine (Fintype.linearIndependent_iff.mp b.linearIndependent) g (Subtype.ext ?_) i
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero,
      RCLike.real_smul_eq_coe_smul (K := 𝕜)]; exact hg
  have hbK_li : LinearIndependent 𝕜 bK := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hsum0 : (∑ j, c j • B j) = 0 := by simpa [bK] using congrArg Subtype.val hc
    have hstar : (∑ j, star (c j) • B j) = 0 := by
      have hcstar := congrArg Matrix.conjTranspose hsum0
      simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_zero] at hcstar
      simpa only [B, fun j ↦ (hV_R_herm (b j) (b j).2).eq] using hcstar
    have hre0 : RCLike.re (c i) = 0 := by
      have hadd : (∑ j, ((2 * RCLike.re (c j) : ℝ) : 𝕜) • B j) = 0 := by
        have h1 : (∑ j, (c j + star (c j)) • B j) = 0 := by
          simp_rw [add_smul, Finset.sum_add_distrib, hsum0, hstar, add_zero]
        rw [← h1]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1; apply RCLike.ext <;> simp [two_mul]
      linarith [hreal_li (fun j ↦ 2 * RCLike.re (c j)) hadd i]
    have him0 : RCLike.im (c i) = 0 := by
      rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI0 | hI1
      · exact RCLike.im_eq_zero hI0 (c i)
      · have hsub : (∑ j, ((2 * RCLike.im (c j) : ℝ) : 𝕜) • B j) = 0 := by
          have h1 : (-RCLike.I : 𝕜) • (∑ j, (c j - star (c j)) • B j) = 0 := by
            simp_rw [sub_smul, Finset.sum_sub_distrib, hsum0, hstar, sub_zero, smul_zero]
          rw [Finset.smul_sum] at h1; rw [← h1]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul]; congr 1
          apply RCLike.ext <;> simp [RCLike.mul_re, RCLike.mul_im, RCLike.I_re, hI1, two_mul]
        linarith [hreal_li (fun j ↦ 2 * RCLike.im (c j)) hsub i]
    exact RCLike.ext (by simpa using hre0) (by simpa using him0)
  exact (Module.finrank_eq_card_basis (Module.Basis.mk hbK_li hbK_span)).trans
    (Fintype.card_fin m) |>.symm

theorem finrank_real_span_rankOneOuter_eq {Ω : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (v : Ω → Fin n → 𝕜) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun ω ↦ rankOneOuter (v ω))) =
      Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range fun ω ↦ rankOneOuter (v ω))) := by
  refine finrank_real_span_eq_finrank_span_of_isHermitian _ ?_
  rintro _ ⟨ω, rfl⟩; exact isHermitian_rankOneOuter (v ω)

theorem finrank_span_rankOneOuter_eq_finrank_span_prod {Ω : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (φ : Fin n → Ω → 𝕜) :
    Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ k ω))) =
      Module.finrank 𝕜 (Submodule.span 𝕜
        {f : Ω → 𝕜 | ∃ k l : Fin n, f = fun ω ↦ φ k ω * star (φ l ω)}) := by
  let e : Fin (n * n) ≃ Fin n × Fin n := finProdFinEquiv.symm
  let g : Fin (n * n) → Ω → 𝕜 := fun p ω ↦ φ (e p).1 ω * star (φ (e p).2 ω)
  have hset : Set.range g = {f : Ω → 𝕜 | ∃ k l : Fin n, f = fun ω ↦ φ k ω * star (φ l ω)} := by
    ext f; exact ⟨fun ⟨p, hp⟩ ↦ ⟨(e p).1, (e p).2, hp.symm⟩,
      fun ⟨k, l, hkl⟩ ↦ ⟨e.symm (k, l), by simp [g, hkl]⟩⟩
  rw [← hset, column_rank g]
  let L : Matrix (Fin n) (Fin n) 𝕜 ≃ₗ[𝕜] (Fin (n * n) → 𝕜) :=
    { toFun := fun M p ↦ M (e p).1 (e p).2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun v ↦ Matrix.of fun k l ↦ v (e.symm (k, l)),
      left_inv := fun A ↦ by ext k l; simp, right_inv := fun v ↦ by ext p; simp }
  have himg : (Submodule.span 𝕜
      (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ k ω))).map L.toLinearMap =
      Submodule.span 𝕜 (Set.range fun x : Ω ↦ fun j : Fin (n * n) ↦ g j x) := by
    rw [LinearMap.map_span, ← Set.range_comp]; rfl
  rw [← himg]; exact (L.finrank_map_eq _).symm

theorem finrank_real_span_rankOneOuter_eq_finrank_span_prod {Ω : Type*} {n : ℕ} {𝕜 : Type*}
    [RCLike 𝕜] (φ : Fin n → Ω → 𝕜) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ k ω))) =
      Module.finrank 𝕜 (Submodule.span 𝕜
        {f : Ω → 𝕜 | ∃ k l : Fin n, f = fun ω ↦ φ k ω * star (φ l ω)}) :=
  (finrank_real_span_rankOneOuter_eq _).trans (finrank_span_rankOneOuter_eq_finrank_span_prod φ)

/-- Positive square root `F^{1/2}` of a positive definite Hermitian matrix `F`. -/
noncomputable def posDefSqrt {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef) : Matrix (Fin n) (Fin n) 𝕜 :=
  hF.isHermitian.cfc Real.sqrt

/-- Inverse positive square root `F^{-1/2}` of a positive definite Hermitian matrix `F`. -/
noncomputable def posDefInvSqrt {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef) : Matrix (Fin n) (Fin n) 𝕜 :=
  hF.isHermitian.cfc (fun t ↦ (Real.sqrt t)⁻¹)

private lemma cfc_hermitian {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {F : Matrix (Fin n) (Fin n) 𝕜}
    (hF : F.IsHermitian) (f : ℝ → ℝ) : (hF.cfc f).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose,
    ← Matrix.star_eq_conjTranspose, star_star, mul_assoc]
  congr 2; ext i j; simp [Matrix.diagonal_apply, RCLike.star_def]

private lemma cfc_mul_cfc {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {F : Matrix (Fin n) (Fin n) 𝕜}
    (hF : F.IsHermitian) (f g : ℝ → ℝ) : hF.cfc f * hF.cfc g = hF.cfc (fun t ↦ f t * g t) := by
  rw [Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc,
    ← map_mul (Unitary.conjStarAlgAut 𝕜 (Matrix (Fin n) (Fin n) 𝕜) hF.eigenvectorUnitary)]
  congr 1; rw [Matrix.diagonal_mul_diagonal]; ext i j
  simp [Matrix.diagonal_apply, RCLike.ofReal_mul]

private lemma cfc_congr_eigenvalues {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {F : Matrix (Fin n) (Fin n) 𝕜}
    (hF : F.IsHermitian) {f g : ℝ → ℝ} (hfg : ∀ i, f (hF.eigenvalues i) = g (hF.eigenvalues i)) :
    hF.cfc f = hF.cfc g := by
  rw [Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc]
  congr 1; ext i j; simp [Matrix.diagonal_apply, hfg]

private lemma cfc_one {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {F : Matrix (Fin n) (Fin n) 𝕜}
    (hF : F.IsHermitian) : hF.cfc (fun _ ↦ 1) = 1 := by
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hd : Matrix.diagonal (RCLike.ofReal ∘ (fun _ : ℝ ↦ (1 : ℝ)) ∘ hF.eigenvalues) =
      (1 : Matrix (Fin n) (Fin n) 𝕜) := by ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hd, mul_one, ← Unitary.coe_star, Unitary.coe_mul_star_self]

private lemma cfc_id {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {F : Matrix (Fin n) (Fin n) 𝕜}
    (hF : F.IsHermitian) : hF.cfc id = F := by (conv_rhs => rw [hF.spectral_theorem]); rfl

private lemma cfc_quad_eq {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {F : Matrix (Fin n) (Fin n) 𝕜}
    (hF : F.IsHermitian) (f : ℝ → ℝ) (v : Fin n → 𝕜) :
    star v ⬝ᵥ (hF.cfc f *ᵥ v) =
      ∑ i, ((f (hF.eigenvalues i) * ‖((hF.eigenvectorUnitary : Matrix _ _ 𝕜)ᴴ *ᵥ v) i‖ ^ 2 : ℝ) :
        𝕜) := by
  let U : Matrix (Fin n) (Fin n) 𝕜 := hF.eigenvectorUnitary
  let u : Fin n → 𝕜 := Uᴴ *ᵥ v
  have hstar_u : star u = star v ᵥ* U := by
    dsimp [u]; rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  change star v ⬝ᵥ ((U * Matrix.diagonal (RCLike.ofReal ∘ f ∘ hF.eigenvalues) * Uᴴ) *ᵥ v) =
    ∑ i, ((f (hF.eigenvalues i) * ‖u i‖ ^ 2 : ℝ) : 𝕜)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hstar_u]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc star (u i) * ((f (hF.eigenvalues i) : 𝕜) * u i)
      = (f (hF.eigenvalues i) : 𝕜) * (star (u i) * u i) := by ring
    _ = ((f (hF.eigenvalues i) * ‖u i‖ ^ 2 : ℝ) : 𝕜) := by
      rw [star_mul_self_eq_norm_sq, RCLike.ofReal_mul, RCLike.ofReal_pow]

private lemma cfc_posDef {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {F : Matrix (Fin n) (Fin n) 𝕜}
    (hF : F.IsHermitian) {f : ℝ → ℝ} (hf : ∀ i, 0 < f (hF.eigenvalues i)) :
    (hF.cfc f).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (cfc_hermitian hF f) fun v hv ↦ ?_
  let U : Matrix (Fin n) (Fin n) 𝕜 := hF.eigenvectorUnitary
  let u : Fin n → 𝕜 := Uᴴ *ᵥ v
  have hU_mul : U * Uᴴ = 1 := by simp [U, ← Matrix.star_eq_conjTranspose]
  have hu_ne : u ≠ 0 := fun hu0 ↦ hv <| by
    calc v = (U * Uᴴ) *ᵥ v := by rw [hU_mul, Matrix.one_mulVec]
      _ = U *ᵥ u := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hu0, Matrix.mulVec_zero]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu_ne
  have hi₀_pos : 0 < ‖u i₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (by simpa using hi₀))
  rw [cfc_quad_eq hF f v, ← map_sum (algebraMap ℝ 𝕜), RCLike.algebraMap_eq_ofReal, RCLike.pos_iff,
    RCLike.ofReal_re]
  exact ⟨Finset.sum_pos' (fun i _ ↦ mul_nonneg (hf i).le (sq_nonneg ‖u i‖))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hf i₀) hi₀_pos⟩, by simp⟩

theorem isHermitian_posDefSqrt {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {F : Matrix (Fin n) (Fin n) 𝕜}
    (hF : F.PosDef) : (posDefSqrt hF).IsHermitian := cfc_hermitian hF.isHermitian Real.sqrt

theorem posDef_posDefSqrt {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {F : Matrix (Fin n) (Fin n) 𝕜}
    (hF : F.PosDef) : (posDefSqrt hF).PosDef :=
  cfc_posDef hF.isHermitian fun i ↦ Real.sqrt_pos.mpr (hF.eigenvalues_pos i)

theorem isHermitian_posDefInvSqrt {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {F : Matrix (Fin n) (Fin n) 𝕜}
    (hF : F.PosDef) : (posDefInvSqrt hF).IsHermitian := cfc_hermitian hF.isHermitian _

theorem posDef_posDefInvSqrt {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {F : Matrix (Fin n) (Fin n) 𝕜}
    (hF : F.PosDef) : (posDefInvSqrt hF).PosDef :=
  cfc_posDef hF.isHermitian fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hF.eigenvalues_pos i))

theorem posDefSqrt_mul_posDefSqrt {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {F : Matrix (Fin n) (Fin n) 𝕜}
    (hF : F.PosDef) : posDefSqrt hF * posDefSqrt hF = F := by
  rw [posDefSqrt, cfc_mul_cfc]
  exact (cfc_congr_eigenvalues hF.isHermitian fun i ↦
    Real.mul_self_sqrt (hF.eigenvalues_pos i).le).trans (cfc_id hF.isHermitian)

theorem posDefSqrt_mul_posDefInvSqrt {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef) : posDefSqrt hF * posDefInvSqrt hF = 1 := by
  rw [posDefSqrt, posDefInvSqrt, cfc_mul_cfc]
  exact (cfc_congr_eigenvalues hF.isHermitian fun i ↦
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (hF.eigenvalues_pos i)).ne').trans (cfc_one hF.isHermitian)

theorem posDefInvSqrt_mul_posDefSqrt {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef) : posDefInvSqrt hF * posDefSqrt hF = 1 := by
  rw [posDefSqrt, posDefInvSqrt, cfc_mul_cfc]
  exact (cfc_congr_eigenvalues hF.isHermitian fun i ↦
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (hF.eigenvalues_pos i)).ne').trans (cfc_one hF.isHermitian)

theorem posDefInvSqrt_mul_self_mul_posDefInvSqrt {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef) :
    posDefInvSqrt hF * F * posDefInvSqrt hF = 1 := by
  conv_lhs => lhs; rhs; rw [← posDefSqrt_mul_posDefSqrt hF]
  rw [← mul_assoc, posDefInvSqrt_mul_posDefSqrt, one_mul, posDefSqrt_mul_posDefInvSqrt]

theorem posDefSqrt_mul_one_mul_posDefSqrt {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef) :
    posDefSqrt hF * 1 * posDefSqrt hF = F := by rw [mul_one, posDefSqrt_mul_posDefSqrt]

theorem posDef_frame_bounds {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {F : Matrix (Fin n) (Fin n) 𝕜} (hF : F.PosDef) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ v : EuclideanSpace 𝕜 (Fin n),
      A * ‖v‖ ^ 2 ≤ RCLike.re (star v.ofLp ⬝ᵥ (F *ᵥ v.ofLp)) ∧
      RCLike.re (star v.ofLp ⬝ᵥ (F *ᵥ v.ofLp)) ≤ B * ‖v‖ ^ 2 := by
  cases n with
  | zero => refine ⟨1, 1, zero_lt_one, le_rfl, fun v ↦ by rw [Subsingleton.elim v 0]; simp⟩
  | succ m =>
    let A := Finset.univ.inf' Finset.univ_nonempty hF.isHermitian.eigenvalues
    let B := Finset.univ.sup' Finset.univ_nonempty hF.isHermitian.eigenvalues
    refine ⟨A, B, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hF.eigenvalues_pos i,
      (Finset.inf'_le _ (Finset.mem_univ 0)).trans (Finset.le_sup' _ (Finset.mem_univ 0)),
      fun v ↦ ?_⟩
    let u : Fin (m + 1) → 𝕜 := (hF.isHermitian.eigenvectorUnitary : Matrix _ _ 𝕜)ᴴ *ᵥ v.ofLp
    have hquad : RCLike.re (star v.ofLp ⬝ᵥ (F *ᵥ v.ofLp)) =
        ∑ i, hF.isHermitian.eigenvalues i * ‖u i‖ ^ 2 := by
      conv_lhs => rw [← cfc_id hF.isHermitian]
      rw [cfc_quad_eq hF.isHermitian id v.ofLp, ← map_sum (algebraMap ℝ 𝕜),
        RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re]; rfl
    have hnorm_u : ∑ i, ‖u i‖ ^ 2 = ‖v‖ ^ 2 := by
      have h1 := cfc_quad_eq hF.isHermitian (fun _ ↦ 1) v.ofLp
      rw [cfc_one hF.isHermitian, Matrix.one_mulVec, dotProduct_comm,
        ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow] at h1
      have h2 := RCLike.ofReal_injective (h1.trans (by
        rw [← map_sum (algebraMap ℝ 𝕜), RCLike.algebraMap_eq_ofReal]))
      simpa [u] using h2.symm
    rw [hquad]; refine ⟨?_, ?_⟩
    · calc A * ‖v‖ ^ 2 = ∑ i, A * ‖u i‖ ^ 2 := by rw [← Finset.mul_sum, hnorm_u]
        _ ≤ ∑ i, hF.isHermitian.eigenvalues i * ‖u i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)
    · calc ∑ i, hF.isHermitian.eigenvalues i * ‖u i‖ ^ 2 ≤ ∑ i, B * ‖u i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ i)) (sq_nonneg _)
        _ = B * ‖v‖ ^ 2 := by rw [← Finset.mul_sum, hnorm_u]

private lemma sum_update_half {M : Type*} [AddCommMonoid M] [Module ℝ M] {m : ℕ}
    (g : Fin m → M) (w : Fin m → ℝ) (i₀ : Fin m) :
    (∑ j : Fin m, Function.update w i₀ (w i₀ / 2) j • g j) + (w i₀ / 2) • g i₀ =
      ∑ j : Fin m, w j • g j := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀),
    ← Finset.sum_erase_add _ (fun j ↦ w j • g j) (Finset.mem_univ i₀),
    Function.update_self, add_assoc, ← add_smul, add_halves]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma pad_pos_convex_sum {Ω E : Type*} [AddCommGroup E] [Module ℝ E] (f : Ω → E) {y : E}
    {r : ℕ} (hr : 0 < r) (x₁ : Fin r → Ω) (w₁ : Fin r → ℝ) (hw₁_pos : ∀ i, 0 < w₁ i)
    (hw₁_sum : ∑ i, w₁ i = 1) (hw₁_vec : ∑ i, w₁ i • f (x₁ i) = y) {M : ℕ} (hM : r ≤ M) :
    ∃ (x : Fin M → Ω) (w : Fin M → ℝ),
      (∀ j, 0 < w j) ∧ (∑ j, w j = 1) ∧ (∑ j, w j • f (x j) = y) := by
  classical
  induction M, hM using Nat.le_induction with
  | base => exact ⟨x₁, w₁, hw₁_pos, hw₁_sum, hw₁_vec⟩
  | succ m hm ih =>
    obtain ⟨x, w, hw_pos, hw_sum, hw_vec⟩ := ih
    let i₀ : Fin m := ⟨0, hr.trans_le hm⟩
    refine ⟨Fin.snoc x (x i₀), Fin.snoc (Function.update w i₀ (w i₀ / 2)) (w i₀ / 2),
      fun j ↦ ?_, ?_, ?_⟩
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
      · rw [Fin.snoc_castSucc]
        by_cases hi : i = i₀
        · subst hi; rw [Function.update_self]; exact half_pos (hw_pos i₀)
        · rw [Function.update_of_ne hi]; exact hw_pos i
      · rw [Fin.snoc_last]; exact half_pos (hw_pos i₀)
    · rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
      simpa [smul_eq_mul] using (sum_update_half (fun _ ↦ (1 : ℝ)) w i₀).trans (by simp [hw_sum])
    · rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact (sum_update_half (fun j ↦ f (x j)) w i₀).trans hw_vec

/-- Any point in `convexHull ℝ (Set.range f)` can be written as a strictly positive convex
combination of `M` points of `Set.range f` whenever `M ≥ dim_ℝ span_ℝ (range f) + 1`. -/
theorem exists_pos_convex_sum_eq_of_mem_convexHull {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Ω → E) [FiniteDimensional ℝ (Submodule.span ℝ (Set.range f))]
    {y : E} (hy : y ∈ convexHull ℝ (Set.range f))
    {M : ℕ} (hM : Module.finrank ℝ (Submodule.span ℝ (Set.range f)) + 1 ≤ M) :
    ∃ (x : Fin M → Ω) (w : Fin M → ℝ),
      (∀ j, 0 < w j) ∧ (∑ j, w j = 1) ∧ (∑ j, w j • f (x j) = y) := by
  obtain ⟨ι, _, z, w, hzM, haff, hw_pos, hw_sum, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hy
  let zS : ι → Submodule.span ℝ (Set.range f) := fun i ↦ ⟨z i, Submodule.subset_span (hzM ⟨i, rfl⟩)⟩
  have haff_S : AffineIndependent ℝ zS :=
    AffineIndependent.of_comp (Submodule.span ℝ (Set.range f)).subtype.toAffineMap haff
  have hr_pos : 0 < Fintype.card ι := by
    by_contra h; have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
    simp at hw_sum
  have : Nonempty ι := Fintype.card_pos_iff.mp hr_pos
  have hr_le : Fintype.card ι ≤ M := by
    have hle := haff_S.card_le_finrank_succ
    have hdir : Module.finrank ℝ (vectorSpan ℝ (Set.range zS)) ≤
        Module.finrank ℝ (Submodule.span ℝ (Set.range f)) :=
      (Submodule.finrank_mono (le_top : vectorSpan ℝ (Set.range zS) ≤ ⊤)).trans_eq (finrank_top _ _)
    omega
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  choose pts hpts using fun j : Fin (Fintype.card ι) ↦ hzM ⟨e j, rfl⟩
  refine pad_pos_convex_sum f hr_pos pts (w ∘ e) (fun j ↦ hw_pos (e j))
    ((Equiv.sum_comp e w).trans hw_sum) ?_ hr_le
  calc ∑ j, (w ∘ e) j • f (pts j) = ∑ j, w (e j) • z (e j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hpts j]; rfl
    _ = y := (Equiv.sum_comp e fun i ↦ w i • z i).trans hsum

end OuterProductAndSpan

/-! ### 2. Orthonormal Discretization -/

section OrthonormalDiscretization

private def matrixEquivPi (n : ℕ) (𝕜 : Type*) [Semiring 𝕜] :
    Matrix (Fin n) (Fin n) 𝕜 ≃ₗ[𝕜] (Fin n × Fin n → 𝕜) :=
  { toFun := fun A p ↦ A p.1 p.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    invFun := fun v ↦ Matrix.of fun k l ↦ v (k, l), left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl }

@[simp] private lemma matrixEquivPi_apply (n : ℕ) (𝕜 : Type*) [Semiring 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (p : Fin n × Fin n) : matrixEquivPi n 𝕜 A p = A p.1 p.2 := rfl

private lemma memLp_finset_sum_dirac {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → Ω) {E : Type*} [NormedAddCommGroup E]
    (f : Ω → E) (p : ℝ≥0∞) :
    MemLp f p (∑ j ∈ s, ENNReal.ofReal (w j) • Measure.dirac (x j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [memLp_measure_zero]
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs]
    exact MemLp.add_measure ((memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top) ih

private lemma memLp_star_of_memLp {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {μ : Measure Ω} {f : Ω → 𝕜} {p : ℝ≥0∞} (hf : MemLp f p μ) :
    MemLp (fun ω ↦ star (f ω)) p μ :=
  hf.of_le_mul (c := 1) (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ by rw [norm_star, one_mul])

private lemma pad_fin_weights {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    {k N : ℕ} (hk_pos : 0 < k) (hk_le : k ≤ N) (x₀ : Fin k → Ω) (w₀ : Fin k → ℝ)
    (hw₀ : ∀ i, 0 ≤ w₀ i) (Φ : Ω → E) :
    ∃ (x : Fin N → Ω) (w : Fin N → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j : Fin N, w j = ∑ i : Fin k, w₀ i) ∧
      (∑ j : Fin N, w j • Φ (x j) = ∑ i : Fin k, w₀ i • Φ (x₀ i)) := by
  let ω₀ := x₀ ⟨0, hk_pos⟩
  induction N, hk_le using Nat.le_induction with
  | base => exact ⟨x₀, w₀, hw₀, rfl, rfl⟩
  | succ m _ ih =>
    obtain ⟨x, w, hw, hsum, hvec⟩ := ih
    refine ⟨Fin.snoc x ω₀, Fin.snoc w 0, fun j ↦ ?_,
      by rw [Fin.sum_univ_castSucc, ← hsum]; simp,
      by rw [Fin.sum_univ_castSucc, ← hvec]; simp⟩
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · rw [Fin.snoc_castSucc]; exact hw i
    · rw [Fin.snoc_last]

private lemma finrank_real_span_range_prod_eq {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (φ : Fin n → Ω → 𝕜) :
    Module.finrank ℝ (Submodule.span ℝ
      (Set.range fun ω : Ω ↦ (fun p : Fin n × Fin n ↦ φ p.1 ω * star (φ p.2 ω)))) =
    Module.finrank 𝕜 (Submodule.span 𝕜
      {f : Ω → 𝕜 | ∃ k l : Fin n, f = fun ω ↦ φ k ω * star (φ l ω)}) := by
  let Φ : Ω → (Fin n × Fin n → 𝕜) := fun ω p ↦ φ p.1 ω * star (φ p.2 ω)
  have himg : ((matrixEquivPi n 𝕜).restrictScalars ℝ).toLinearMap ''
      (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ k ω)) = Set.range Φ := by
    ext v; exact ⟨fun ⟨_, ⟨ω, h1⟩, h2⟩ ↦ ⟨ω, h2.symm ▸ h1 ▸ rfl⟩,
      fun ⟨ω, hω⟩ ↦ ⟨rankOneOuter (fun k ↦ φ k ω), ⟨ω, rfl⟩, hω⟩⟩
  have hmap : (Submodule.span ℝ (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ k ω))).map
      ((matrixEquivPi n 𝕜).restrictScalars ℝ).toLinearMap = Submodule.span ℝ (Set.range Φ) := by
    rw [LinearMap.map_span, himg]
  rw [← hmap, ((matrixEquivPi n 𝕜).restrictScalars ℝ).finrank_map_eq]
  exact finrank_real_span_rankOneOuter_eq_finrank_span_prod φ

private lemma integral_sum_dirac_prod {Ω 𝕜 : Type*} [RCLike 𝕜] {n M : ℕ}
    (φ : Fin n → Ω → 𝕜) (ν : Fin M → ℝ) (hν : ∀ j, 0 ≤ ν j) (x : Fin M → Ω)
    (v : Fin M → Matrix (Fin n) (Fin n) 𝕜)
    (hx : ∀ j, rankOneOuter (fun k ↦ φ k (x j)) = v j) (k l : Fin n) :
    (∫ ω, φ k ω * star (φ l ω) ∂
      (∑ j : Fin M, ENNReal.ofReal (ν j) • @Measure.dirac Ω ⊤ (x j))) =
      (∑ j : Fin M, ν j • v j) k l := by
  let _ : MeasurableSpace Ω := ⊤
  have : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin M)),
      Integrable (fun ω ↦ φ k ω * star (φ l ω))
        (ENNReal.ofReal (ν j) • Measure.dirac (x j)) := fun j _ ↦
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure hint_j]
  simp only [Matrix.sum_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_measure, integral_dirac (fun ω ↦ φ k ω * star (φ l ω)) (x j),
    ENNReal.toReal_ofReal (hν j), RCLike.real_smul_eq_coe_mul]
  congr 1
  simpa [rankOneOuter_apply] using congrArg (fun A : Matrix (Fin n) (Fin n) 𝕜 ↦ A k l) (hx j)

private lemma integral_prod_pi_eq_one {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} {φ : Fin n → Ω → 𝕜} (hmem : ∀ k, MemLp (φ k) 2 μ)
    (horth : ∀ k l : Fin n, (∫ ω, φ k ω * star (φ l ω) ∂μ) = if k = l then 1 else 0) :
    Integrable (fun ω (p : Fin n × Fin n) ↦ φ p.1 ω * star (φ p.2 ω)) μ ∧
      (∫ ω, (fun p : Fin n × Fin n ↦ φ p.1 ω * star (φ p.2 ω)) ∂μ) = matrixEquivPi n 𝕜 1 := by
  have hint_q (q : Fin n × Fin n) : Integrable (fun ω ↦ φ q.1 ω * star (φ q.2 ω)) μ :=
    (hmem q.1).integrable_mul (memLp_star_of_memLp (hmem q.2))
  refine ⟨MeasureTheory.integrable_pi_iff.mpr hint_q, funext fun p ↦ ?_⟩
  rw [MeasureTheory.eval_integral (f := fun ω q ↦ φ q.1 ω * star (φ q.2 ω)) hint_q p,
    horth p.1 p.2, matrixEquivPi_apply, Matrix.one_apply]

/-- **Orthonormal discretization**: for any function family `φ : Fin n → Ω → 𝕜`, membership of
`I_n` in the conic hull of `{ω ↦ (φ_k(ω) conj(φ_l(ω)))}_{k,l}` is equivalent to existence of
an orthonormalizing positive measure `μ` on `Ω` and to existence of a finite discrete
orthonormalizing rule supported on `N = dim_𝕜 span_𝕜 {φ_k conj(φ_l)}` points. -/
theorem orthonormal_discretization_tfae {Ω : Type*} {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (φ : Fin n → Ω → 𝕜) :
    let N := Module.finrank 𝕜 (Submodule.span 𝕜
      {f : Ω → 𝕜 | ∃ k l : Fin n, f = fun ω ↦ φ k ω * star (φ l ω)})
    List.TFAE [
      (1 : Matrix (Fin n) (Fin n) 𝕜) ∈
        coneHull (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ k ω)),
      ∃ (m : MeasurableSpace Ω) (μ : @Measure Ω m),
        (∀ k, MemLp (φ k) 2 μ) ∧
        ∀ k l : Fin n, (∫ ω, φ k ω * star (φ l ω) ∂μ) = if k = l then 1 else 0,
      ∃ (x : Fin N → Ω) (w : Fin N → ℝ),
        (∀ j, 0 ≤ w j) ∧
        ∀ k l : Fin n,
          (∑ j : Fin N, (w j : 𝕜) * (φ k (x j) * star (φ l (x j)))) = if k = l then 1 else 0
    ] := by
  let N := Module.finrank 𝕜 (Submodule.span 𝕜
    {f : Ω → 𝕜 | ∃ k l : Fin n, f = fun ω ↦ φ k ω * star (φ l ω)})
  tfae_have 1 → 2 := by
    intro h1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨⊤, 0, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
    · have hne : (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ k ω)).Nonempty := by
        by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, mem_coneHull_iff] at h1
        have h0 : (1 : Matrix (Fin n) (Fin n) 𝕜) ∈ Submodule.span ℝ (∅ : Set _) :=
          PointedCone.hull_le_span ℝ _ h1
        rw [Submodule.span_empty, Submodule.mem_bot] at h0
        simpa using congrArg (fun M : Matrix (Fin n) (Fin n) 𝕜 ↦ M ⟨0, hn⟩ ⟨0, hn⟩) h0
      obtain ⟨M, _, ν, v, hν, hv_mem, hv_sum⟩ := (mem_coneHull_iff_exists_sum_fin hne).mp h1
      choose x hx using hv_mem
      let m : MeasurableSpace Ω := ⊤
      have : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
      let μ : @Measure Ω m := ∑ j : Fin M, ENNReal.ofReal (ν j) • @Measure.dirac Ω ⊤ (x j)
      refine ⟨m, μ, fun k ↦ memLp_finset_sum_dirac Finset.univ ν x (φ k) 2, fun k l ↦ ?_⟩
      rw [integral_sum_dirac_prod φ ν hν x v hx k l, hv_sum, Matrix.one_apply]
  tfae_have 2 → 3 := by
    rintro ⟨m, μ, hmem, horth⟩
    let Φ : Ω → (Fin n × Fin n → 𝕜) := fun ω p ↦ φ p.1 ω * star (φ p.2 ω)
    obtain ⟨hint_Φ, hint_eq⟩ := integral_prod_pi_eq_one hmem horth
    have hmem_cone : matrixEquivPi n 𝕜 1 ∈ coneHull (Set.range Φ) := by
      rw [← intConeHull_eq_coneHull, intConeHull_def]
      exact ⟨Ω, m, μ, Φ, fun ω ↦ ⟨ω, rfl⟩, hint_Φ, hint_eq⟩
    obtain ⟨k, hk_le, w₀, v, hw₀, hv_mem, hv_sum⟩ := caratheodory_coneHull hmem_cone
    rw [finrank_real_span_range_prod_eq φ] at hk_le
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have h10 : matrixEquivPi n 𝕜 1 = 0 := hv_sum.symm
      have hn0 : n = 0 := by
        by_contra hne; have hpos : 0 < n := Nat.pos_of_ne_zero hne
        simpa using congrArg (fun f : Fin n × Fin n → 𝕜 ↦ f (⟨0, hpos⟩, ⟨0, hpos⟩)) h10
      subst hn0
      have hN0 : N = 0 := by
        change Module.finrank 𝕜 _ = 0
        rw [← finrank_span_rankOneOuter_eq_finrank_span_prod φ]
        exact Submodule.finrank_eq_zero.mpr <| eq_bot_iff.mpr fun A _ ↦
          Matrix.ext fun i ↦ Fin.elim0 i
      exact ⟨Fin.elim0 ∘ Fin.cast hN0, 0, fun j ↦ Fin.elim0 (Fin.cast hN0 j), fun k ↦ Fin.elim0 k⟩
    · choose x₀ hx₀ using hv_mem
      obtain ⟨x, w, hw, -, hw_sum⟩ := pad_fin_weights hk_pos hk_le x₀ w₀ hw₀ Φ
      have hsum_eq : ∑ j : Fin N, w j • Φ (x j) = matrixEquivPi n 𝕜 1 :=
        hw_sum.trans ((Finset.sum_congr rfl fun i _ ↦ by rw [hx₀ i]).trans hv_sum)
      refine ⟨x, w, hw, fun k l ↦ ?_⟩
      simpa only [Finset.sum_apply, Pi.smul_apply, Φ, RCLike.real_smul_eq_coe_mul,
        matrixEquivPi_apply, Matrix.one_apply] using
        congrArg (fun f : Fin n × Fin n → 𝕜 ↦ f (k, l)) hsum_eq
  tfae_have 3 → 1 := by
    rintro ⟨x, w, hw, hsum⟩
    have hmat : ∑ j : Fin N, w j • rankOneOuter (fun k ↦ φ k (x j)) = 1 := by
      ext k l; simp only [Matrix.sum_apply, Matrix.smul_apply, rankOneOuter_apply,
        RCLike.real_smul_eq_coe_mul, Matrix.one_apply]; exact hsum k l
    rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
    · have h0 : (1 : Matrix (Fin n) (Fin n) 𝕜) = 0 := by
        rw [← hmat]; exact Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (Fin.cast hN0 j)
      rw [h0]; exact zero_mem_coneHull _
    · have hne : (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ k ω)).Nonempty :=
        ⟨_, ⟨x ⟨0, hN_pos⟩, rfl⟩⟩
      exact (mem_coneHull_iff_exists_sum_fin hne).mpr
        ⟨N, hN_pos, w, fun j ↦ rankOneOuter (fun k ↦ φ k (x j)), hw, fun j ↦ ⟨x j, rfl⟩, hmat⟩
  tfae_finish

/-- Probability/convex-hull companion of `orthonormal_discretization_tfae` with `N + 1` nodes
and weights summing to `1`. -/
theorem orthonormal_prob_discretization_tfae {Ω : Type*} {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (φ : Fin n → Ω → 𝕜) :
    let N := Module.finrank 𝕜 (Submodule.span 𝕜
      {f : Ω → 𝕜 | ∃ k l : Fin n, f = fun ω ↦ φ k ω * star (φ l ω)})
    List.TFAE [
      (1 : Matrix (Fin n) (Fin n) 𝕜) ∈
        convexHull ℝ (Set.range fun ω : Ω ↦ rankOneOuter (fun k ↦ φ k ω)),
      ∃ (m : MeasurableSpace Ω) (μ : @Measure Ω m),
        IsProbabilityMeasure μ ∧ (∀ k, MemLp (φ k) 2 μ) ∧
        ∀ k l : Fin n, (∫ ω, φ k ω * star (φ l ω) ∂μ) = if k = l then 1 else 0,
      ∃ (x : Fin (N + 1) → Ω) (w : Fin (N + 1) → ℝ),
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
        ∀ k l : Fin n,
          (∑ j : Fin (N + 1), (w j : 𝕜) * (φ k (x j) * star (φ l (x j)))) = if k = l then 1 else 0
    ] := by
  let N := Module.finrank 𝕜 (Submodule.span 𝕜
    {f : Ω → 𝕜 | ∃ k l : Fin n, f = fun ω ↦ φ k ω * star (φ l ω)})
  tfae_have 1 → 2 := by
    intro h1
    obtain ⟨M, _, ν, v, hν_nonneg, hν_sum, hv_mem, hv_sum⟩ :=
      mem_convexHull_iff_exists_sum_fin.mp h1
    choose x hx using hv_mem
    let m : MeasurableSpace Ω := ⊤
    have : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
    let μ : @Measure Ω m := ∑ j : Fin M, ENNReal.ofReal (ν j) • @Measure.dirac Ω ⊤ (x j)
    have hprob : IsProbabilityMeasure μ := ⟨by
      have huniv : μ Set.univ = ∑ j : Fin M, ENNReal.ofReal (ν j) := by simp [μ]
      rw [huniv, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hν_nonneg j), hν_sum,
        ENNReal.ofReal_one]⟩
    refine ⟨m, μ, hprob, fun k ↦ memLp_finset_sum_dirac Finset.univ ν x (φ k) 2, fun k l ↦ ?_⟩
    rw [integral_sum_dirac_prod φ ν hν_nonneg x v hx k l, hv_sum, Matrix.one_apply]
  tfae_have 2 → 3 := by
    rintro ⟨m, μ, hprob, hmem, horth⟩
    let Φ : Ω → (Fin n × Fin n → 𝕜) := fun ω p ↦ φ p.1 ω * star (φ p.2 ω)
    obtain ⟨hint_Φ, hint_eq⟩ := integral_prod_pi_eq_one hmem horth
    have hmem_conv : matrixEquivPi n 𝕜 1 ∈ convexHull ℝ (Set.range Φ) := by
      rw [← intConvHull_eq_convexHull, intConvHull_def]
      exact ⟨Ω, m, μ, Φ, hprob, fun ω ↦ ⟨ω, rfl⟩, hint_Φ, hint_eq⟩
    obtain ⟨k, hk_pos, hk_le, w₀, v, hw₀_nonneg, hw₀_sum, hv_mem, hv_sum⟩ :=
      caratheodory_convexHull hmem_conv
    rw [finrank_real_span_range_prod_eq φ] at hk_le
    choose x₀ hx₀ using hv_mem
    obtain ⟨x, w, hw_nonneg, hw_sum, hvec_sum⟩ :=
      pad_fin_weights hk_pos hk_le x₀ w₀ hw₀_nonneg Φ
    have hsum_eq : ∑ j : Fin (N + 1), w j • Φ (x j) = matrixEquivPi n 𝕜 1 :=
      hvec_sum.trans ((Finset.sum_congr rfl fun i _ ↦ by rw [hx₀ i]).trans hv_sum)
    refine ⟨x, w, hw_nonneg, hw_sum.trans hw₀_sum, fun k l ↦ ?_⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, Φ, RCLike.real_smul_eq_coe_mul,
      matrixEquivPi_apply, Matrix.one_apply] using
      congrArg (fun f : Fin n × Fin n → 𝕜 ↦ f (k, l)) hsum_eq
  tfae_have 3 → 1 := by
    rintro ⟨x, w, hw_nonneg, hw_sum, hsum⟩
    have hmat : ∑ j : Fin (N + 1), w j • rankOneOuter (fun k ↦ φ k (x j)) = 1 := by
      ext k l; simp only [Matrix.sum_apply, Matrix.smul_apply, rankOneOuter_apply,
        RCLike.real_smul_eq_coe_mul, Matrix.one_apply]; exact hsum k l
    exact mem_convexHull_of_exists_fintype w (fun j ↦ rankOneOuter (fun k ↦ φ k (x j)))
      hw_nonneg hw_sum (fun j ↦ ⟨x j, rfl⟩) hmat
  tfae_finish

end OrthonormalDiscretization

/-! ### 3. `μ`-Frames, Optimal Bounds, Discrete Scalability, and Frame Operators -/

section MuFrameDefs

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace H] [MeasurableSpace Ω]

/-- A measurable family `φ : Ω → H` is a `μ`-frame with bounds `0 < A ≤ B` if every
`ω ↦ ‖⟪f, φ ω⟫_𝕜‖ ^ 2` is `μ`-integrable and `A ‖f‖^2 ≤ ∫ ‖⟪f, φ ω⟫‖^2 dμ ≤ B ‖f‖^2`. -/
def IsMuFrameWithBounds (μ : Measure Ω) (φ : Ω → H) (A B : ℝ) : Prop :=
  Measurable φ ∧ 0 < A ∧ A ≤ B ∧ ∀ f : H,
    Integrable (fun ω ↦ ‖⟪f, φ ω⟫_𝕜‖ ^ 2) μ ∧
      A * ‖f‖ ^ 2 ≤ (∫ ω, ‖⟪f, φ ω⟫_𝕜‖ ^ 2 ∂μ) ∧ (∫ ω, ‖⟪f, φ ω⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2

theorem isMuFrameWithBounds_def (μ : Measure Ω) (φ : Ω → H) (A B : ℝ) :
    IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B ↔ Measurable φ ∧ 0 < A ∧ A ≤ B ∧ ∀ f : H,
      Integrable (fun ω ↦ ‖⟪f, φ ω⟫_𝕜‖ ^ 2) μ ∧
        A * ‖f‖ ^ 2 ≤ (∫ ω, ‖⟪f, φ ω⟫_𝕜‖ ^ 2 ∂μ) ∧ (∫ ω, ‖⟪f, φ ω⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2 := by
  rw [IsMuFrameWithBounds]

@[simp, grind =]
theorem isMuFrameWithBounds_iff (μ : Measure Ω) (φ : Ω → H) (A B : ℝ) :
    IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B ↔ Measurable φ ∧ 0 < A ∧ A ≤ B ∧ ∀ f : H,
      Integrable (fun ω ↦ ‖⟪f, φ ω⟫_𝕜‖ ^ 2) μ ∧
        A * ‖f‖ ^ 2 ≤ (∫ ω, ‖⟪f, φ ω⟫_𝕜‖ ^ 2 ∂μ) ∧ (∫ ω, ‖⟪f, φ ω⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2 :=
  isMuFrameWithBounds_def μ φ A B

theorem IsMuFrameWithBounds.measurable {μ : Measure Ω} {φ : Ω → H} {A B : ℝ}
    (h : IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B) : Measurable φ := h.1

theorem IsMuFrameWithBounds.lower_pos {μ : Measure Ω} {φ : Ω → H} {A B : ℝ}
    (h : IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B) : 0 < A := h.2.1

theorem IsMuFrameWithBounds.lower_le_upper {μ : Measure Ω} {φ : Ω → H} {A B : ℝ}
    (h : IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B) : A ≤ B := h.2.2.1

theorem IsMuFrameWithBounds.integrable_sq {μ : Measure Ω} {φ : Ω → H} {A B : ℝ}
    (h : IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B) (f : H) :
    Integrable (fun ω ↦ ‖⟪f, φ ω⟫_𝕜‖ ^ 2) μ := (h.2.2.2 f).1

theorem IsMuFrameWithBounds.lower_le {μ : Measure Ω} {φ : Ω → H} {A B : ℝ}
    (h : IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B) (f : H) :
    A * ‖f‖ ^ 2 ≤ (∫ ω, ‖⟪f, φ ω⟫_𝕜‖ ^ 2 ∂μ) := (h.2.2.2 f).2.1

theorem IsMuFrameWithBounds.le_upper {μ : Measure Ω} {φ : Ω → H} {A B : ℝ}
    (h : IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B) (f : H) :
    (∫ ω, ‖⟪f, φ ω⟫_𝕜‖ ^ 2 ∂μ) ≤ B * ‖f‖ ^ 2 := (h.2.2.2 f).2.2

theorem IsMuFrameWithBounds.memLp [FiniteDimensional 𝕜 H] [BorelSpace H]
    {μ : Measure Ω} {φ : Ω → H} {A B : ℝ} (h : IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B) :
    MemLp φ 2 μ := by
  have : ProperSpace H := FiniteDimensional.proper 𝕜 H
  rw [memLp_two_iff_integrable_sq_norm h.measurable.stronglyMeasurable.aestronglyMeasurable]
  let b := stdOrthonormalBasis 𝕜 H
  have heq : (fun ω ↦ ‖φ ω‖ ^ 2) = fun ω ↦ ∑ i, ‖⟪b i, φ ω⟫_𝕜‖ ^ 2 :=
    funext fun ω ↦ (b.sum_sq_norm_inner_right (φ ω)).symm
  rw [heq]; exact integrable_finsetSum Finset.univ fun i _ ↦ h.integrable_sq (b i)

/-- A family `φ : Ω → H` is a `μ`-frame if it admits positive finite frame bounds `0 < A ≤ B`. -/
def IsMuFrame (μ : Measure Ω) (φ : Ω → H) : Prop :=
  ∃ A B : ℝ, IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B

theorem isMuFrame_def (μ : Measure Ω) (φ : Ω → H) :
    IsMuFrame (𝕜 := 𝕜) μ φ ↔ ∃ A B : ℝ, IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B := by rw [IsMuFrame]

@[simp, grind =]
theorem isMuFrame_iff (μ : Measure Ω) (φ : Ω → H) :
    IsMuFrame (𝕜 := 𝕜) μ φ ↔ ∃ A B : ℝ, IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B := isMuFrame_def μ φ

theorem IsMuFrameWithBounds.isMuFrame {μ : Measure Ω} {φ : Ω → H} {A B : ℝ}
    (h : IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B) : IsMuFrame (𝕜 := 𝕜) μ φ := ⟨A, B, h⟩

theorem IsMuFrame.memLp [FiniteDimensional 𝕜 H] [BorelSpace H] {μ : Measure Ω} {φ : Ω → H}
    (h : IsMuFrame (𝕜 := 𝕜) μ φ) : MemLp φ 2 μ := by obtain ⟨_, _, hAB⟩ := h; exact hAB.memLp

/-- A `μ`-frame with bounds `A = B = 1` is a Parseval `μ`-frame. -/
def IsParsevalMuFrame (μ : Measure Ω) (φ : Ω → H) : Prop := IsMuFrameWithBounds (𝕜 := 𝕜) μ φ 1 1

theorem isParsevalMuFrame_def (μ : Measure Ω) (φ : Ω → H) :
    IsParsevalMuFrame (𝕜 := 𝕜) μ φ ↔ IsMuFrameWithBounds (𝕜 := 𝕜) μ φ 1 1 := by
  rw [IsParsevalMuFrame]

@[simp, grind =]
theorem isParsevalMuFrame_iff (μ : Measure Ω) (φ : Ω → H) :
    IsParsevalMuFrame (𝕜 := 𝕜) μ φ ↔ Measurable φ ∧ ∀ f : H,
      Integrable (fun ω ↦ ‖⟪f, φ ω⟫_𝕜‖ ^ 2) μ ∧ (∫ ω, ‖⟪f, φ ω⟫_𝕜‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  simp only [isParsevalMuFrame_def, isMuFrameWithBounds_def, zero_lt_one, le_rfl, one_mul, true_and]
  exact ⟨fun ⟨hm, hf⟩ ↦ ⟨hm, fun f ↦ ⟨(hf f).1, le_antisymm (hf f).2.2 (hf f).2.1⟩⟩,
    fun ⟨hm, hf⟩ ↦ ⟨hm, fun f ↦ ⟨(hf f).1, (hf f).2.symm.le, (hf f).2.le⟩⟩⟩

theorem IsParsevalMuFrame.isMuFrame {μ : Measure Ω} {φ : Ω → H}
    (h : IsParsevalMuFrame (𝕜 := 𝕜) μ φ) : IsMuFrame (𝕜 := 𝕜) μ φ := ⟨1, 1, h⟩

theorem IsParsevalMuFrame.memLp [FiniteDimensional 𝕜 H] [BorelSpace H] {μ : Measure Ω} {φ : Ω → H}
    (h : IsParsevalMuFrame (𝕜 := 𝕜) μ φ) : MemLp φ 2 μ := h.isMuFrame.memLp

theorem IsParsevalMuFrame.integral_inner_sq_eq {μ : Measure Ω} {φ : Ω → H}
    (h : IsParsevalMuFrame (𝕜 := 𝕜) μ φ) (f : H) : (∫ ω, ‖⟪f, φ ω⟫_𝕜‖ ^ 2 ∂μ) = ‖f‖ ^ 2 :=
  ((isParsevalMuFrame_iff μ φ).mp h).2 f |>.2

/-- Optimal lower frame bound of `φ` with respect to `μ` (supremum of valid lower bounds). -/
noncomputable def lowerFrameBound (μ : Measure Ω) (φ : Ω → H) : ℝ :=
  sSup {A : ℝ | ∃ B : ℝ, IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B}

/-- Optimal upper frame bound of `φ` with respect to `μ` (infimum of valid upper bounds). -/
noncomputable def upperFrameBound (μ : Measure Ω) (φ : Ω → H) : ℝ :=
  sInf {B : ℝ | ∃ A : ℝ, IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B}

theorem lowerFrameBound_def (μ : Measure Ω) (φ : Ω → H) :
    lowerFrameBound (𝕜 := 𝕜) μ φ = sSup {A : ℝ | ∃ B : ℝ, IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B} :=
  by rw [lowerFrameBound]

theorem upperFrameBound_def (μ : Measure Ω) (φ : Ω → H) :
    upperFrameBound (𝕜 := 𝕜) μ φ = sInf {B : ℝ | ∃ A : ℝ, IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B} :=
  by rw [upperFrameBound]

private lemma lower_le_upper_of_bounds [Nontrivial H] {μ : Measure Ω} {φ : Ω → H}
    {A₁ B₁ A₂ B₂ : ℝ} (h1 : IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A₁ B₁)
    (h2 : IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A₂ B₂) : A₁ ≤ B₂ := by
  obtain ⟨f₀, hf₀⟩ := exists_ne (0 : H)
  exact le_of_mul_le_mul_right ((h1.lower_le f₀).trans (h2.le_upper f₀))
    (sq_pos_of_pos (norm_pos_iff.mpr hf₀))

theorem IsMuFrame.le_lowerFrameBound [Nontrivial H] {μ : Measure Ω} {φ : Ω → H}
    (hφ : IsMuFrame (𝕜 := 𝕜) μ φ) {A B : ℝ} (hAB : IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B) :
    A ≤ lowerFrameBound (𝕜 := 𝕜) μ φ := by
  obtain ⟨A₀, B₀, h₀⟩ := hφ; rw [lowerFrameBound_def]
  exact le_csSup ⟨B₀, fun _ ⟨_, h'⟩ ↦ lower_le_upper_of_bounds h' h₀⟩ ⟨B, hAB⟩

theorem IsMuFrame.upperFrameBound_le [Nontrivial H] {μ : Measure Ω} {φ : Ω → H}
    (hφ : IsMuFrame (𝕜 := 𝕜) μ φ) {A B : ℝ} (hAB : IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B) :
    upperFrameBound (𝕜 := 𝕜) μ φ ≤ B := by
  obtain ⟨A₀, B₀, h₀⟩ := hφ; rw [upperFrameBound_def]
  exact csInf_le ⟨A₀, fun _ ⟨_, h'⟩ ↦ lower_le_upper_of_bounds h₀ h'⟩ ⟨A, hAB⟩

theorem IsMuFrame.isMuFrameWithBounds_optimal [Nontrivial H] {μ : Measure Ω} {φ : Ω → H}
    (hφ : IsMuFrame (𝕜 := 𝕜) μ φ) :
    IsMuFrameWithBounds (𝕜 := 𝕜) μ φ
      (lowerFrameBound (𝕜 := 𝕜) μ φ) (upperFrameBound (𝕜 := 𝕜) μ φ) := by
  obtain ⟨A₀, B₀, h₀⟩ := hφ
  have hSA_ne : ({A : ℝ | ∃ B : ℝ, IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B}).Nonempty := ⟨A₀, B₀, h₀⟩
  have hSB_ne : ({B : ℝ | ∃ A : ℝ, IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B}).Nonempty := ⟨B₀, A₀, h₀⟩
  have hA_pos : 0 < lowerFrameBound (𝕜 := 𝕜) μ φ :=
    lt_of_lt_of_le h₀.lower_pos (IsMuFrame.le_lowerFrameBound ⟨A₀, B₀, h₀⟩ h₀)
  have hAB : lowerFrameBound (𝕜 := 𝕜) μ φ ≤ upperFrameBound (𝕜 := 𝕜) μ φ := by
    rw [lowerFrameBound_def, upperFrameBound_def]
    exact csSup_le hSA_ne fun _ ⟨_, h1⟩ ↦ le_csInf hSB_ne fun _ ⟨_, h2⟩ ↦
      lower_le_upper_of_bounds h1 h2
  refine (isMuFrameWithBounds_iff μ φ _ _).mpr ⟨h₀.measurable, hA_pos, hAB,
    fun f ↦ ⟨h₀.integrable_sq f, ?_, ?_⟩⟩
  · by_cases hf : f = 0
    · subst hf; simp
    · have hf_sq : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
      rw [lowerFrameBound_def, ← le_div_iff₀ hf_sq]
      exact csSup_le hSA_ne fun _ ⟨_, h1⟩ ↦ (le_div_iff₀ hf_sq).mpr (h1.lower_le f)
  · by_cases hf : f = 0
    · subst hf; simp
    · have hf_sq : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
      rw [upperFrameBound_def, ← div_le_iff₀ hf_sq]
      exact le_csInf hSB_ne fun _ ⟨_, h1⟩ ↦ (div_le_iff₀ hf_sq).mpr (h1.le_upper f)

/-- Existence and attainment of optimal (largest lower and smallest upper) frame bounds for any
`μ`-frame on a nontrivial Hilbert space. -/
theorem exists_optimal_frame_bounds [Nontrivial H] {μ : Measure Ω} {φ : Ω → H}
    (hφ : IsMuFrame (𝕜 := 𝕜) μ φ) :
    ∃ A_opt B_opt : ℝ,
      IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A_opt B_opt ∧
      ∀ A B : ℝ, IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B → A ≤ A_opt ∧ B_opt ≤ B :=
  ⟨lowerFrameBound (𝕜 := 𝕜) μ φ, upperFrameBound (𝕜 := 𝕜) μ φ,
    IsMuFrame.isMuFrameWithBounds_optimal hφ,
    fun _ _ hAB ↦ ⟨IsMuFrame.le_lowerFrameBound hφ hAB, IsMuFrame.upperFrameBound_le hφ hAB⟩⟩

end MuFrameDefs

section ScalabilityAndOperators

variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A countable family `ψ : ℕ → H` is a discrete Parseval frame if
`∑' j, ‖⟪f, ψ j⟫_𝕜‖ ^ 2 = ‖f‖ ^ 2` for every `f : H`. -/
def IsDiscreteParsevalSeq (ψ : ℕ → H) : Prop :=
  ∀ f : H, Summable (fun j ↦ ‖⟪f, ψ j⟫_𝕜‖ ^ 2) ∧ (∑' j : ℕ, ‖⟪f, ψ j⟫_𝕜‖ ^ 2) = ‖f‖ ^ 2

theorem isDiscreteParsevalSeq_def (ψ : ℕ → H) :
    IsDiscreteParsevalSeq (𝕜 := 𝕜) ψ ↔
      ∀ f : H, Summable (fun j ↦ ‖⟪f, ψ j⟫_𝕜‖ ^ 2) ∧ (∑' j : ℕ, ‖⟪f, ψ j⟫_𝕜‖ ^ 2) = ‖f‖ ^ 2 := by
  rw [IsDiscreteParsevalSeq]

@[simp, grind =]
theorem isDiscreteParsevalSeq_iff (ψ : ℕ → H) :
    IsDiscreteParsevalSeq (𝕜 := 𝕜) ψ ↔
      ∀ f : H, Summable (fun j ↦ ‖⟪f, ψ j⟫_𝕜‖ ^ 2) ∧ (∑' j : ℕ, ‖⟪f, ψ j⟫_𝕜‖ ^ 2) = ‖f‖ ^ 2 :=
  isDiscreteParsevalSeq_def ψ

theorem isDiscreteParsevalSeq_iff_isParsevalMuFrame_count [MeasurableSpace H] (ψ : ℕ → H) :
    IsDiscreteParsevalSeq (𝕜 := 𝕜) ψ ↔ IsParsevalMuFrame (𝕜 := 𝕜) Measure.count ψ := by
  rw [isDiscreteParsevalSeq_def, isParsevalMuFrame_iff]
  refine ⟨fun h ↦ ⟨measurable_from_top, fun f ↦ ?_⟩, fun h f ↦ ?_⟩
  · have hint : Integrable (fun j ↦ ‖⟪f, ψ j⟫_𝕜‖ ^ 2) Measure.count :=
      integrable_count_iff.mpr <| by simpa using (h f).1
    exact ⟨hint, by rw [integral_countable hint]; simpa using (h f).2⟩
  · refine ⟨by simpa using integrable_count_iff.mp (h.2 f).1, ?_⟩
    have heq := integral_countable (h.2 f).1
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul] at heq
    exact heq.symm.trans (h.2 f).2

/-- A family `φ : Ω → H` is discretely scalable if there exist nodes `x : ℕ → Ω` and scalars
`s : ℕ → 𝕜` such that `j ↦ s j • φ (x j)` is a discrete Parseval frame. -/
def IsDiscretelyScalable (φ : Ω → H) : Prop :=
  ∃ (x : ℕ → Ω) (s : ℕ → 𝕜), IsDiscreteParsevalSeq (𝕜 := 𝕜) fun j ↦ s j • φ (x j)

theorem isDiscretelyScalable_def (φ : Ω → H) :
    IsDiscretelyScalable (𝕜 := 𝕜) φ ↔
      ∃ (x : ℕ → Ω) (s : ℕ → 𝕜), IsDiscreteParsevalSeq (𝕜 := 𝕜) fun j ↦ s j • φ (x j) := by
  rw [IsDiscretelyScalable]

@[simp, grind =]
theorem isDiscretelyScalable_iff (φ : Ω → H) :
    IsDiscretelyScalable (𝕜 := 𝕜) φ ↔
      ∃ (x : ℕ → Ω) (s : ℕ → 𝕜), IsDiscreteParsevalSeq (𝕜 := 𝕜) fun j ↦ s j • φ (x j) :=
  isDiscretelyScalable_def φ

/-- Discrete scalability can equivalently be witnessed with nonnegative real scaling weights. -/
theorem isDiscretelyScalable_iff_nonneg (φ : Ω → H) :
    IsDiscretelyScalable (𝕜 := 𝕜) φ ↔
      ∃ (x : ℕ → Ω) (s : ℕ → ℝ),
        (∀ j, 0 ≤ s j) ∧ IsDiscreteParsevalSeq (𝕜 := 𝕜) fun j ↦ (s j : 𝕜) • φ (x j) := by
  rw [isDiscretelyScalable_def]; refine ⟨?_, fun ⟨x, s, _, hs⟩ ↦ ⟨x, fun j ↦ (s j : 𝕜), hs⟩⟩
  rintro ⟨x, s, hs⟩
  refine ⟨x, fun j ↦ ‖s j‖, fun _ ↦ norm_nonneg _, (isDiscreteParsevalSeq_iff _).mpr fun f ↦ ?_⟩
  have hterm : ∀ j, ‖⟪f, (‖s j‖ : 𝕜) • φ (x j)⟫_𝕜‖ ^ 2 = ‖⟪f, s j • φ (x j)⟫_𝕜‖ ^ 2 := fun j ↦ by
    simp only [inner_smul_right, norm_mul, RCLike.norm_ofReal, abs_norm]
  simpa only [hterm] using (isDiscreteParsevalSeq_iff _).mp hs f

private noncomputable def muFrameAnalysisLinear {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {φ : Ω → H} (hφ : MemLp φ 2 μ) : H →ₗ[𝕜] Lp 𝕜 2 μ where
  toFun v := (hφ.inner_const (𝕜 := 𝕜) v).toLp (fun ω ↦ ⟪φ ω, v⟫_𝕜)
  map_add' u v := by
    apply Lp.ext_iff.mpr
    filter_upwards [(hφ.inner_const (𝕜 := 𝕜) (u + v)).coeFn_toLp,
      Lp.coeFn_add ((hφ.inner_const (𝕜 := 𝕜) u).toLp (fun ω ↦ ⟪φ ω, u⟫_𝕜))
        ((hφ.inner_const (𝕜 := 𝕜) v).toLp (fun ω ↦ ⟪φ ω, v⟫_𝕜)),
      (hφ.inner_const (𝕜 := 𝕜) u).coeFn_toLp,
      (hφ.inner_const (𝕜 := 𝕜) v).coeFn_toLp] with ω h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, inner_add_right]
  map_smul' c v := by
    simp only [RingHom.id_apply]; apply Lp.ext_iff.mpr
    filter_upwards [(hφ.inner_const (𝕜 := 𝕜) (c • v)).coeFn_toLp,
      Lp.coeFn_smul c ((hφ.inner_const (𝕜 := 𝕜) v).toLp (fun ω ↦ ⟪φ ω, v⟫_𝕜)),
      (hφ.inner_const (𝕜 := 𝕜) v).coeFn_toLp] with ω h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, inner_smul_right]

/-- Analysis operator `T_φ : H →L[𝕜] L²(Ω, μ; 𝕜)` mapping `v ↦ (ω ↦ ⟪φ ω, v⟫_𝕜)`. -/
noncomputable def muFrameAnalysis [FiniteDimensional 𝕜 H] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {φ : Ω → H} (hφ : MemLp φ 2 μ) : H →L[𝕜] Lp 𝕜 2 μ :=
  (muFrameAnalysisLinear (𝕜 := 𝕜) hφ).toContinuousLinearMap

theorem muFrameAnalysis_apply [FiniteDimensional 𝕜 H] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {φ : Ω → H} (hφ : MemLp φ 2 μ) (v : H) :
    (fun ω ↦ (muFrameAnalysis (𝕜 := 𝕜) hφ v) ω) =ᵐ[μ] fun ω ↦ ⟪φ ω, v⟫_𝕜 :=
  (hφ.inner_const (𝕜 := 𝕜) v).coeFn_toLp

/-- Synthesis operator `T_φ^* : L²(Ω, μ; 𝕜) →L[𝕜] H`, the adjoint of `muFrameAnalysis`. -/
noncomputable def muFrameSynthesis [FiniteDimensional 𝕜 H] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {φ : Ω → H} (hφ : MemLp φ 2 μ) : Lp 𝕜 2 μ →L[𝕜] H := by
  have : CompleteSpace H := FiniteDimensional.completeSpace 𝕜 H
  exact (muFrameAnalysis (𝕜 := 𝕜) hφ).adjoint

theorem muFrameSynthesis_integrable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {φ : Ω → H}
    (hφ : MemLp φ 2 μ) (f : Lp 𝕜 2 μ) : Integrable (fun ω ↦ f ω • φ ω) μ :=
  memLp_one_iff_integrable.mp ((Lp.memLp f).smul hφ)

theorem muFrameSynthesis_eq_integral [NormedSpace ℝ H] [FiniteDimensional 𝕜 H]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {φ : Ω → H} (hφ : MemLp φ 2 μ) (f : Lp 𝕜 2 μ) :
    muFrameSynthesis (𝕜 := 𝕜) hφ f = ∫ ω, f ω • φ ω ∂μ := by
  have : CompleteSpace H := FiniteDimensional.completeSpace 𝕜 H
  apply ext_inner_left 𝕜; intro v
  rw [muFrameSynthesis, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  have hcongr : (fun ω ↦ ⟪(muFrameAnalysis (𝕜 := 𝕜) hφ v) ω, f ω⟫_𝕜) =ᵐ[μ]
      fun ω ↦ ⟪v, f ω • φ ω⟫_𝕜 := by
    filter_upwards [muFrameAnalysis_apply (𝕜 := 𝕜) hφ v] with ω hω
    rw [hω, RCLike.inner_apply, inner_conj_symm, inner_smul_right, mul_comm]
  rw [integral_congr_ae hcongr, integral_inner (muFrameSynthesis_integrable hφ f) v]

/-- Frame operator `S_φ(μ) = T_φ^* ∘ T_φ : H →L[𝕜] H`. -/
noncomputable def muFrameOperator [FiniteDimensional 𝕜 H] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {φ : Ω → H} (hφ : MemLp φ 2 μ) : H →L[𝕜] H :=
  (muFrameSynthesis (𝕜 := 𝕜) hφ).comp (muFrameAnalysis (𝕜 := 𝕜) hφ)

theorem muFrameOperator_apply [NormedSpace ℝ H] [FiniteDimensional 𝕜 H]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {φ : Ω → H} (hφ : MemLp φ 2 μ) (v : H) :
    muFrameOperator (𝕜 := 𝕜) hφ v = ∫ ω, ⟪φ ω, v⟫_𝕜 • φ ω ∂μ := by
  rw [muFrameOperator, ContinuousLinearMap.comp_apply, muFrameSynthesis_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [muFrameAnalysis_apply (𝕜 := 𝕜) hφ v] with ω hω; rw [hω]

theorem inner_muFrameOperator_self [FiniteDimensional 𝕜 H] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {φ : Ω → H} (hφ : MemLp φ 2 μ) (v : H) :
    ⟪v, muFrameOperator (𝕜 := 𝕜) hφ v⟫_𝕜 = ((∫ ω, ‖⟪v, φ ω⟫_𝕜‖ ^ 2 ∂μ : ℝ) : 𝕜) := by
  have : CompleteSpace H := FiniteDimensional.completeSpace 𝕜 H
  rw [muFrameOperator, ContinuousLinearMap.comp_apply, muFrameSynthesis,
    ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  have hcongr : (fun ω ↦ ⟪(muFrameAnalysis (𝕜 := 𝕜) hφ v) ω,
      (muFrameAnalysis (𝕜 := 𝕜) hφ v) ω⟫_𝕜) =ᵐ[μ] fun ω ↦ ((‖⟪v, φ ω⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    filter_upwards [muFrameAnalysis_apply (𝕜 := 𝕜) hφ v] with ω hω
    rw [hω, inner_self_eq_norm_sq_to_K, ← norm_inner_symm v (φ ω), RCLike.ofReal_pow]
  rw [integral_congr_ae hcongr, integral_ofReal]

theorem isPositive_muFrameOperator [FiniteDimensional 𝕜 H] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {φ : Ω → H} (hφ : MemLp φ 2 μ) :
    (muFrameOperator (𝕜 := 𝕜) hφ).IsPositive := by
  have : CompleteSpace H := FiniteDimensional.completeSpace 𝕜 H
  exact ContinuousLinearMap.isPositive_adjoint_comp_self (muFrameAnalysis (𝕜 := 𝕜) hφ)

theorem isSelfAdjoint_muFrameOperator [FiniteDimensional 𝕜 H] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {φ : Ω → H} (hφ : MemLp φ 2 μ) :
    have : CompleteSpace H := FiniteDimensional.completeSpace 𝕜 H
    IsSelfAdjoint (muFrameOperator (𝕜 := 𝕜) hφ) := by
  have : CompleteSpace H := FiniteDimensional.completeSpace 𝕜 H
  exact (isPositive_muFrameOperator (𝕜 := 𝕜) hφ).isSelfAdjoint

theorem isUnit_muFrameOperator_of_isMuFrame [FiniteDimensional 𝕜 H] [MeasurableSpace H]
    [BorelSpace H] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {φ : Ω → H} {A B : ℝ}
    (hφ : IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B) :
    IsUnit (muFrameOperator (𝕜 := 𝕜) hφ.memLp) := by
  have : CompleteSpace H := FiniteDimensional.completeSpace 𝕜 H
  let A_nn : ℝ≥0 := ⟨A, hφ.lower_pos.le⟩
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map
    (muFrameOperator (𝕜 := 𝕜) hφ.memLp) (show 0 < A_nn from hφ.lower_pos) fun v ↦ ?_
  have hsym : ⟪muFrameOperator (𝕜 := 𝕜) hφ.memLp v, v⟫_𝕜 =
      ⟪v, muFrameOperator (𝕜 := 𝕜) hφ.memLp v⟫_𝕜 :=
    (isPositive_muFrameOperator (𝕜 := 𝕜) hφ.memLp).isSymmetric v v
  rw [hsym, inner_muFrameOperator_self (𝕜 := 𝕜) hφ.memLp v, RCLike.norm_ofReal,
    abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), mul_comm]
  exact hφ.lower_le v

theorem muFrameOperator_eq_id_iff [FiniteDimensional 𝕜 H] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {φ : Ω → H} (hφ : MemLp φ 2 μ) :
    muFrameOperator (𝕜 := 𝕜) hφ = ContinuousLinearMap.id 𝕜 H ↔
      ∀ v : H, (∫ ω, ‖⟪v, φ ω⟫_𝕜‖ ^ 2 ∂μ) = ‖v‖ ^ 2 := by
  have : CompleteSpace H := FiniteDimensional.completeSpace 𝕜 H
  constructor
  · intro hid v
    have h := congrArg (fun T : H →L[𝕜] H ↦ ⟪v, T v⟫_𝕜) hid
    rw [inner_muFrameOperator_self (𝕜 := 𝕜) hφ v, ContinuousLinearMap.id_apply,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h
    exact RCLike.ofReal_injective h
  · intro hv
    apply ContinuousLinearMap.coe_injective; rw [← sub_eq_zero]
    let D : H →ₗ[𝕜] H := (muFrameOperator (𝕜 := 𝕜) hφ - ContinuousLinearMap.id 𝕜 H : H →L[𝕜] H)
    have hDsym : D.IsSymmetric :=
      (isPositive_muFrameOperator (𝕜 := 𝕜) hφ).isSymmetric.sub (fun _ _ ↦ rfl)
    refine hDsym.inner_map_self_eq_zero.mp fun v ↦ ?_
    have hsym : ⟪muFrameOperator (𝕜 := 𝕜) hφ v, v⟫_𝕜 = ⟪v, muFrameOperator (𝕜 := 𝕜) hφ v⟫_𝕜 :=
      (isPositive_muFrameOperator (𝕜 := 𝕜) hφ).isSymmetric v v
    change ⟪muFrameOperator (𝕜 := 𝕜) hφ v - v, v⟫_𝕜 = 0
    rw [inner_sub_left, hsym, inner_muFrameOperator_self (𝕜 := 𝕜) hφ v, hv v,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, sub_self]

end ScalabilityAndOperators

section MuFrameMatrix

variable {Ω 𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {mΩ : MeasurableSpace Ω}

/-- Matrix representation `S_φ(μ) = ∫ φ(ω) φ(ω)^* dμ(ω)` of the frame operator on `𝕜^n`. -/
noncomputable def muFrameMatrix (μ : Measure Ω) (φ : Ω → (Fin n → 𝕜)) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun k l ↦ ∫ ω, φ ω k * star (φ ω l) ∂μ

theorem muFrameMatrix_def (μ : Measure Ω) (φ : Ω → (Fin n → 𝕜)) :
    muFrameMatrix μ φ = Matrix.of fun k l ↦ ∫ ω, φ ω k * star (φ ω l) ∂μ := by rw [muFrameMatrix]

@[simp, grind =]
theorem muFrameMatrix_apply (μ : Measure Ω) (φ : Ω → (Fin n → 𝕜)) (k l : Fin n) :
    muFrameMatrix μ φ k l = ∫ ω, φ ω k * star (φ ω l) ∂μ := by rw [muFrameMatrix, Matrix.of_apply]

theorem isHermitian_muFrameMatrix (μ : Measure Ω) (φ : Ω → (Fin n → 𝕜)) :
    (muFrameMatrix μ φ).IsHermitian := by
  ext k l; rw [Matrix.conjTranspose_apply, muFrameMatrix_apply, muFrameMatrix_apply,
    RCLike.star_def, ← integral_conj]; congr 1 with ω; simp [mul_comm]

theorem toEuclideanLin_muFrameMatrix_eq {μ : Measure Ω} {φ : Ω → EuclideanSpace 𝕜 (Fin n)}
    (hφ : MemLp φ 2 μ) :
    Matrix.toEuclideanLin (muFrameMatrix μ (fun ω k ↦ φ ω k)) =
      (muFrameOperator (𝕜 := 𝕜) hφ).toLinearMap := by
  have hcomp : ∀ k : Fin n, MemLp (fun ω ↦ φ ω k) 2 μ := (memLp_piLp_iff).mp hφ
  have hint : ∀ k l : Fin n, Integrable (fun ω ↦ φ ω k * star (φ ω l)) μ := fun k l ↦
    (hcomp k).integrable_mul (memLp_star_of_memLp (hcomp l))
  ext v k
  change (muFrameMatrix μ (fun ω k ↦ φ ω k) *ᵥ v.ofLp) k = (muFrameOperator (𝕜 := 𝕜) hφ v) k
  rw [muFrameOperator_apply]
  have hint_prod : Integrable (fun ω ↦ ⟪φ ω, v⟫_𝕜 • φ ω) μ :=
    memLp_one_iff_integrable.mp ((hφ.inner_const (𝕜 := 𝕜) v).smul hφ)
  have hproj := (EuclideanSpace.proj k (𝕜 := 𝕜)).restrictScalars ℝ |>.integral_comp_comm hint_prod
  change (∫ ω, ⟪φ ω, v⟫_𝕜 * φ ω k ∂μ) = (∫ ω, ⟪φ ω, v⟫_𝕜 • φ ω ∂μ) k at hproj
  rw [← hproj]; simp only [Matrix.mulVec, dotProduct, muFrameMatrix_apply]
  rw [show ∑ l : Fin n, (∫ ω, φ ω k * star (φ ω l) ∂μ) * v.ofLp l =
      ∫ ω, ∑ l : Fin n, (φ ω k * star (φ ω l)) * v.ofLp l ∂μ from
    (Finset.sum_congr rfl fun l _ ↦ (integral_mul_const (v.ofLp l) _).symm).trans
      (integral_finsetSum Finset.univ fun l _ ↦ (hint k l).mul_const (v.ofLp l)).symm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  change ∑ l : Fin n, (φ ω k * star (φ ω l)) * v.ofLp l = ⟪φ ω, v⟫_𝕜 * φ ω k
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul]
  simp only [Pi.star_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem dotProduct_muFrameMatrix_mulVec {μ : Measure Ω} (φ : Ω → EuclideanSpace 𝕜 (Fin n))
    (hφ : ∀ k, MemLp (fun ω ↦ φ ω k) 2 μ) (v : EuclideanSpace 𝕜 (Fin n)) :
    star v.ofLp ⬝ᵥ (muFrameMatrix μ (fun ω k ↦ φ ω k) *ᵥ v.ofLp) =
      ((∫ ω, ‖⟪v, φ ω⟫_𝕜‖ ^ 2 ∂μ : ℝ) : 𝕜) := by
  have hmem : MemLp φ 2 μ := (memLp_piLp_iff).mpr hφ
  have hlin := congrArg (fun L : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) ↦
    ⟪v, L v⟫_𝕜) (toEuclideanLin_muFrameMatrix_eq hmem)
  change ⟪v, WithLp.toLp 2 (muFrameMatrix μ (fun ω k ↦ φ ω k) *ᵥ v.ofLp)⟫_𝕜 =
    ⟪v, muFrameOperator (𝕜 := 𝕜) hmem v⟫_𝕜 at hlin
  rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
    inner_muFrameOperator_self (𝕜 := 𝕜) hmem v] at hlin

theorem posSemidef_muFrameMatrix {μ : Measure Ω} (φ : Ω → (Fin n → 𝕜))
    (hφ : ∀ k, MemLp (fun ω ↦ φ ω k) 2 μ) : (muFrameMatrix μ φ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_muFrameMatrix μ φ) fun v ↦ ?_
  have hdot := dotProduct_muFrameMatrix_mulVec (fun ω ↦ WithLp.toLp 2 (φ ω)) hφ (WithLp.toLp 2 v)
  change star v ⬝ᵥ (muFrameMatrix μ φ *ᵥ v) = _ at hdot
  rw [hdot, RCLike.nonneg_iff]
  exact ⟨by simpa using integral_nonneg fun _ ↦ sq_nonneg _, by simp⟩

theorem posDef_muFrameMatrix_of_isMuFrame {μ : Measure Ω} {φ : Ω → EuclideanSpace 𝕜 (Fin n)}
    (hφ : IsMuFrame (𝕜 := 𝕜) μ φ) : (muFrameMatrix μ (fun ω k ↦ φ ω k)).PosDef := by
  obtain ⟨A, B, hAB⟩ := hφ
  have hcomp : ∀ k : Fin n, MemLp (fun ω ↦ φ ω k) 2 μ := (memLp_piLp_iff).mp hAB.memLp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_muFrameMatrix μ _) fun v hv ↦ ?_
  let vE := WithLp.toLp 2 v
  have hvE : vE ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
  rw [dotProduct_muFrameMatrix_mulVec φ hcomp vE, RCLike.pos_iff, RCLike.ofReal_re]
  exact ⟨lt_of_lt_of_le (mul_pos hAB.lower_pos (sq_pos_of_pos (norm_pos_iff.mpr hvE)))
    (hAB.lower_le vE), by simp⟩

theorem isParsevalMuFrame_iff_muFrameMatrix_eq_one {μ : Measure Ω}
    (φ : Ω → EuclideanSpace 𝕜 (Fin n)) (hmeas : Measurable φ) (hφ : MemLp φ 2 μ) :
    IsParsevalMuFrame (𝕜 := 𝕜) μ φ ↔ muFrameMatrix μ (fun ω k ↦ φ ω k) = 1 := by
  have hcomp : ∀ k : Fin n, MemLp (fun ω ↦ φ ω k) 2 μ := (memLp_piLp_iff).mp hφ
  rw [isParsevalMuFrame_iff, and_iff_right hmeas]; constructor
  · intro hf
    rw [← Matrix.toEuclideanLin.injective.eq_iff, toEuclideanLin_muFrameMatrix_eq hφ]
    have hop := (muFrameOperator_eq_id_iff (𝕜 := 𝕜) hφ).mpr fun v ↦ (hf v).2
    ext v k; simpa [Matrix.toLpLin_apply] using congrArg
      (fun T : EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n) ↦ (T v).ofLp k) hop
  · intro hmat f
    have hmem : MemLp (fun ω ↦ ⟪f, φ ω⟫_𝕜) 2 μ := hφ.const_inner (𝕜 := 𝕜) f
    refine ⟨(memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem, ?_⟩
    have hdot := dotProduct_muFrameMatrix_mulVec φ hcomp f
    rw [hmat, Matrix.one_mulVec, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at hdot
    exact (RCLike.ofReal_injective hdot).symm

theorem isMuFrameWithBounds_iff_posSemidef {μ : Measure Ω} (φ : Ω → EuclideanSpace 𝕜 (Fin n))
    (hmeas : Measurable φ) (hφ : MemLp φ 2 μ) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B ↔
      (muFrameMatrix μ (fun ω k ↦ φ ω k) - (A : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)).PosSemidef ∧
      ((B : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) -
        muFrameMatrix μ (fun ω k ↦ φ ω k)).PosSemidef := by
  have hcomp : ∀ k : Fin n, MemLp (fun ω ↦ φ ω k) 2 μ := (memLp_piLp_iff).mp hφ
  let S := muFrameMatrix μ (fun ω k ↦ φ ω k)
  have hSherm : S.IsHermitian := isHermitian_muFrameMatrix μ _
  have hsmul_herm (c : ℝ) : ((c : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
      Matrix.isHermitian_one.eq]
  have hdot_norm (v : EuclideanSpace 𝕜 (Fin n)) :
      star v.ofLp ⬝ᵥ v.ofLp = ((‖v‖ ^ 2 : ℝ) : 𝕜) := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_pow]
  have hquad_low (v : EuclideanSpace 𝕜 (Fin n)) : star v.ofLp ⬝ᵥ ((S - (A : 𝕜) • 1) *ᵥ v.ofLp) =
      ((∫ ω, ‖⟪v, φ ω⟫_𝕜‖ ^ 2 ∂μ - A * ‖v‖ ^ 2 : ℝ) : 𝕜) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, dotProduct_muFrameMatrix_mulVec φ hcomp v, hdot_norm v, RCLike.ofReal_sub,
      RCLike.ofReal_mul]
  have hquad_high (v : EuclideanSpace 𝕜 (Fin n)) : star v.ofLp ⬝ᵥ (((B : 𝕜) • 1 - S) *ᵥ v.ofLp) =
      ((B * ‖v‖ ^ 2 - ∫ ω, ‖⟪v, φ ω⟫_𝕜‖ ^ 2 ∂μ : ℝ) : 𝕜) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, dotProduct_muFrameMatrix_mulVec φ hcomp v, hdot_norm v, RCLike.ofReal_sub,
      RCLike.ofReal_mul]
  rw [isMuFrameWithBounds_iff, and_iff_right hmeas, and_iff_right hA, and_iff_right hAB,
    Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec,
    and_iff_right (hSherm.sub (hsmul_herm A)), and_iff_right ((hsmul_herm B).sub hSherm)]
  refine ⟨fun hf ↦ ⟨fun v ↦ ?_, fun v ↦ ?_⟩, fun ⟨hlow, hhigh⟩ f ↦ ?_⟩
  · have h := hquad_low (WithLp.toLp 2 v); change star v ⬝ᵥ ((S - (A : 𝕜) • 1) *ᵥ v) = _ at h
    rw [h, RCLike.nonneg_iff, RCLike.ofReal_re]
    exact ⟨sub_nonneg.mpr (hf (WithLp.toLp 2 v)).2.1, by simp⟩
  · have h := hquad_high (WithLp.toLp 2 v); change star v ⬝ᵥ (((B : 𝕜) • 1 - S) *ᵥ v) = _ at h
    rw [h, RCLike.nonneg_iff, RCLike.ofReal_re]
    exact ⟨sub_nonneg.mpr (hf (WithLp.toLp 2 v)).2.2, by simp⟩
  · have hmem : MemLp (fun ω ↦ ⟪f, φ ω⟫_𝕜) 2 μ := hφ.const_inner (𝕜 := 𝕜) f
    refine ⟨(memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem, ?_, ?_⟩
    · have h1 := hlow f.ofLp
      rw [hquad_low f, RCLike.nonneg_iff, RCLike.ofReal_re] at h1; exact sub_nonneg.mp h1.1
    · have h2 := hhigh f.ofLp
      rw [hquad_high f, RCLike.nonneg_iff, RCLike.ofReal_re] at h2; exact sub_nonneg.mp h2.1

/-- Loewner-order matrix characterization of frame bounds:
`A • I_n ≤ S_φ(μ) ≤ B • I_n`. -/
theorem isMuFrameWithBounds_iff_loewner {μ : Measure Ω} (φ : Ω → EuclideanSpace 𝕜 (Fin n))
    (hmeas : Measurable φ) (hφ : MemLp φ 2 μ) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B ↔
      (A : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) ≤ muFrameMatrix μ (fun ω k ↦ φ ω k) ∧
      muFrameMatrix μ (fun ω k ↦ φ ω k) ≤ (B : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) := by
  rw [isMuFrameWithBounds_iff_posSemidef φ hmeas hφ hA hAB, Matrix.le_iff, Matrix.le_iff]

/-- Loewner-order operator characterization of frame bounds on `EuclideanSpace 𝕜 (Fin n)`. -/
theorem isMuFrameWithBounds_iff_linearMap_loewner {μ : Measure Ω}
    (φ : Ω → EuclideanSpace 𝕜 (Fin n)) (hmeas : Measurable φ) (hφ : MemLp φ 2 μ) {A B : ℝ}
    (hA : 0 < A) (hAB : A ≤ B) :
    IsMuFrameWithBounds (𝕜 := 𝕜) μ φ A B ↔
      (A : 𝕜) • LinearMap.id ≤ (muFrameOperator (𝕜 := 𝕜) hφ).toLinearMap ∧
      (muFrameOperator (𝕜 := 𝕜) hφ).toLinearMap ≤ (B : 𝕜) • LinearMap.id := by
  rw [isMuFrameWithBounds_iff_posSemidef φ hmeas hφ hA hAB, LinearMap.le_def, LinearMap.le_def,
    ← toEuclideanLin_muFrameMatrix_eq hφ, ← Matrix.isPositive_toEuclideanLin_iff,
    ← Matrix.isPositive_toEuclideanLin_iff]
  have hsmul (c : ℝ) : Matrix.toEuclideanLin ((c : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)) =
      (c : 𝕜) • LinearMap.id := by
    ext v k; simp [Matrix.toLpLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [map_sub, hsmul]

/-- Equivalence between orthonormality of coordinate functions `{φ_k}` in `L²(Ω, μ; 𝕜)` and
`φ` forming a Parseval `μ`-frame in `𝕜^n`. -/
theorem orthonormal_iff_isParsevalMuFrame (μ : @Measure Ω mΩ) (φ : Ω → EuclideanSpace 𝕜 (Fin n))
    (hφ : Measurable φ) :
    ((∀ k : Fin n, MemLp (fun ω ↦ φ ω k) 2 μ) ∧
      ∀ k l : Fin n, (∫ ω, φ ω k * star (φ ω l) ∂μ) = if k = l then 1 else 0) ↔
      IsParsevalMuFrame (𝕜 := 𝕜) μ φ := by
  constructor
  · rintro ⟨hcomp, horth⟩
    refine (isParsevalMuFrame_iff_muFrameMatrix_eq_one φ hφ ((memLp_piLp_iff).mpr hcomp)).mpr ?_
    ext k l; rw [muFrameMatrix_apply, horth k l, Matrix.one_apply]
  · intro hpars
    have hmem : MemLp φ 2 μ := hpars.memLp
    have hmat := (isParsevalMuFrame_iff_muFrameMatrix_eq_one φ hφ hmem).mp hpars
    refine ⟨(memLp_piLp_iff).mp hmem, fun k l ↦ ?_⟩
    have hkl := congrArg (fun M : Matrix (Fin n) (Fin n) 𝕜 ↦ M k l) hmat
    rwa [muFrameMatrix_apply, Matrix.one_apply] at hkl

end MuFrameMatrix

end Papers.arxiv_2511_15425
