module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, "On Approximate
   Representation of Fractional Brownian Motion", arXiv:2503.04575,
   https://arxiv.org/abs/2503.04575, DOI: https://doi.org/10.1007/s11009-025-10219-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2503_04575.KernelNorm
public import Papers.arxiv_2503_04575.TruncatedMatrices

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Orthogonal Expansion and Mean Square Approximation Error for Fractional Brownian Motion

Formalization under standard Lean axioms of the 2D `L²([0, T]²)` kernel expansion and Parseval
identity, the Wiener–Legendre orthonormal Gaussian sequence, the orthogonal series expansion of
fractional Brownian motion, the finite-rank polynomial approximations `B̃_H` and `B̃_H^*`, the
exact mean square error formulas `ε` and `ε^*` (Theorem 2), the comparison `ε^* ≥ ε` (with
equality at `H = 1 / 2` and strict inequality at `H = 1 / 4`), the `T^{2H + 1}` error scaling law,
and the canonical `Measure.infinitePi` instantiation from Konstantin A. Rybakov, *On Approximate
Representation of Fractional Brownian Motion* (`arXiv:2503.04575v3`,
`Rybakov_arXiv_v3.tex`).

## Main declarations

- **2D `L²([0, T]²)` kernel expansion & Parseval identity**: `fbmKernelProdLp`,
  `inner_hatLegendreProdHilbertBasis_fbmKernelProdLp`, `hasSum_fbmKernelProdLp`,
  `hasSum_fbmKernelMatrix_sq`, `summable_fbmKernelMatrix_sq`, `tsum_fbmKernelMatrix_sq`,
  `tsum_tsum_fbmKernelMatrix_sq`.
- **Wiener–Legendre orthonormal Gaussian sequence & space-time atoms**: `L2SpaceTime`,
  `legendreGaussianAtom`, `orthonormal_legendreGaussianAtom`, `fbmSpectralSeries`,
  `hasSum_fbmSpectralSeries`, `norm_sq_fbmSpectralSeries`.
- **Polynomial approximations & Theorem 2 (`\label{thmApprox}`)**: `fbmTruncCoeff`,
  `fbmApproxCoeff`, `fbmPolyApprox`, `fbmPolyApproxStar`, `integral_fbmPolyApprox_eq_zero`,
  `integral_fbmPolyApproxStar_eq_zero`, `fbmPolyApproxLp`, `fbmPolyApproxStarLp`, `fbmApproxMSE`,
  `fbmApproxMSEStar`, `fbmApproxMSE_eq`, `fbmApproxMSEStar_eq`, `fbmApproxMSEStar_eq_add`,
  `fbmApproxMSE_le_fbmApproxMSEStar`, `fbmApproxMSEStar_half_eq`,
  `fbmApproxMSE_lt_fbmApproxMSEStar_witness`, `fbmApproxMSE_mul_scale`,
  `fbmApproxMSEStar_mul_scale`, `exists_canonical_wienerLegendre_seq`.

## Source correspondence

Read against `Rybakov_arXiv_v3.tex` (`arXiv:2503.04575v3`):
Section 3 (`\label{eqSpFBMFinite}`–`\label{eqSpFBMCoef}`, lines 170–178); Section 4, Remark 2
(2D series expansion in `L²([0, T]²)`, line 403); Section 5 (`\label{secSpFBM}`,
`\label{eqSpFBMFiniteApprox}`–`\label{eqSpFBMFiniteApproxPlus}`, `\label{thmApprox}`, and lines
424–538).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_04575

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Nat NNReal Topology

/-! ### 1. 2D `L²([0, T]²)` Kernel Expansion and Parseval Identity -/

section KernelParseval

/-- The `L²([0, T]²)` class of the fractional Brownian motion kernel `(t, τ) ↦ k_H(t, τ)` for
`0 < H < 1` and `0 < T`. -/
@[expose] def fbmKernelProdLp {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) :
    Lp ℝ 2 ((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Icc 0 T))) :=
  (memLp_fbmKernel_Icc_prod hH0 hH1 hT.le).toLp (fun p : ℝ × ℝ ↦ fbmKernel H p.1 p.2)

/-- Definitional formula for `fbmKernelProdLp`. -/
theorem fbmKernelProdLp_def {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) :
    fbmKernelProdLp hH0 hH1 hT =
      (memLp_fbmKernel_Icc_prod hH0 hH1 hT.le).toLp (fun p : ℝ × ℝ ↦ fbmKernel H p.1 p.2) := rfl

/-- Almost-everywhere representative of `fbmKernelProdLp`. -/
theorem coeFn_fbmKernelProdLp {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) :
    ⇑(fbmKernelProdLp hH0 hH1 hT) =ᵐ[
        (volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Icc 0 T))]
      fun p : ℝ × ℝ ↦ fbmKernel H p.1 p.2 :=
  (memLp_fbmKernel_Icc_prod hH0 hH1 hT.le).coeFn_toLp

/-- Inner product of the 2D Legendre tensor basis element `(i, j)` with `k_H` equals `K_{ij}^H`
(`\label{eqSpKH}`, line 138). -/
theorem inner_hatLegendreProdHilbertBasis_fbmKernelProdLp {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hT : 0 < T) (i j : ℕ) :
    inner ℝ (hatLegendreProdHilbertBasis T hT (i, j)) (fbmKernelProdLp hH0 hH1 hT) =
      fbmKernelMatrix H T i j := by
  rw [MeasureTheory.L2.inner_def, fbmKernelMatrix_eq_integral_prod hH0 hH1 hT i j]
  have hcongr : (∫ p : ℝ × ℝ,
        inner ℝ (hatLegendreProdHilbertBasis T hT (i, j) p) (fbmKernelProdLp hH0 hH1 hT p)
          ∂((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Icc 0 T)))) =
      ∫ p : ℝ × ℝ, hatLegendrePoly T i p.1 * hatLegendrePoly T j p.2 * fbmKernel H p.1 p.2
        ∂((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Icc 0 T))) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_hatLegendreProdHilbertBasis T hT (i, j),
      coeFn_fbmKernelProdLp hH0 hH1 hT] with p hp1 hp2
    rw [hp1, hp2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hcongr, Measure.prod_restrict]
  rfl

/-- **2D `L²([0, T]²)` orthogonal series expansion of `k_H`** (`\label{remOper}`, line 403):
`k_H = ∑_{i, j} K_{ij}^H (P̂(i, ·) ⊗ P̂(j, ·))` unconditionally in `L²([0, T]²)`. -/
theorem hasSum_fbmKernelProdLp {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) :
    HasSum (fun p : ℕ × ℕ ↦
        fbmKernelMatrix H T p.1 p.2 • hatLegendreProdHilbertBasis T hT p)
      (fbmKernelProdLp hH0 hH1 hT) := by
  have h := (hatLegendreProdHilbertBasis T hT).hasSum_repr (fbmKernelProdLp hH0 hH1 hT)
  refine h.congr_fun fun p ↦ ?_
  rw [HilbertBasis.repr_apply_apply,
    inner_hatLegendreProdHilbertBasis_fbmKernelProdLp hH0 hH1 hT p.1 p.2]

private lemma norm_sq_fbmKernelProdLp {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) :
    ‖fbmKernelProdLp hH0 hH1 hT‖ ^ 2 = T ^ (2 * H + 1) / (2 * H + 1) := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  have hcongr : (∫ p : ℝ × ℝ,
        inner ℝ (fbmKernelProdLp hH0 hH1 hT p) (fbmKernelProdLp hH0 hH1 hT p)
          ∂((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Icc 0 T)))) =
      ∫ p in (Set.Icc 0 T) ×ˢ (Set.Icc 0 T), fbmKernel H p.1 p.2 ^ 2 := by
    have hae : (∫ p : ℝ × ℝ,
          inner ℝ (fbmKernelProdLp hH0 hH1 hT p) (fbmKernelProdLp hH0 hH1 hT p)
            ∂((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Icc 0 T)))) =
        ∫ p : ℝ × ℝ, fbmKernel H p.1 p.2 ^ 2
          ∂((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Icc 0 T))) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_fbmKernelProdLp hH0 hH1 hT] with p hp
      rw [hp, RCLike.inner_apply, conj_trivial, sq]
    rw [hae, Measure.prod_restrict]
    rfl
  rw [hcongr, integral_sq_fbmKernel_Icc_prod hH0 hH1 hT.le]

/-- **2D Parseval `HasSum` identity** (`\label{thmApprox}`, line 488):
`HasSum (fun (i, j) ↦ (K_{ij}^H)^2) (T^{2H + 1} / (2H + 1))`. -/
theorem hasSum_fbmKernelMatrix_sq {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) :
    HasSum (fun p : ℕ × ℕ ↦ fbmKernelMatrix H T p.1 p.2 ^ 2)
      (T ^ (2 * H + 1) / (2 * H + 1)) := by
  have h := (hatLegendreProdHilbertBasis T hT).hasSum_norm_sq_inner (fbmKernelProdLp hH0 hH1 hT)
  rw [norm_sq_fbmKernelProdLp hH0 hH1 hT] at h
  refine h.congr_fun fun p ↦ ?_
  rw [inner_hatLegendreProdHilbertBasis_fbmKernelProdLp hH0 hH1 hT p.1 p.2, Real.norm_eq_abs,
    sq_abs]

/-- Square-summability of `(K_{ij}^H)_{i, j}` over `ℕ × ℕ` for `0 < H < 1` and `0 < T`. -/
theorem summable_fbmKernelMatrix_sq {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) :
    Summable (fun p : ℕ × ℕ ↦ fbmKernelMatrix H T p.1 p.2 ^ 2) :=
  (hasSum_fbmKernelMatrix_sq hH0 hH1 hT).summable

/-- **2D Parseval `tsum` identity** (`\label{thmApprox}`, line 488):
`∑' (i, j) : ℕ × ℕ, (K_{ij}^H)^2 = T^{2H + 1} / (2H + 1)`. -/
theorem tsum_fbmKernelMatrix_sq {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) :
    ∑' p : ℕ × ℕ, fbmKernelMatrix H T p.1 p.2 ^ 2 = T ^ (2 * H + 1) / (2 * H + 1) :=
  (hasSum_fbmKernelMatrix_sq hH0 hH1 hT).tsum_eq

/-- Iterated 2D Parseval identity `∑' i, ∑' j, (K_{ij}^H)^2 = T^{2H + 1} / (2H + 1)`
(`\label{thmApprox}`, line 488). -/
theorem tsum_tsum_fbmKernelMatrix_sq {H T : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) :
    ∑' i : ℕ, ∑' j : ℕ, fbmKernelMatrix H T i j ^ 2 = T ^ (2 * H + 1) / (2 * H + 1) := by
  rw [← (summable_fbmKernelMatrix_sq hH0 hH1 hT).tsum_prod, tsum_fbmKernelMatrix_sq hH0 hH1 hT]

end KernelParseval

/-! ### 2. Wiener–Legendre Orthonormal Gaussian Sequence & Space-Time Hilbert Space -/

section SpaceTimeOrthogonal

/-- The space-time Hilbert space `L²(Ω, P; L²([0, T]))` whose squared norm equals
`E[∫_0^T X(t)^2 dt]`. -/
abbrev L2SpaceTime {Ω : Type*} [MeasurableSpace Ω] (T : ℝ) (P : Measure Ω) : Type _ :=
  Lp (Lp ℝ 2 (volume.restrict (Set.Icc 0 T))) 2 P

section GaussianHelpers

private lemma memLp_of_hasLaw_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) :
    MemLp X 2 P := by
  have hid : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hmeas : AEStronglyMeasurable id (Measure.map X P) :=
    hX.map_eq.symm ▸ hid.aestronglyMeasurable
  exact (memLp_map_measure_iff hmeas hX.aemeasurable).mp (hX.map_eq.symm ▸ hid)

private lemma integral_eq_zero_of_hasLaw_stdGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) :
    ∫ ω, X ω ∂P = 0 := by
  rw [hX.integral_eq, integral_id_gaussianReal]

private lemma integral_sq_eq_one_of_hasLaw_stdGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) :
    ∫ ω, X ω ^ 2 ∂P = 1 := by
  rw [← integral_map hX.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (Measure.map X P)),
    hX.map_eq, TauCeti.Probability.integral_sq_gaussianReal]
  simp

private lemma integral_mul_eq_zero_of_iIndepFun_stdGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : ℕ → Ω → ℝ}
    (hV_indep : iIndepFun V P) (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P)
    {i j : ℕ} (hij : i ≠ j) :
    ∫ ω, V i ω * V j ω ∂P = 0 := by
  have hind : IndepFun (V i) (V j) P := hV_indep.indepFun hij
  have hi_int : Integrable (V i) P :=
    (memLp_of_hasLaw_stdGaussian (hV_law i)).integrable one_le_two
  have hj_int : Integrable (V j) P :=
    (memLp_of_hasLaw_stdGaussian (hV_law j)).integrable one_le_two
  have hmul : (∫ ω, V i ω * V j ω ∂P) = ∫ ω, (V i * V j) ω ∂P := rfl
  rw [hmul,
    hind.integral_mul_eq_mul_integral hi_int.aestronglyMeasurable hj_int.aestronglyMeasurable,
    integral_eq_zero_of_hasLaw_stdGaussian (hV_law i), zero_mul]

private lemma memLp_smul_basis {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (T : ℝ) (hT : 0 < T) {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) (i : ℕ) :
    MemLp (fun ω : Ω ↦ X ω • hatLegendreHilbertBasis T hT i) 2 P :=
  (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    (hatLegendreHilbertBasis T hT i)).comp_memLp' (memLp_of_hasLaw_stdGaussian hX)

/-- Orthonormal space-time atom `ω ↦ V_j(ω) • P̂_i` in `L²(Ω, P; L²([0, T]))`. -/
def legendreGaussianAtom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (T : ℝ) (hT : 0 < T) (V : ℕ → Ω → ℝ)
    (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) (p : ℕ × ℕ) :
    L2SpaceTime T P :=
  (memLp_smul_basis T hT (hV_law p.2) p.1).toLp
    (fun ω : Ω ↦ V p.2 ω • hatLegendreHilbertBasis T hT p.1)

private lemma coeFn_legendreGaussianAtom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (T : ℝ) (hT : 0 < T) (V : ℕ → Ω → ℝ)
    (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) (p : ℕ × ℕ) :
    ⇑(legendreGaussianAtom T hT V hV_law p) =ᵐ[P]
      fun ω : Ω ↦ V p.2 ω • hatLegendreHilbertBasis T hT p.1 :=
  (memLp_smul_basis T hT (hV_law p.2) p.1).coeFn_toLp

private lemma inner_legendreGaussianAtom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (T : ℝ) (hT : 0 < T) (V : ℕ → Ω → ℝ)
    (hV_indep : iIndepFun V P) (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P)
    (p q : ℕ × ℕ) :
    inner ℝ (legendreGaussianAtom T hT V hV_law p) (legendreGaussianAtom T hT V hV_law q) =
      if p = q then 1 else 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hcongr : (∫ ω : Ω,
        inner ℝ (legendreGaussianAtom T hT V hV_law p ω)
          (legendreGaussianAtom T hT V hV_law q ω) ∂P) =
      (∫ ω : Ω, V p.2 ω * V q.2 ω ∂P) *
        inner ℝ (hatLegendreHilbertBasis T hT p.1) (hatLegendreHilbertBasis T hT q.1) := by
    rw [← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_legendreGaussianAtom T hT V hV_law p,
      coeFn_legendreGaussianAtom T hT V hV_law q] with ω hp hq
    rw [hp, hq, inner_smul_left, inner_smul_right, conj_trivial]; ring
  rw [hcongr]
  by_cases hpq : p = q
  · subst hpq
    simp_rw [← sq]
    simp [integral_sq_eq_one_of_hasLaw_stdGaussian (hV_law p.2),
      (hatLegendreHilbertBasis T hT).orthonormal.1 p.1]
  · simp only [hpq, ↓reduceIte]
    by_cases h2 : p.2 = q.2
    · have h1 : p.1 ≠ q.1 := fun h1 ↦ hpq (Prod.ext h1 h2)
      rw [(hatLegendreHilbertBasis T hT).orthonormal.2 h1, mul_zero]
    · rw [integral_mul_eq_zero_of_iIndepFun_stdGaussian hV_indep hV_law h2, zero_mul]

/-- The family `{ω ↦ V_j(ω) P̂(i, ·)}_{(i, j) ∈ ℕ × ℕ}` is orthonormal in
`L²(Ω, P; L²([0, T]))` (`\label{thmApprox}`, line 480). -/
theorem orthonormal_legendreGaussianAtom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (T : ℝ) (hT : 0 < T) (V : ℕ → Ω → ℝ)
    (hV_indep : iIndepFun V P) (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) :
    Orthonormal ℝ (legendreGaussianAtom T hT V hV_law) := by
  rw [orthonormal_iff_ite]
  exact inner_legendreGaussianAtom T hT V hV_indep hV_law

private lemma hasSum_of_orthonormal_summable_sq {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {e : ι → E} (he : Orthonormal ℝ e)
    {c : ι → ℝ} (hc : Summable fun i ↦ c i ^ 2) :
    HasSum (fun i ↦ c i • e i) (∑' i, c i • e i) ∧
      ‖∑' i, c i • e i‖ ^ 2 = ∑' i, c i ^ 2 := by
  classical
  have horth : Pairwise fun i j ↦ inner ℝ (c i • e i) (c j • e j) = 0 := by
    intro i j hij
    rw [inner_smul_left, inner_smul_right, conj_trivial, he.2 hij, mul_zero, mul_zero]
  have hnorm_sq (i : ι) : ‖c i • e i‖ ^ 2 = c i ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, he.1 i, mul_one, sq_abs]
  have hs_norm (s : Finset ι) : ‖∑ i ∈ s, c i • e i‖ ^ 2 = ∑ i ∈ s, c i ^ 2 := by
    rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero
      (horth.set_pairwise (s : Set ι))]
    exact Finset.sum_congr rfl fun i _ ↦ hnorm_sq i
  have hdecomp_vec (A B : Finset ι) :
      ∑ i ∈ A, c i • e i = (∑ i ∈ A \ B, c i • e i) + ∑ i ∈ A ∩ B, c i • e i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hdecomp_sq (A B : Finset ι) :
      ∑ i ∈ A, c i ^ 2 = (∑ i ∈ A \ B, c i ^ 2) + ∑ i ∈ A ∩ B, c i ^ 2 := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hsum_vec : Summable fun i ↦ c i • e i := by
    rw [summable_iff_cauchySeq_finset, Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨B, hB⟩ := Metric.cauchySeq_iff.mp (summable_iff_cauchySeq_finset.mp hc)
      (ε ^ 2 / 2) (half_pos (sq_pos_of_pos hε))
    refine ⟨B, fun s hs t ht ↦ ?_⟩
    have hdiff_eq : (∑ i ∈ s, c i • e i) - (∑ i ∈ t, c i • e i) =
        (∑ i ∈ s \ t, c i • e i) - (∑ i ∈ t \ s, c i • e i) := by
      rw [hdecomp_vec s t, hdecomp_vec t s, Finset.inter_comm]
      abel
    have horth_diff : inner ℝ (∑ i ∈ s \ t, c i • e i) (∑ i ∈ t \ s, c i • e i) = 0 := by
      rw [sum_inner]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j hj ↦ horth ?_
      intro hij; subst hij; exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_sdiff.mp hi).1
    have hts : ∑ i ∈ t \ s, c i ^ 2 < ε ^ 2 / 2 := by
      have hus : (s ∪ t) \ s = t \ s := by ext x; simp
      have hst_sub : (∑ i ∈ s ∪ t, c i ^ 2) - (∑ i ∈ s, c i ^ 2) = ∑ i ∈ t \ s, c i ^ 2 := by
        rw [hdecomp_sq (s ∪ t) s, hus, Finset.union_inter_cancel_left]
        ring
      have hnonneg : 0 ≤ ∑ i ∈ t \ s, c i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hd := hB (s ∪ t) (hs.trans Finset.subset_union_left) s hs
      rw [Real.dist_eq, hst_sub, abs_of_nonneg hnonneg] at hd
      exact hd
    have hst : ∑ i ∈ s \ t, c i ^ 2 < ε ^ 2 / 2 := by
      have hut : (s ∪ t) \ t = s \ t := by ext x; simp
      have hts_sub : (∑ i ∈ s ∪ t, c i ^ 2) - (∑ i ∈ t, c i ^ 2) = ∑ i ∈ s \ t, c i ^ 2 := by
        rw [hdecomp_sq (s ∪ t) t, hut, Finset.union_inter_cancel_right]
        ring
      have hnonneg : 0 ≤ ∑ i ∈ s \ t, c i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hd := hB (s ∪ t) (ht.trans Finset.subset_union_right) t ht
      rw [Real.dist_eq, hts_sub, abs_of_nonneg hnonneg] at hd
      exact hd
    have hnorm_sq_lt : ‖(∑ i ∈ s, c i • e i) - (∑ i ∈ t, c i • e i)‖ ^ 2 < ε ^ 2 := by
      rw [hdiff_eq, norm_sub_sq_real, horth_diff, mul_zero, sub_zero, hs_norm (s \ t),
        hs_norm (t \ s)]
      linarith
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by simpa [sq] using hnorm_sq_lt)
  exact ⟨hsum_vec.hasSum,
    ((TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero horth hsum_vec.hasSum).congr_fun
      fun i ↦ (hnorm_sq i).symm).tsum_eq.symm⟩

private lemma integrable_sum_of_forall {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_eq_zero_of_forall {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P)
    (h0 : ∀ i ∈ s, ∫ ω, f i ω ∂P = 0) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_of_forall fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      h0 a (Finset.mem_insert_self a s),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)),
      add_zero]

end GaussianHelpers

/-- **Orthogonal series expansion of fractional Brownian motion**
(`B_H(t) = ∑_{i, j = 0}^∞ K_{ij}^H P̂(i, t) V_j`, `\label{eqSpFBMFinite}`–`\label{eqSpFBMCoef}`,
lines 171–175 and 472) in `L²(Ω, P; L²([0, T]))`. -/
def fbmSpectralSeries {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (H T : ℝ) (hT : 0 < T) (V : ℕ → Ω → ℝ)
    (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) :
    L2SpaceTime T P :=
  ∑' p : ℕ × ℕ, fbmKernelMatrix H T p.1 p.2 • legendreGaussianAtom T hT V hV_law p

/-- Unconditional `HasSum` convergence of `fbmSpectralSeries` in `L²(Ω, P; L²([0, T]))`. -/
theorem hasSum_fbmSpectralSeries {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (H T : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T)
    (V : ℕ → Ω → ℝ) (hV_indep : iIndepFun V P)
    (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) :
    HasSum (fun p : ℕ × ℕ ↦
        fbmKernelMatrix H T p.1 p.2 • legendreGaussianAtom T hT V hV_law p)
      (fbmSpectralSeries H T hT V hV_law) :=
  (hasSum_of_orthonormal_summable_sq (orthonormal_legendreGaussianAtom T hT V hV_indep hV_law)
    (summable_fbmKernelMatrix_sq hH0 hH1 hT)).1

/-- **Mean square `L²([0, T])` norm of `B_H`** (line 129 & `\label{eqKHSquaredNorm}`):
`E[∫_0^T B_H(t)^2 dt] = T^{2H + 1} / (2H + 1)`. -/
theorem norm_sq_fbmSpectralSeries {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (H T : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T)
    (V : ℕ → Ω → ℝ) (hV_indep : iIndepFun V P)
    (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) :
    ‖fbmSpectralSeries H T hT V hV_law‖ ^ 2 = T ^ (2 * H + 1) / (2 * H + 1) := by
  rw [fbmSpectralSeries,
    (hasSum_of_orthonormal_summable_sq (orthonormal_legendreGaussianAtom T hT V hV_indep hV_law)
      (summable_fbmKernelMatrix_sq hH0 hH1 hT)).2,
    tsum_fbmKernelMatrix_sq hH0 hH1 hT]

end SpaceTimeOrthogonal

/-! ### 3. Finite-Rank Polynomial Approximations and Theorem 2 (`\label{thmApprox}`) -/

section PolynomialApproximation

/-- Truncated spectral expansion coefficient `B̃_i^H = ∑_{j=0}^{L-1} K_{ij}^H V_j`
(`\label{eqSpFBMFiniteApprox}`, line 430). -/
def fbmTruncCoeff {Ω : Type*} (H T : ℝ) (L : ℕ) (V : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range L, fbmKernelMatrix H T i j * V j ω

/-- Approximate-matrix spectral expansion coefficient `B̃_i^{*,H} = ∑_{j=0}^{L-1} K̃_{ij}^H V_j`
(`\label{eqSpFBMFiniteApproxPlus}`, line 452). -/
def fbmApproxCoeff {Ω : Type*} (H T : ℝ) (L : ℕ) (V : ℕ → Ω → ℝ) (i : Fin L) (ω : Ω) : ℝ :=
  ∑ j : Fin L, approxKernelMatrix H T L i j * V j.1 ω

/-- Finite-rank polynomial approximation `B̃_H(t) = ∑_{i=0}^{L-1} B̃_i^H P̂(i, t)`
(`\label{eqSpFBMFiniteApprox}`, line 426). -/
def fbmPolyApprox {Ω : Type*} (H T : ℝ) (L : ℕ) (V : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range L, fbmTruncCoeff H T L V i ω * hatLegendrePoly T i t

/-- Approximate-matrix polynomial approximation `B̃_H^*(t) = ∑_{i=0}^{L-1} B̃_i^{*,H} P̂(i, t)`
(`\label{eqSpFBMFiniteApproxPlus}`, line 448). -/
def fbmPolyApproxStar {Ω : Type*} (H T : ℝ) (L : ℕ) (V : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin L, fbmApproxCoeff H T L V i ω * hatLegendrePoly T i.1 t

/-- Zero expectation `E[B̃_H(t)] = 0` for every `t ∈ ℝ` and `L ∈ ℕ` (line 511). -/
theorem integral_fbmPolyApprox_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (H T : ℝ) (L : ℕ) (V : ℕ → Ω → ℝ)
    (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) (t : ℝ) :
    ∫ ω : Ω, fbmPolyApprox H T L V t ω ∂P = 0 := by
  have hint (i : ℕ) :
      Integrable (fun ω : Ω ↦ fbmTruncCoeff H T L V i ω * hatLegendrePoly T i t) P :=
    (integrable_sum_of_forall fun j _ ↦
      ((memLp_of_hasLaw_stdGaussian (hV_law j)).integrable one_le_two).const_mul _).mul_const _
  unfold fbmPolyApprox
  refine integral_sum_eq_zero_of_forall (fun i _ ↦ hint i) fun i _ ↦ ?_
  rw [integral_mul_const]
  unfold fbmTruncCoeff
  have hzero : ∫ ω : Ω, ∑ j ∈ Finset.range L, fbmKernelMatrix H T i j * V j ω ∂P = 0 :=
    integral_sum_eq_zero_of_forall
      (fun j _ ↦ ((memLp_of_hasLaw_stdGaussian (hV_law j)).integrable one_le_two).const_mul _)
      fun j _ ↦ by
        rw [integral_const_mul, integral_eq_zero_of_hasLaw_stdGaussian (hV_law j), mul_zero]
  rw [hzero, zero_mul]

/-- Zero expectation `E[B̃_H^*(t)] = 0` for every `t ∈ ℝ` and `L ∈ ℕ` (line 511). -/
theorem integral_fbmPolyApproxStar_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (H T : ℝ) (L : ℕ) (V : ℕ → Ω → ℝ)
    (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) (t : ℝ) :
    ∫ ω : Ω, fbmPolyApproxStar H T L V t ω ∂P = 0 := by
  have hint (i : Fin L) :
      Integrable (fun ω : Ω ↦ fbmApproxCoeff H T L V i ω * hatLegendrePoly T i.1 t) P :=
    (integrable_sum_of_forall fun j _ ↦
      ((memLp_of_hasLaw_stdGaussian (hV_law j.1)).integrable one_le_two).const_mul _).mul_const _
  unfold fbmPolyApproxStar
  refine integral_sum_eq_zero_of_forall (fun i _ ↦ hint i) fun i _ ↦ ?_
  rw [integral_mul_const]
  unfold fbmApproxCoeff
  have hzero : ∫ ω : Ω, ∑ j : Fin L, approxKernelMatrix H T L i j * V j.1 ω ∂P = 0 :=
    integral_sum_eq_zero_of_forall
      (fun j _ ↦ ((memLp_of_hasLaw_stdGaussian (hV_law j.1)).integrable one_le_two).const_mul _)
      fun j _ ↦ by
        rw [integral_const_mul, integral_eq_zero_of_hasLaw_stdGaussian (hV_law j.1), mul_zero]
  rw [hzero, zero_mul]

/-- The space-time `L²(Ω, P; L²([0, T]))` element corresponding to `B̃_H(t)`
(`\label{eqSpFBMFiniteApprox}`, line 472). -/
def fbmPolyApproxLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (H T : ℝ) (hT : 0 < T) (L : ℕ) (V : ℕ → Ω → ℝ)
    (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) :
    L2SpaceTime T P :=
  ∑ p ∈ Finset.range L ×ˢ Finset.range L,
    fbmKernelMatrix H T p.1 p.2 • legendreGaussianAtom T hT V hV_law p

/-- The space-time `L²(Ω, P; L²([0, T]))` element corresponding to `B̃_H^*(t)`
(`\label{eqSpFBMFiniteApproxPlus}`, line 494). -/
def fbmPolyApproxStarLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (H T : ℝ) (hT : 0 < T) (L : ℕ) (V : ℕ → Ω → ℝ)
    (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) :
    L2SpaceTime T P :=
  ∑ i : Fin L, ∑ j : Fin L,
    approxKernelMatrix H T L i j • legendreGaussianAtom T hT V hV_law (i.1, j.1)

/-- Mean square approximation error `ε = E[∫_0^T (B_H(t) - B̃_H(t))^2 dt]` (line 458). -/
def fbmApproxMSE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (H T : ℝ) (hT : 0 < T) (L : ℕ)
    (V : ℕ → Ω → ℝ) (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) : ℝ :=
  ‖fbmSpectralSeries H T hT V hV_law -
    fbmPolyApproxLp H T hT L V hV_law‖ ^ 2

/-- Mean square approximation error `ε^* = E[∫_0^T (B_H(t) - B̃_H^*(t))^2 dt]` (line 458). -/
def fbmApproxMSEStar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (H T : ℝ) (hT : 0 < T) (L : ℕ)
    (V : ℕ → Ω → ℝ) (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) : ℝ :=
  ‖fbmSpectralSeries H T hT V hV_law -
    fbmPolyApproxStarLp H T hT L V hV_law‖ ^ 2

section ErrorProofHelpers

private lemma inner_fbmSpectralSeries_atom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (H T : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T)
    (V : ℕ → Ω → ℝ) (hV_indep : iIndepFun V P)
    (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) (q : ℕ × ℕ) :
    inner ℝ (fbmSpectralSeries H T hT V hV_law)
        (legendreGaussianAtom T hT V hV_law q) =
      fbmKernelMatrix H T q.1 q.2 := by
  have hsum := hasSum_fbmSpectralSeries H T hH0 hH1 hT V hV_indep hV_law
  have hinner : HasSum (fun p : ℕ × ℕ ↦
        inner ℝ (fbmKernelMatrix H T p.1 p.2 • legendreGaussianAtom T hT V hV_law p)
          (legendreGaussianAtom T hT V hV_law q))
      (inner ℝ (fbmSpectralSeries H T hT V hV_law)
        (legendreGaussianAtom T hT V hV_law q)) := by
    have h1 := (innerSL ℝ (legendreGaussianAtom T hT V hV_law q)).hasSum hsum
    simpa [innerSL_apply_apply, real_inner_comm, inner_smul_right] using h1
  have hsingle : HasSum (fun p : ℕ × ℕ ↦
        inner ℝ (fbmKernelMatrix H T p.1 p.2 • legendreGaussianAtom T hT V hV_law p)
          (legendreGaussianAtom T hT V hV_law q))
      (fbmKernelMatrix H T q.1 q.2) := by
    convert hasSum_single q (fun p hp ↦ ?_) using 1
    · simp only [inner_smul_left, conj_trivial,
        inner_legendreGaussianAtom T hT V hV_indep hV_law q q, ↓reduceIte, mul_one]
    · simp [inner_smul_left, inner_legendreGaussianAtom T hT V hV_indep hV_law p q, hp]
  exact hinner.unique hsingle

private lemma inner_fbmSpectralSeries_sub_approx_atom {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (H T : ℝ) (hH0 : 0 < H) (hH1 : H < 1)
    (hT : 0 < T) (L : ℕ) (V : ℕ → Ω → ℝ) (hV_indep : iIndepFun V P)
    (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) {q : ℕ × ℕ}
    (hq : q ∈ Finset.range L ×ˢ Finset.range L) :
    inner ℝ (fbmSpectralSeries H T hT V hV_law -
        fbmPolyApproxLp H T hT L V hV_law)
      (legendreGaussianAtom T hT V hV_law q) = 0 := by
  rw [inner_sub_left, inner_fbmSpectralSeries_atom H T hH0 hH1 hT V hV_indep hV_law q,
    fbmPolyApproxLp, sum_inner, Finset.sum_eq_single q]
  · simp only [inner_smul_left, conj_trivial,
      inner_legendreGaussianAtom T hT V hV_indep hV_law q q, ↓reduceIte, mul_one, sub_self]
  · intro p _ hpq
    simp [inner_smul_left, inner_legendreGaussianAtom T hT V hV_indep hV_law p q, hpq]
  · intro hnot; exact absurd hq hnot

private lemma norm_sq_sum_fin_atoms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (T : ℝ) (hT : 0 < T) (L : ℕ) (V : ℕ → Ω → ℝ)
    (hV_indep : iIndepFun V P) (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P)
    (M : Matrix (Fin L) (Fin L) ℝ) :
    ‖∑ i : Fin L, ∑ j : Fin L,
        M i j • legendreGaussianAtom T hT V hV_law (i.1, j.1)‖ ^ 2 =
      frobeniusNormSq M := by
  have he := orthonormal_legendreGaussianAtom T hT V hV_indep hV_law
  have horth_row : Pairwise fun i₁ i₂ : Fin L ↦
      inner ℝ (∑ j : Fin L, M i₁ j • legendreGaussianAtom T hT V hV_law (i₁.1, j.1))
        (∑ j : Fin L, M i₂ j • legendreGaussianAtom T hT V hV_law (i₂.1, j.1)) = 0 := by
    intro i₁ i₂ hi
    rw [sum_inner]
    refine Finset.sum_eq_zero fun j₁ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j₂ _ ↦ ?_
    have hne : (i₁.1, j₁.1) ≠ (i₂.1, j₂.1) := fun h ↦
      hi (Fin.ext (congrArg Prod.fst h))
    rw [inner_smul_left, inner_smul_right, conj_trivial, he.2 hne, mul_zero, mul_zero]
  have horth_col (i : Fin L) : Pairwise fun j₁ j₂ : Fin L ↦
      inner ℝ (M i j₁ • legendreGaussianAtom T hT V hV_law (i.1, j₁.1))
        (M i j₂ • legendreGaussianAtom T hT V hV_law (i.1, j₂.1)) = 0 := by
    intro j₁ j₂ hj
    have hne : (i.1, j₁.1) ≠ (i.1, j₂.1) := fun h ↦
      hj (Fin.ext (congrArg Prod.snd h))
    rw [inner_smul_left, inner_smul_right, conj_trivial, he.2 hne, mul_zero, mul_zero]
  rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero
      (horth_row.set_pairwise (↑(Finset.univ : Finset (Fin L)))), frobeniusNormSq_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero
    ((horth_col i).set_pairwise (↑(Finset.univ : Finset (Fin L))))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, he.1 (i.1, j.1), mul_one, sq_abs]

private lemma fbmPolyApproxLp_eq_sum_fin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (H T : ℝ) (hT : 0 < T) (L : ℕ) (V : ℕ → Ω → ℝ)
    (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) :
    fbmPolyApproxLp H T hT L V hV_law =
      ∑ i : Fin L, ∑ j : Fin L,
        truncMatrix (fbmKernelMatrix H T) L i j •
          legendreGaussianAtom T hT V hV_law (i.1, j.1) := by
  rw [fbmPolyApproxLp, Finset.sum_product, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

end ErrorProofHelpers

/-- **Theorem 2, first formula (`\label{thmApprox}`, line 464)**:
`ε = ‖k_H‖_{L²([0, T]²)}² - ‖K̄^H‖² = T^{2H + 1} / (2H + 1) - ‖K̄^H‖²`. -/
theorem fbmApproxMSE_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (H T : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) (L : ℕ)
    (V : ℕ → Ω → ℝ) (hV_indep : iIndepFun V P)
    (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) :
    fbmApproxMSE H T hT L V hV_law =
      T ^ (2 * H + 1) / (2 * H + 1) -
        frobeniusNormSq (truncMatrix (fbmKernelMatrix H T) L) := by
  have horth : inner ℝ
      (fbmSpectralSeries H T hT V hV_law - fbmPolyApproxLp H T hT L V hV_law)
      (fbmPolyApproxLp H T hT L V hV_law) = 0 := by
    conv_lhs => arg 3; rw [fbmPolyApproxLp]
    rw [inner_sum]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    rw [inner_smul_right,
      inner_fbmSpectralSeries_sub_approx_atom H T hH0 hH1 hT L V hV_indep hV_law hq, mul_zero]
  have hpyth : ‖fbmSpectralSeries H T hT V hV_law‖ ^ 2 =
      fbmApproxMSE H T hT L V hV_law +
        ‖fbmPolyApproxLp H T hT L V hV_law‖ ^ 2 := by
    have hsplit : fbmSpectralSeries H T hT V hV_law =
        (fbmSpectralSeries H T hT V hV_law - fbmPolyApproxLp H T hT L V hV_law) +
          fbmPolyApproxLp H T hT L V hV_law := (sub_add_cancel _ _).symm
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, horth, mul_zero, add_zero, fbmApproxMSE]
  rw [norm_sq_fbmSpectralSeries H T hH0 hH1 hT V hV_indep hV_law,
    fbmPolyApproxLp_eq_sum_fin H T hT L V hV_law,
    norm_sq_sum_fin_atoms T hT L V hV_indep hV_law] at hpyth
  linarith

/-- **Theorem 2, second formula (`\label{thmApprox}`, line 464)**:
`ε^* = ‖k_H‖_{L²([0, T]²)}² - ‖K̄^H‖² + ‖K̄^H - K̃^H‖²`. -/
theorem fbmApproxMSEStar_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (H T : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) (L : ℕ)
    (V : ℕ → Ω → ℝ) (hV_indep : iIndepFun V P)
    (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) :
    fbmApproxMSEStar H T hT L V hV_law =
      T ^ (2 * H + 1) / (2 * H + 1) -
        frobeniusNormSq (truncMatrix (fbmKernelMatrix H T) L) +
        frobeniusNormSq (truncMatrix (fbmKernelMatrix H T) L - approxKernelMatrix H T L) := by
  have hdiff_trunc : fbmPolyApproxLp H T hT L V hV_law -
      fbmPolyApproxStarLp H T hT L V hV_law =
      ∑ i : Fin L, ∑ j : Fin L,
        (truncMatrix (fbmKernelMatrix H T) L - approxKernelMatrix H T L) i j •
          legendreGaussianAtom T hT V hV_law (i.1, j.1) := by
    rw [fbmPolyApproxLp_eq_sum_fin H T hT L V hV_law, fbmPolyApproxStarLp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.sub_apply, sub_smul]
  have horth : inner ℝ
      (fbmSpectralSeries H T hT V hV_law - fbmPolyApproxLp H T hT L V hV_law)
      (fbmPolyApproxLp H T hT L V hV_law - fbmPolyApproxStarLp H T hT L V hV_law) = 0 := by
    rw [hdiff_trunc, inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hij : (i.1, j.1) ∈ Finset.range L ×ˢ Finset.range L :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr i.2, Finset.mem_range.mpr j.2⟩
    rw [inner_smul_right,
      inner_fbmSpectralSeries_sub_approx_atom H T hH0 hH1 hT L V hV_indep hV_law hij, mul_zero]
  have hsplit : fbmSpectralSeries H T hT V hV_law -
      fbmPolyApproxStarLp H T hT L V hV_law =
      (fbmSpectralSeries H T hT V hV_law - fbmPolyApproxLp H T hT L V hV_law) +
        (fbmPolyApproxLp H T hT L V hV_law - fbmPolyApproxStarLp H T hT L V hV_law) := by
    abel
  rw [fbmApproxMSEStar, hsplit, norm_add_sq_real, horth, mul_zero, add_zero, ← fbmApproxMSE,
    fbmApproxMSE_eq H T hH0 hH1 hT L V hV_indep hV_law, hdiff_trunc,
    norm_sq_sum_fin_atoms T hT L V hV_indep hV_law]

/-- Relation `ε^* = ε + ‖K̄^H - K̃^H‖²` (line 509). -/
theorem fbmApproxMSEStar_eq_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (H T : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) (L : ℕ)
    (V : ℕ → Ω → ℝ) (hV_indep : iIndepFun V P)
    (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) :
    fbmApproxMSEStar H T hT L V hV_law =
      fbmApproxMSE H T hT L V hV_law +
        frobeniusNormSq (truncMatrix (fbmKernelMatrix H T) L - approxKernelMatrix H T L) := by
  rw [fbmApproxMSEStar_eq H T hH0 hH1 hT L V hV_indep hV_law,
    fbmApproxMSE_eq H T hH0 hH1 hT L V hV_indep hV_law]

/-- Inequality `ε ≤ ε^*` for all `H ∈ (0, 1)`, `T > 0`, and `L ∈ ℕ` (line 509). -/
theorem fbmApproxMSE_le_fbmApproxMSEStar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (H T : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) (L : ℕ)
    (V : ℕ → Ω → ℝ) (hV_indep : iIndepFun V P)
    (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) :
    fbmApproxMSE H T hT L V hV_law ≤
      fbmApproxMSEStar H T hT L V hV_law := by
  rw [fbmApproxMSEStar_eq_add H T hH0 hH1 hT L V hV_indep hV_law]
  exact le_add_of_nonneg_right (frobeniusNormSq_nonneg _)

/-- At `H = 1 / 2`, `ε^* = ε` for all `T > 0` and `L ∈ ℕ` (line 509). -/
theorem fbmApproxMSEStar_half_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (T : ℝ) (hT : 0 < T) (L : ℕ)
    (V : ℕ → Ω → ℝ) (hV_indep : iIndepFun V P)
    (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) :
    fbmApproxMSEStar (1 / 2) T hT L V hV_law =
      fbmApproxMSE (1 / 2) T hT L V hV_law := by
  rw [fbmApproxMSEStar_eq_add (1 / 2) T (by norm_num) (by norm_num) hT L V hV_indep hV_law,
    approxKernelMatrix_half_eq_truncMatrix hT L, sub_self,
    (frobeniusNormSq_eq_zero_iff (0 : Matrix (Fin L) (Fin L) ℝ)).mpr rfl, add_zero]

/-- At `(H, T, L) = (1 / 4, 1, 1)`, `ε < ε^*` strictly (line 509). -/
theorem fbmApproxMSE_lt_fbmApproxMSEStar_witness {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (V : ℕ → Ω → ℝ) (hV_indep : iIndepFun V P)
    (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) :
    fbmApproxMSE (1 / 4) 1 zero_lt_one 1 V hV_law <
      fbmApproxMSEStar (1 / 4) 1 zero_lt_one 1 V hV_law := by
  rw [fbmApproxMSEStar_eq_add (1 / 4) 1 (by norm_num) (by norm_num) zero_lt_one 1 V hV_indep hV_law]
  have hpos : 0 < frobeniusNormSq
      (truncMatrix (fbmKernelMatrix (1 / 4) 1) 1 - approxKernelMatrix (1 / 4) 1 1) := by
    refine lt_of_le_of_ne (frobeniusNormSq_nonneg _) (Ne.symm ?_)
    rw [ne_eq, frobeniusNormSq_eq_zero_iff, sub_eq_zero]
    exact approxKernelMatrix_ne_truncMatrix_witness.symm
  linarith

/-- **`T^{2H + 1}` scaling of `ε`** (line 537):
`ε(H, T, L) = T^{2H + 1} ε(H, 1, L)` for `0 < H < 1` and `0 < T`. -/
theorem fbmApproxMSE_mul_scale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (H T : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) (L : ℕ)
    (V : ℕ → Ω → ℝ) (hV_indep : iIndepFun V P)
    (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) :
    fbmApproxMSE H T hT L V hV_law =
      T ^ (2 * H + 1) * fbmApproxMSE H 1 zero_lt_one L V hV_law := by
  rw [fbmApproxMSE_eq H T hH0 hH1 hT L V hV_indep hV_law,
    fbmApproxMSE_eq H 1 hH0 hH1 zero_lt_one L V hV_indep hV_law,
    frobeniusNormSq_truncMatrix_fbmKernelMatrix_mul_scale hH0 hH1 hT L,
    Real.one_rpow]
  ring

/-- **`T^{2H + 1}` scaling of `ε^*`** (line 537):
`ε^*(H, T, L) = T^{2H + 1} ε^*(H, 1, L)` for `0 < H < 1` and `0 < T`. -/
theorem fbmApproxMSEStar_mul_scale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (H T : ℝ) (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) (L : ℕ)
    (V : ℕ → Ω → ℝ) (hV_indep : iIndepFun V P)
    (hV_law : ∀ j, HasLaw (V j) (gaussianReal 0 1) P) :
    fbmApproxMSEStar H T hT L V hV_law =
      T ^ (2 * H + 1) * fbmApproxMSEStar H 1 zero_lt_one L V hV_law := by
  rw [fbmApproxMSEStar_eq H T hH0 hH1 hT L V hV_indep hV_law,
    fbmApproxMSEStar_eq H 1 hH0 hH1 zero_lt_one L V hV_indep hV_law,
    frobeniusNormSq_truncMatrix_fbmKernelMatrix_mul_scale hH0 hH1 hT L,
    frobeniusNormSq_trunc_sub_approx_mul_scale hH0 hH1 hT L,
    Real.one_rpow]
  ring

/-- **Canonical non-vacuity instantiation**: on the infinite Gaussian product space
`Ω = ℕ → ℝ` equipped with `P = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)`, the
coordinate projections `V_j(ω) = ω_j` satisfy all standing hypotheses of Theorem 2
(`IsProbabilityMeasure P`, `iIndepFun V P`, and `∀ j, HasLaw (V j) (gaussianReal 0 1) P`). -/
theorem exists_canonical_wienerLegendre_seq :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P),
      iIndepFun (fun (j : ℕ) (ω : ℕ → ℝ) ↦ ω j) P ∧
        ∀ j : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω j) (gaussianReal 0 1) P := by
  let μ : ℕ → Measure ℝ := fun _ ↦ gaussianReal 0 1
  have hμ : ∀ j : ℕ, IsProbabilityMeasure (μ j) := fun _ ↦ inferInstance
  refine ⟨Measure.infinitePi μ, inferInstance,
    ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id, fun j ↦ ?_⟩
  refine ⟨measurable_pi_apply j |>.aemeasurable, ?_⟩
  exact Measure.infinitePi_map_eval (μ := μ) j

end PolynomialApproximation

end Papers.arxiv_2503_04575
