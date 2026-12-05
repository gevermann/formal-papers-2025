module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric A. Carlen, Gustavo Posta, and Imre Péter
   Tóth, "Spectral Gap for the Stochastic Exchange Model", arXiv:2504.13533 (v2),
   https://arxiv.org/abs/2504.13533, DOI: https://doi.org/10.1016/j.spa.2025.104769. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2504_13533.Simplex
public import Papers.arxiv_2504_13533.Slice

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# The single-particle correlation operator `K`, spectrum, and conditional moment bounds

This module defines the single-particle correlation operator `K : K_N →L[ℝ] K_N` on the
one-coordinate Hilbert space `K_N = L²([0, N], ν_N)`, establishes its relation
`P_j (ι_i φ) = ι_j (K φ)` (`i ≠ j`), self-adjointness, contraction property, and slice-integral
formula, constructs the Gram-Schmidt orthonormal polynomial basis `{ϕ_n}_{n ≥ 0}` of `K_N`, proves
that `K ϕ_n = κ_n ϕ_n` with `κ_n = (-1)^n n! (N - 2)! / (n + N - 2)!` and `|κ_{n+1}| ≤ |κ_n|`
(Theorem `\label{KOPSPEC}`), evaluates the leading eigenvalues and eigenfunctions, and derives the
conditional second- and fourth-moment bounds of Lemma `\label{SUPBND1}`.

## Main declarations

* `Papers.«arxiv-2504.13533».corrOp`: the correlation operator
  `K : MarginalSpace N →L[ℝ] MarginalSpace N`.
* `Papers.«arxiv-2504.13533».sliceAvgOp_coordEmbed_ne` and
  `Papers.«arxiv-2504.13533».coordProjOp_coordEmbed_ne`: off-diagonal coordinate relation
  `P_j (ι_i φ) = ι_j (K φ)`.
* `Papers.«arxiv-2504.13533».corrOp_symm`, `Papers.«arxiv-2504.13533».corrOp_isSymmetric`, and
  `Papers.«arxiv-2504.13533».norm_corrOp_le`: symmetry and operator norm bound `‖K‖ ≤ 1`.
* `Papers.«arxiv-2504.13533».coeFn_corrOp_eq_integral` and
  `Papers.«arxiv-2504.13533».coeFn_corrOp_two`: explicit integral and `N = 2` reflection formulas.
* `Papers.«arxiv-2504.13533».monomialLp`, `Papers.«arxiv-2504.13533».linearIndependent_monomialLp`,
  and `Papers.«arxiv-2504.13533».span_monomialLp_dense`: `L²(ν_N)` monomials, linear independence,
  and density of polynomials.
* `Papers.«arxiv-2504.13533».orthoPoly` and `Papers.«arxiv-2504.13533».orthoPolyBasis`:
  Gram-Schmidt orthonormal polynomial basis `{ϕ_n}_{n ≥ 0}` of `MarginalSpace N`.
* `Papers.«arxiv-2504.13533».corrEigenval`, `Papers.«arxiv-2504.13533».corrOp_orthoPoly`, and
  `Papers.«arxiv-2504.13533».abs_corrEigenval_antitone`: exact eigenvalues `κ_n`, eigenfunction
  equation `K ϕ_n = κ_n ϕ_n`, and monotone decay `|κ_{n+1}| ≤ |κ_n|` (Theorem `\label{KOPSPEC}`).
* `Papers.«arxiv-2504.13533».norm_corrOp_le_of_ortho_zero` and
  `Papers.«arxiv-2504.13533».norm_corrOp_le_of_ortho_zero_one`: spectral norm bounds on the
  orthogonal complements of `ϕ_0` and `span{ϕ_0, ϕ_1}`.
* `Papers.«arxiv-2504.13533».condExp_coord_sq_given_coord`,
  `Papers.«arxiv-2504.13533».condExp_coord_sq_given_coord_le`,
  `Papers.«arxiv-2504.13533».condExp_coord_sq_given_pair`,
  `Papers.«arxiv-2504.13533».condExp_coord_sq_given_pair_le`,
  `Papers.«arxiv-2504.13533».condExp_coord_pow_four_given_coord`, and
  `Papers.«arxiv-2504.13533».condExp_coord_pow_four_given_coord_le`: Lemma `\label{SUPBND1}`.

## Source correspondence

From `arXiv:2504.13533v2` (`SESGv2.tex`, Section 3):
* Definition `\label{KOPDEF}`, `\label{PKREL}`, `\label{Kform}` -> `corrOp`,
  `coordProjOp_coordEmbed_ne`, `corrOp_symm`, `coeFn_corrOp_eq_integral`.
* Equations `\label{Kpoly1}`, `\label{BETAINT}` -> `corrOp_monomialLp_eq_sub_pow`.
* Theorem `\label{KOPSPEC}`, `\label{KAPPn}`, `\label{Kpoly2}`, `\label{Kpoly2EF}` ->
  `orthoPoly`, `orthoPolyBasis`, `corrEigenval`, `corrOp_orthoPoly`, `abs_corrEigenval_antitone`,
  `corrEigenval_zero`, `corrEigenval_one`, `corrEigenval_two`, `orthoPoly_zero`,
  `coeFn_orthoPoly_one`.
* Lemma `\label{SUPBND1}` -> `condExp_coord_sq_given_coord`, `condExp_coord_sq_given_coord_le`,
  `condExp_coord_sq_given_pair`, `condExp_coord_sq_given_pair_le`,
  `condExp_coord_pow_four_given_coord`, `condExp_coord_pow_four_given_coord_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2504_13533

/-! ### The correlation operator `K` (`\label{KOPDEF}`) -/

section CorrelationOperator

/-- The single-particle correlation operator `K : K_N →L[ℝ] K_N` (Definition `\label{KOPDEF}`),
defined as `ι_{N-1}^* ∘ ι_0`. -/
def corrOp (N : ℕ) (hN : 2 ≤ N) : MarginalSpace N →L[ℝ] MarginalSpace N :=
  (sliceAvgOp N hN ⟨N - 1, by omega⟩).comp (coordEmbed N hN ⟨0, by omega⟩).toContinuousLinearMap

private theorem inner_coordEmbed_pair_eq_integral {N : ℕ} (hN : 2 ≤ N) (i j : Fin N)
    (φ ψ : MarginalSpace N) :
    ⟪coordEmbed N hN i φ, coordEmbed N hN j ψ⟫_ℝ =
      ∫ η, φ (η i) * ψ (η j) ∂uniformSimplexMeasure N 1 := by
  simp only [L2.inner_def, Real.inner_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_coordEmbed N hN i φ, coeFn_coordEmbed N hN j ψ] with η hηi hηj
  rw [hηi, hηj, mul_comm]

private theorem exists_perm_pair {N : ℕ} {a b i j : Fin N} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ e : Equiv.Perm (Fin N), e a = i ∧ e b = j := by
  let e1 : Equiv.Perm (Fin N) := Equiv.swap a i
  let b' : Fin N := e1 b
  have hb'i : b' ≠ i := by
    intro h
    have : e1 b = e1 a := by simpa [b', e1] using h
    exact hab (e1.injective this).symm
  let e2 : Equiv.Perm (Fin N) := Equiv.swap b' j
  refine ⟨e1.trans e2, ?_, ?_⟩
  · simp only [Equiv.trans_apply, e1, Equiv.swap_apply_left, e2]
    exact Equiv.swap_apply_of_ne_of_ne hb'i.symm hij
  · simp only [Equiv.trans_apply, b', e2, Equiv.swap_apply_left]

/-- Off-diagonal composition `ι_j^* (ι_i φ) = K φ` for all `i ≠ j` by permutation symmetry. -/
theorem sliceAvgOp_coordEmbed_ne {N : ℕ} (hN : 2 ≤ N) {i j : Fin N} (hij : i ≠ j)
    (φ : MarginalSpace N) :
    sliceAvgOp N hN j (coordEmbed N hN i φ) = corrOp N hN φ := by
  refine ext_inner_right ℝ fun ψ ↦ ?_
  let a : Fin N := ⟨0, by omega⟩
  let b : Fin N := ⟨N - 1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]; omega
  obtain ⟨e, hea, heb⟩ := exists_perm_pair hab hij
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hL_apply : ∀ (η : EuclideanSpace ℝ (Fin N)) (k : Fin N), L η (e k) = η k := by
    intro η k
    rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.symm_apply_apply]
  have hperm := uniformSimplexMeasure_perm 1 e
  have hmeas_int : Integrable (fun η : EuclideanSpace ℝ (Fin N) ↦ φ (η i) * ψ (η j))
      (uniformSimplexMeasure N 1) := by
    have hmul := (Lp.memLp (coordEmbed N hN i φ)).integrable_mul
      (Lp.memLp (coordEmbed N hN j ψ))
    refine hmul.congr ?_
    filter_upwards [coeFn_coordEmbed N hN i φ, coeFn_coordEmbed N hN j ψ] with η hηi hηj
    simp [hηi, hηj]
  rw [inner_sliceAvgOp_eq, inner_coordEmbed_pair_eq_integral hN i j φ ψ, corrOp,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    inner_sliceAvgOp_eq, inner_coordEmbed_pair_eq_integral hN a b φ ψ]
  calc ∫ η, φ (η i) * ψ (η j) ∂uniformSimplexMeasure N 1
      = ∫ η, φ (η i) * ψ (η j) ∂(uniformSimplexMeasure N 1).map L := by rw [hperm]
    _ = ∫ η, φ ((L η) i) * ψ ((L η) j) ∂uniformSimplexMeasure N 1 :=
          integral_map L.continuous.measurable.aemeasurable
            (hperm.symm ▸ hmeas_int.aestronglyMeasurable)
    _ = ∫ η, φ (η a) * ψ (η b) ∂uniformSimplexMeasure N 1 := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
          dsimp only
          rw [← hea, ← heb, hL_apply η a, hL_apply η b]

/-- Relation `P_j (ι_i φ) = ι_j (K φ)` for `i ≠ j` (equation `\label{PKREL}`). -/
theorem coordProjOp_coordEmbed_ne {N : ℕ} (hN : 2 ≤ N) {i j : Fin N} (hij : i ≠ j)
    (φ : MarginalSpace N) :
    coordProjOp N j (coordEmbed N hN i φ) = coordEmbed N hN j (corrOp N hN φ) := by
  rw [← DFunLike.congr_fun (coordEmbed_comp_sliceAvgOp N hN j) _,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    sliceAvgOp_coordEmbed_ne hN hij φ]

/-- `corrOp N hN` is symmetric on `MarginalSpace N`. -/
theorem corrOp_symm {N : ℕ} (hN : 2 ≤ N) (φ ψ : MarginalSpace N) :
    ⟪corrOp N hN φ, ψ⟫_ℝ = ⟪φ, corrOp N hN ψ⟫_ℝ := by
  let a : Fin N := ⟨0, by omega⟩
  let b : Fin N := ⟨N - 1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]; omega
  calc ⟪corrOp N hN φ, ψ⟫_ℝ
      = ⟪sliceAvgOp N hN b (coordEmbed N hN a φ), ψ⟫_ℝ := rfl
    _ = ⟪coordEmbed N hN a φ, coordEmbed N hN b ψ⟫_ℝ := inner_sliceAvgOp_eq N hN b _ ψ
    _ = ⟪coordEmbed N hN b ψ, coordEmbed N hN a φ⟫_ℝ := real_inner_comm _ _
    _ = ⟪sliceAvgOp N hN a (coordEmbed N hN b ψ), φ⟫_ℝ := (inner_sliceAvgOp_eq N hN a _ φ).symm
    _ = ⟪corrOp N hN ψ, φ⟫_ℝ := by rw [sliceAvgOp_coordEmbed_ne hN hab.symm ψ]
    _ = ⟪φ, corrOp N hN ψ⟫_ℝ := real_inner_comm _ _

/-- Cross-coordinate inner product identity `⟪ι_i φ, ι_j ψ⟫ = ⟪φ, K ψ⟫` for `i ≠ j`. -/
theorem inner_coordEmbed_ne {N : ℕ} (hN : 2 ≤ N) {i j : Fin N} (hij : i ≠ j)
    (φ ψ : MarginalSpace N) :
    ⟪coordEmbed N hN i φ, coordEmbed N hN j ψ⟫_ℝ = ⟪φ, corrOp N hN ψ⟫_ℝ := by
  rw [← inner_sliceAvgOp_eq, sliceAvgOp_coordEmbed_ne hN hij φ, corrOp_symm]

/-- `corrOp N hN` is symmetric as a linear map. -/
theorem corrOp_isSymmetric {N : ℕ} (hN : 2 ≤ N) :
    (corrOp N hN).toLinearMap.IsSymmetric :=
  corrOp_symm hN

/-- `corrOp N hN` is a contraction: `‖corrOp N hN‖ ≤ 1`. -/
theorem norm_corrOp_le {N : ℕ} (hN : 2 ≤ N) : ‖corrOp N hN‖ ≤ 1 := by
  calc ‖corrOp N hN‖
      ≤ ‖sliceAvgOp N hN ⟨N - 1, by omega⟩‖ *
          ‖(coordEmbed N hN ⟨0, by omega⟩).toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 :=
        mul_le_mul (norm_sliceAvgOp_le N hN _) (LinearIsometry.norm_toContinuousLinearMap_le _)
          (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

/-- `corrOp N hN` fixes the constant function `1`. -/
@[simp]
theorem corrOp_marginalConstOne {N : ℕ} (hN : 2 ≤ N) :
    corrOp N hN (marginalConstOne N) = marginalConstOne N := by
  rw [corrOp, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    coordEmbed_constOne, ← coordEmbed_constOne N hN ⟨N - 1, by omega⟩, sliceAvgOp_coordEmbed]

/-- For `N = 2`, `corrOp` acts as reflection `φ(η) ↦ φ(2 - η)`. -/
theorem coeFn_corrOp_two (φ : MarginalSpace 2) :
    (corrOp 2 (by omega) φ : ℝ → ℝ) =ᵐ[marginalMeasure 2] fun η ↦ φ (2 - η) := by
  have _ : IsProbabilityMeasure (uniformSimplexMeasure 1 1) :=
    isProbabilityMeasure_uniformSimplexMeasure (by omega) 1
  have hmp := measurePreserving_sliceMapAt (by omega : 2 ≤ 2) (1 : Fin 2)
  have hae_prod : ∀ᵐ η ∂marginalMeasure 2,
      (fun ξ ↦ (coordEmbed 2 (by omega) (0 : Fin 2) φ)
        (sliceMapAt 2 (by omega) (1 : Fin 2) η ξ)) =ᵐ[uniformSimplexMeasure 1 1]
      fun ξ ↦ φ ((sliceMapAt 2 (by omega) (1 : Fin 2) η ξ) (0 : Fin 2)) :=
    Measure.ae_ae_of_ae_prod
      (hmp.quasiMeasurePreserving.ae (coeFn_coordEmbed 2 (by omega) (0 : Fin 2) φ))
  have hae_simp : ∀ᵐ ξ ∂uniformSimplexMeasure 1 1, ξ (0 : Fin 1) = 1 := by
    filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (N := 1) (by omega) one_pos] with
      ξ hξ
    have hsum := sum_of_mem_energySimplex (by omega : 1 ≤ 1) hξ
    simpa using hsum
  refine (coeFn_sliceAvgOp 2 (by omega) (1 : Fin 2) (coordEmbed 2 (by omega) (0 : Fin 2) φ)).trans
    ?_
  filter_upwards [hae_prod] with η hη
  have hpt : (fun ξ ↦ (coordEmbed 2 (by omega) (0 : Fin 2) φ)
      (sliceMapAt 2 (by omega) (1 : Fin 2) η ξ)) =ᵐ[uniformSimplexMeasure 1 1]
      fun _ ↦ φ (2 - η) := by
    filter_upwards [hη, hae_simp] with ξ hξ1 hξ0
    rw [hξ1, sliceMapAt_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
    have hidx : (insertCoordEquiv (by omega : 1 ≤ 2) (1 : Fin 2)).symm
        ⟨(0 : Fin 2), by decide⟩ = (0 : Fin 1) := by ext; simp
    rw [hidx, hξ0]
    norm_num
  rw [integral_congr_ae hpt, integral_const]
  simp

/-- Integral representation of `corrOp` for `3 ≤ N` (equation `\label{Kform}`). -/
theorem coeFn_corrOp_eq_integral {N : ℕ} (hN : 3 ≤ N) (φ : MarginalSpace N) :
    (corrOp N (by omega) φ : ℝ → ℝ) =ᵐ[marginalMeasure N]
      fun η ↦ ∫ x, φ (((N : ℝ) - η) / ((N : ℝ) - 1) * x) ∂marginalMeasure (N - 1) := by
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨N - 1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]; omega
  let i' : Fin (N - 1) := (insertCoordEquiv (by omega) j).symm ⟨i, hij⟩
  have hmp := measurePreserving_sliceMapAt (by omega : 2 ≤ N) j
  have hae_prod : ∀ᵐ η ∂marginalMeasure N,
      (fun ξ ↦ (coordEmbed N (by omega) i φ) (sliceMapAt N (by omega) j η ξ))
        =ᵐ[uniformSimplexMeasure (N - 1) 1]
      fun ξ ↦ φ ((sliceMapAt N (by omega) j η ξ) i) :=
    Measure.ae_ae_of_ae_prod
      (hmp.quasiMeasurePreserving.ae (coeFn_coordEmbed N (by omega) i φ))
  refine (coeFn_sliceAvgOp N (by omega) j (coordEmbed N (by omega) i φ)).trans ?_
  filter_upwards [hae_prod] with η hη
  rw [integral_congr_ae hη]
  have hmap := map_coordProj_uniformSimplexMeasure (by omega : 2 ≤ N - 1) i'
  have hproj : Measurable (fun ξ : EuclideanSpace ℝ (Fin (N - 1)) ↦ ξ i') :=
    (PiLp.continuous_apply 2 (fun _ : Fin (N - 1) ↦ ℝ) i').measurable
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ φ (((N : ℝ) - η) / ((N : ℝ) - 1) * x)) (marginalMeasure (N - 1)) :=
    ((Lp.stronglyMeasurable φ).comp_measurable
      (continuous_const_mul (((N : ℝ) - η) / ((N : ℝ) - 1))).measurable).aestronglyMeasurable
  calc ∫ ξ, φ ((sliceMapAt N (by omega) j η ξ) i) ∂uniformSimplexMeasure (N - 1) 1
      = ∫ ξ, φ (((N : ℝ) - η) / ((N : ℝ) - 1) * ξ i') ∂uniformSimplexMeasure (N - 1) 1 := by
          simp only [sliceMapAt_apply_ne hij, i']
    _ = ∫ x, φ (((N : ℝ) - η) / ((N : ℝ) - 1) * x)
          ∂(uniformSimplexMeasure (N - 1) 1).map (fun ξ ↦ ξ i') :=
          (integral_map hproj.aemeasurable (hmap.symm ▸ hmeas)).symm
    _ = ∫ x, φ (((N : ℝ) - η) / ((N : ℝ) - 1) * x) ∂marginalMeasure (N - 1) := by
          rw [hmap]

end CorrelationOperator

/-! ### Monomials, polynomial density, and Gram-Schmidt orthogonal polynomials -/

section OrthogonalPolynomials

/-- The `n`-th monomial `p_n(η) = η ^ n` in `MarginalSpace N`. -/
def monomialLp (N : ℕ) (hN : 2 ≤ N) (n : ℕ) : MarginalSpace N :=
  (memLp_pow_marginalMeasure hN n 2).toLp (fun η ↦ η ^ n)

/-- Pointwise a.e. value of `monomialLp`. -/
theorem coeFn_monomialLp (N : ℕ) (hN : 2 ≤ N) (n : ℕ) :
    (monomialLp N hN n : ℝ → ℝ) =ᵐ[marginalMeasure N] fun η ↦ η ^ n :=
  (memLp_pow_marginalMeasure hN n 2).coeFn_toLp

/-- `monomialLp N hN 0` equals `marginalConstOne N`. -/
@[simp]
theorem monomialLp_zero (N : ℕ) (hN : 2 ≤ N) :
    monomialLp N hN 0 = marginalConstOne N := by
  ext1
  refine (coeFn_monomialLp N hN 0).trans ?_
  filter_upwards [coeFn_marginalConstOne N] with η hη
  simp [hη]

private theorem coeFn_finset_sum_monomialLp {N : ℕ} (hN : 2 ≤ N) (s : Finset ℕ) (g : ℕ → ℝ) :
    ((∑ k ∈ s, g k • monomialLp N hN k : MarginalSpace N) : ℝ → ℝ) =ᵐ[marginalMeasure N]
      fun η ↦ ∑ k ∈ s, g k * η ^ k := by
  induction s using Finset.induction_on with
  | empty => exact Lp.coeFn_zero ℝ 2 (marginalMeasure N)
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    filter_upwards [Lp.coeFn_add (g a • monomialLp N hN a)
      (∑ k ∈ t, g k • monomialLp N hN k),
      Lp.coeFn_smul (g a) (monomialLp N hN a), coeFn_monomialLp N hN a, ih] with
      η hadd hsmul hmon hrest
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsmul ⊢
    rw [hadd, hsmul, hmon, hrest, Finset.sum_insert hat]

private theorem ae_eval_polynomial_eq_zero_imp {N : ℕ} (hN : 2 ≤ N) (P : Polynomial ℝ)
    (hP : ∀ᵐ η ∂marginalMeasure N, P.eval η = 0) : P = 0 := by
  by_contra hP0
  have _ : IsProbabilityMeasure (marginalMeasure N) := isProbabilityMeasure_marginalMeasure hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let S : Set ℝ := ↑P.roots.toFinset
  have hS_fin : S.Finite := P.roots.toFinset.finite_toSet
  let S_pre : Set ℝ := (fun x : ℝ ↦ (N : ℝ) * x) ⁻¹' S
  have hSpre_fin : S_pre.Finite :=
    hS_fin.preimage (mul_right_injective₀ hNpos.ne').injOn
  have hSpre_vol : volume S_pre = 0 := hSpre_fin.measure_zero volume
  have hSpre_beta : betaMeasure 1 ((N : ℝ) - 1) S_pre = 0 :=
    withDensity_absolutelyContinuous _ _ hSpre_vol
  have hS_marg : marginalMeasure N S = 0 := by
    rw [marginalMeasure_of_two_le hN,
      Measure.map_apply (continuous_const_mul (N : ℝ)).measurable hS_fin.measurableSet]
    exact hSpre_beta
  have hae_not_mem : ∀ᵐ η ∂marginalMeasure N, η ∉ S :=
    compl_mem_ae_iff.mpr (by simpa using hS_marg)
  obtain ⟨η, hη_eval, hη_not_mem⟩ := (hP.and hae_not_mem).exists
  have hmem_roots : η ∈ P.roots := (Polynomial.mem_roots hP0).mpr hη_eval
  exact hη_not_mem (Multiset.mem_toFinset.mpr hmem_roots)

/-- The monomials `{η ↦ η ^ n}_{n ≥ 0}` are linearly independent in `MarginalSpace N`. -/
theorem linearIndependent_monomialLp {N : ℕ} (hN : 2 ≤ N) :
    LinearIndependent ℝ (monomialLp N hN) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  let P : Polynomial ℝ := ∑ k ∈ s, Polynomial.monomial k (g k)
  have hae_sum : ∀ᵐ η ∂marginalMeasure N, ∑ k ∈ s, g k * η ^ k = 0 := by
    have h0 : ((∑ k ∈ s, g k • monomialLp N hN k : MarginalSpace N) : ℝ → ℝ)
        =ᵐ[marginalMeasure N] 0 := by
      rw [hg]; exact Lp.coeFn_zero ℝ 2 (marginalMeasure N)
    filter_upwards [h0, coeFn_finset_sum_monomialLp hN s g] with η h1 h2
    rw [← h2, h1, Pi.zero_apply]
  have hae_P : ∀ᵐ η ∂marginalMeasure N, P.eval η = 0 := by
    filter_upwards [hae_sum] with η hη
    change (Polynomial.evalRingHom η) P = 0
    simp only [P, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
    exact hη
  have hP0 : P = 0 := ae_eval_polynomial_eq_zero_imp hN P hae_P
  have hcoeff_sum : ∀ t : Finset ℕ, (∑ k ∈ t, Polynomial.monomial k (g k)).coeff i =
      ∑ k ∈ t, (Polynomial.monomial k (g k)).coeff i := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t' hat _ => simp [Finset.sum_insert hat]
  have hcoeff : (∑ k ∈ s, Polynomial.monomial k (g k)).coeff i = 0 := by
    change P.coeff i = 0
    rw [hP0, Polynomial.coeff_zero]
  rw [hcoeff_sum, Finset.sum_eq_single i] at hcoeff
  · simpa using hcoeff
  · intro k _ hki; simp [Polynomial.coeff_monomial, hki]
  · intro hnot; exact absurd hi hnot

/-- Polynomials are dense in `MarginalSpace N` for `2 ≤ N`. -/
theorem span_monomialLp_dense {N : ℕ} (hN : 2 ≤ N) :
    (Submodule.span ℝ (Set.range (monomialLp N hN))).topologicalClosure = ⊤ := by
  have _ : IsProbabilityMeasure (marginalMeasure N) := isProbabilityMeasure_marginalMeasure hN
  let ι : Set.Icc (0 : ℝ) N → ℝ := Subtype.val
  let ν_Icc : Measure (Set.Icc (0 : ℝ) N) := (marginalMeasure N).comap ι
  have h_emb : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe measurableSet_Icc
  have h_map : ν_Icc.map ι = marginalMeasure N := by
    rw [h_emb.map_comap, Subtype.range_coe,
      Measure.restrict_eq_self_of_ae_mem (ae_mem_Icc_marginalMeasure hN)]
  have hmp : MeasurePreserving ι ν_Icc (marginalMeasure N) := ⟨h_emb.measurable, h_map⟩
  have _ : IsProbabilityMeasure ν_Icc :=
    ⟨by rw [← Set.preimage_univ (f := ι), ← Measure.map_apply h_emb.measurable MeasurableSet.univ,
      h_map, measure_univ]⟩
  let U : MarginalSpace N →ₗᵢ[ℝ] Lp ℝ 2 ν_Icc := Lp.compMeasurePreservingₗᵢ ℝ ι hmp
  let p_cont : ℕ → C(Set.Icc (0 : ℝ) N, ℝ) := fun n ↦ ⟨fun x ↦ (x : ℝ) ^ n, by fun_prop⟩
  have hU_mon : ∀ n : ℕ, U (monomialLp N hN n) = ContinuousMap.toLp 2 ν_Icc ℝ (p_cont n) := by
    intro n
    ext1
    have h1 : (fun x : Set.Icc (0 : ℝ) N ↦ (monomialLp N hN n) (x : ℝ)) =ᵐ[ν_Icc]
        fun x ↦ (x : ℝ) ^ n :=
      hmp.quasiMeasurePreserving.ae (coeFn_monomialLp N hN n)
    exact (Lp.coeFn_compMeasurePreserving (monomialLp N hN n) hmp).trans
      (h1.trans (ContinuousMap.coeFn_toLp (p := 2) (μ := ν_Icc) (p_cont n)).symm)
  rw [eq_top_iff]
  rintro φ -
  change φ ∈ closure (Submodule.span ℝ (Set.range (monomialLp N hN)) : Set (MarginalSpace N))
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g, hg⟩ :=
    (ContinuousMap.toLp_denseRange (p := 2) ℝ ν_Icc ℝ ENNReal.ofNat_ne_top).exists_dist_lt (U φ)
      (half_pos hε)
  let L_toLp : C(Set.Icc (0 : ℝ) N, ℝ) →L[ℝ] Lp ℝ 2 ν_Icc := ContinuousMap.toLp 2 ν_Icc ℝ
  have hL_pos : 0 < ‖L_toLp‖ + 1 := by linarith [norm_nonneg L_toLp]
  obtain ⟨P, hPg⟩ := exists_polynomial_near_continuousMap (0 : ℝ) N g ((ε / 2) / (‖L_toLp‖ + 1))
    (div_pos (half_pos hε) hL_pos)
  have hP_eq : P.toContinuousMapOn (Set.Icc (0 : ℝ) N) =
      ∑ n ∈ P.support, P.coeff n • p_cont n := by
    ext x
    change P.eval (x : ℝ) = (∑ n ∈ P.support, P.coeff n • p_cont n) x
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, p_cont, ContinuousMap.coe_mk]
  let ψ : MarginalSpace N := ∑ n ∈ P.support, P.coeff n • monomialLp N hN n
  have hψ_mem : ψ ∈ Submodule.span ℝ (Set.range (monomialLp N hN)) :=
    Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  have hU_ψ : U ψ = L_toLp (P.toContinuousMapOn (Set.Icc (0 : ℝ) N)) := by
    rw [hP_eq]
    simp only [ψ, map_sum, map_smul, hU_mon, L_toLp]
  have hdist_Lq :
      dist (L_toLp g) (L_toLp (P.toContinuousMapOn (Set.Icc (0 : ℝ) N))) < ε / 2 := by
    rw [dist_comm, dist_eq_norm, ← map_sub]
    calc ‖L_toLp (P.toContinuousMapOn (Set.Icc (0 : ℝ) N) - g)‖
        ≤ ‖L_toLp‖ * ‖P.toContinuousMapOn (Set.Icc (0 : ℝ) N) - g‖ := L_toLp.le_opNorm _
      _ ≤ (‖L_toLp‖ + 1) * ‖P.toContinuousMapOn (Set.Icc (0 : ℝ) N) - g‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖L_toLp‖ + 1) * ((ε / 2) / (‖L_toLp‖ + 1)) :=
          mul_lt_mul_of_pos_left hPg hL_pos
      _ = ε / 2 := mul_div_cancel₀ _ hL_pos.ne'
  refine ⟨ψ, hψ_mem, ?_⟩
  rw [← U.isometry.dist_eq, hU_ψ]
  calc dist (U φ) (L_toLp (P.toContinuousMapOn (Set.Icc (0 : ℝ) N)))
      ≤ dist (U φ) (L_toLp g) +
          dist (L_toLp g) (L_toLp (P.toContinuousMapOn (Set.Icc (0 : ℝ) N))) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hg hdist_Lq
    _ = ε := add_halves ε

/-- The `n`-th Gram-Schmidt normalized orthogonal polynomial `ϕ_n` in `MarginalSpace N`. -/
def orthoPoly (N : ℕ) (hN : 2 ≤ N) (n : ℕ) : MarginalSpace N :=
  InnerProductSpace.gramSchmidtNormed ℝ (monomialLp N hN) n

/-- The Gram-Schmidt orthonormal polynomial Hilbert basis `{ϕ_n}_{n ≥ 0}` of `MarginalSpace N`. -/
def orthoPolyBasis (N : ℕ) (hN : 2 ≤ N) : HilbertBasis ℕ ℝ (MarginalSpace N) :=
  HilbertBasis.mk
    (InnerProductSpace.gramSchmidtNormed_orthonormal (linearIndependent_monomialLp hN))
    (by
      rw [InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt,
        span_monomialLp_dense hN])

/-- Applying `orthoPolyBasis N hN` to `n` returns `orthoPoly N hN n`. -/
@[simp]
theorem orthoPolyBasis_apply (N : ℕ) (hN : 2 ≤ N) (n : ℕ) :
    orthoPolyBasis N hN n = orthoPoly N hN n := by
  simp [orthoPolyBasis, orthoPoly]

end OrthogonalPolynomials

/-! ### Eigenvalues and eigenfunctions of `K` (Theorem `\label{KOPSPEC}`) -/

section Spectrum

/-- The `n`-th eigenvalue `κ_n = (-1)^n n! (N - 2)! / (n + N - 2)!` of `corrOp`
(equation `\label{KAPPn}`). -/
def corrEigenval (N : ℕ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * ((n.factorial : ℝ) * ((N - 2).factorial : ℝ) / ((n + N - 2).factorial : ℝ))

private theorem prod_one_add_div_eq_factorial {N : ℕ} (hN : 2 ≤ N) (n : ℕ) :
    ∏ r ∈ Finset.range n, (1 + (r : ℝ)) / (((N : ℝ) - 1) + (r : ℝ)) =
      (n.factorial : ℝ) * ((N - 2).factorial : ℝ) / ((n + N - 2).factorial : ℝ) := by
  induction n with
  | zero =>
    have hfac : ((N - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp [hfac]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have hstep1 : k + 1 + N - 2 = (k + N - 2) + 1 := by omega
    have hfac_k : ((k + N - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hden : ((N : ℝ) - 1) + (k : ℝ) = ((k + N - 2 : ℕ) : ℝ) + 1 := by
      have hcast : ((k + N - 2 : ℕ) : ℝ) = (k : ℝ) + (N : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_ofNat]
      rw [hcast]
      ring
    rw [hstep1, Nat.factorial_succ k, Nat.factorial_succ (k + N - 2), hden]
    push_cast
    have hpos : ((k + N - 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hfac_k, hpos]
    ring

/-- Action of `corrOp` on the `n`-th monomial (equations `\label{Kpoly1}` and `\label{BETAINT}`). -/
theorem corrOp_monomialLp_eq_sub_pow {N : ℕ} (hN : 2 ≤ N) (n : ℕ) :
    (corrOp N hN (monomialLp N hN n) : ℝ → ℝ) =ᵐ[marginalMeasure N]
      fun η ↦ ((N : ℝ) - η) ^ n *
        ((n.factorial : ℝ) * ((N - 2).factorial : ℝ) / ((n + N - 2).factorial : ℝ)) := by
  by_cases hN2 : N = 2
  · subst hN2
    refine (coeFn_corrOp_two (monomialLp 2 hN n)).trans ?_
    have h1 : (fun η : ℝ ↦ (monomialLp 2 hN n) (2 - η)) =ᵐ[marginalMeasure 2]
        fun η ↦ (2 - η) ^ n := by
      let f_ref : ℝ → ℝ := fun η ↦ 2 - η
      have hf_ref : Measurable f_ref := by fun_prop
      have hmp : MeasurePreserving f_ref (marginalMeasure 2) (marginalMeasure 2) := by
        refine ⟨hf_ref, ?_⟩
        have h0 : (uniformSimplexMeasure 2 1).map (fun η : EuclideanSpace ℝ (Fin 2) ↦ η 0) =
            marginalMeasure 2 := (measurePreserving_coordProj hN (0 : Fin 2)).map_eq
        have h1' : (uniformSimplexMeasure 2 1).map (fun η : EuclideanSpace ℝ (Fin 2) ↦ η 1) =
            marginalMeasure 2 := (measurePreserving_coordProj hN (1 : Fin 2)).map_eq
        have hm0 : Measurable (fun η : EuclideanSpace ℝ (Fin 2) ↦ η 0) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).measurable
        have hae : (f_ref ∘ fun η : EuclideanSpace ℝ (Fin 2) ↦ η 0)
            =ᵐ[uniformSimplexMeasure 2 1] fun η ↦ η 1 := by
          filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure (N := 2) (by omega) one_pos]
            with η hη
          have hsum := sum_of_mem_energySimplex (by omega : 1 ≤ 2) hη
          simp only [Fin.sum_univ_two, Nat.cast_ofNat, mul_one] at hsum
          dsimp only [Function.comp_apply, f_ref]
          linarith
        calc Measure.map f_ref (marginalMeasure 2)
            = Measure.map f_ref
                ((uniformSimplexMeasure 2 1).map (fun η : EuclideanSpace ℝ (Fin 2) ↦ η 0)) := by
              rw [h0]
          _ = (uniformSimplexMeasure 2 1).map (f_ref ∘ fun η : EuclideanSpace ℝ (Fin 2) ↦ η 0) :=
              Measure.map_map hf_ref hm0
          _ = (uniformSimplexMeasure 2 1).map (fun η : EuclideanSpace ℝ (Fin 2) ↦ η 1) :=
              Measure.map_congr hae
          _ = marginalMeasure 2 := h1'
      exact hmp.quasiMeasurePreserving.ae (coeFn_monomialLp 2 hN n)
    refine h1.trans (Filter.Eventually.of_forall fun η ↦ ?_)
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp [hfac]
  · have hN3 : 3 ≤ N := by omega
    let μ := uniformSimplexMeasure N 1
    let i : Fin N := ⟨0, by omega⟩
    let j : Fin N := ⟨N - 1, by omega⟩
    have hij : i ≠ j := by simp [i, j, Fin.ext_iff]; omega
    let f : EnergySpace N 1 := coordEmbed N hN i (monomialLp N hN n)
    have hf_ae : (f : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ] fun η ↦ η i ^ n := by
      have h1 : (fun η : EuclideanSpace ℝ (Fin N) ↦ (monomialLp N hN n) (η i)) =ᵐ[μ]
          fun η ↦ η i ^ n :=
        (measurePreserving_coordProj hN i).quasiMeasurePreserving.ae (coeFn_monomialLp N hN n)
      exact (coeFn_coordEmbed N hN i (monomialLp N hN n)).trans h1
    have hrel : coordProjOp N j f = coordEmbed N hN j (corrOp N hN (monomialLp N hN n)) :=
      coordProjOp_coordEmbed_ne hN hij (monomialLp N hN n)
    have hproj_ae : (coordProjOp N j f : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ]
        fun η ↦ ((N : ℝ) - η j) ^ n *
          ((n.factorial : ℝ) * ((N - 2).factorial : ℝ) / ((n + N - 2).factorial : ℝ)) := by
      refine (coeFn_coordProjOp_ae_eq_condExp N j f).trans ?_
      refine (condExp_congr_ae hf_ae).trans ?_
      refine (condExp_coord_pow_given_coord hN3 hij n).trans ?_
      filter_upwards with η
      rw [prod_one_add_div_eq_factorial hN n]
    have hemp_ae : (coordProjOp N j f : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ]
        fun η ↦ (corrOp N hN (monomialLp N hN n)) (η j) := by
      rw [hrel]; exact coeFn_coordEmbed N hN j (corrOp N hN (monomialLp N hN n))
    have hae_coord : ∀ᵐ η ∂μ, (corrOp N hN (monomialLp N hN n)) (η j) =
        ((N : ℝ) - η j) ^ n *
          ((n.factorial : ℝ) * ((N - 2).factorial : ℝ) / ((n + N - 2).factorial : ℝ)) := by
      filter_upwards [hemp_ae, hproj_ae] with η h1 h2
      rw [← h1, h2]
    have hmeas_eq : MeasurableSet {t : ℝ | (corrOp N hN (monomialLp N hN n)) t =
        ((N : ℝ) - t) ^ n *
          ((n.factorial : ℝ) * ((N - 2).factorial : ℝ) / ((n + N - 2).factorial : ℝ))} :=
      (Lp.stronglyMeasurable (corrOp N hN (monomialLp N hN n))).measurableSet_eq_fun
        (Continuous.stronglyMeasurable (by fun_prop))
    have hae_map := (ae_map_iff
      ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).measurable.aemeasurable)
      hmeas_eq).mpr hae_coord
    rwa [(measurePreserving_coordProj hN j).map_eq] at hae_map

private theorem corrOp_monomialLp_sub_eigenval_mem_span {N : ℕ} (hN : 2 ≤ N) (n : ℕ) :
    corrOp N hN (monomialLp N hN n) - corrEigenval N n • monomialLp N hN n ∈
      Submodule.span ℝ (Set.image (monomialLp N hN) (Set.Iio n)) := by
  let c : ℝ := (n.factorial : ℝ) * ((N - 2).factorial : ℝ) / ((n + N - 2).factorial : ℝ)
  let a : ℕ → ℝ := fun k ↦ c * (n.choose k : ℝ) * (N : ℝ) ^ (n - k) * (-1 : ℝ) ^ k
  have hsum_mem : ∑ k ∈ Finset.range n, a k • monomialLp N hN k ∈
      Submodule.span ℝ (Set.image (monomialLp N hN) (Set.Iio n)) := by
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨k, Finset.mem_range.mp hk, rfl⟩
  suffices h_eq : corrOp N hN (monomialLp N hN n) - corrEigenval N n • monomialLp N hN n =
      ∑ k ∈ Finset.range n, a k • monomialLp N hN k by
    rwa [h_eq]
  ext1
  filter_upwards [Lp.coeFn_sub (corrOp N hN (monomialLp N hN n))
    (corrEigenval N n • monomialLp N hN n),
    corrOp_monomialLp_eq_sub_pow hN n,
    Lp.coeFn_smul (corrEigenval N n) (monomialLp N hN n),
    coeFn_monomialLp N hN n,
    coeFn_finset_sum_monomialLp hN (Finset.range n) a] with η hsub hK hsmul hmon hsum
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsmul ⊢
  rw [hsub, hK, hsmul, hmon, hsum]
  have hbinom : ((N : ℝ) - η) ^ n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (N : ℝ) ^ (n - k) * (-1 : ℝ) ^ k * η ^ k := by
    rw [sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  rw [hbinom, Finset.sum_range_succ, add_mul, Finset.sum_mul]
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul,
    corrEigenval, a]
  change (∑ k ∈ Finset.range n,
      (n.choose k : ℝ) * (N : ℝ) ^ (n - k) * (-1 : ℝ) ^ k * η ^ k * c) +
      (-1 : ℝ) ^ n * η ^ n * c - (-1 : ℝ) ^ n * c * η ^ n =
    ∑ k ∈ Finset.range n, c * (n.choose k : ℝ) * (N : ℝ) ^ (n - k) * (-1 : ℝ) ^ k * η ^ k
  rw [add_sub_assoc, show (-1 : ℝ) ^ n * η ^ n * c - (-1 : ℝ) ^ n * c * η ^ n = 0 by ring,
    add_zero]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem corrOp_mem_span_Iic {N : ℕ} (hN : 2 ≤ N) (m : ℕ)
    {q : MarginalSpace N} (hq : q ∈ Submodule.span ℝ (Set.image (monomialLp N hN) (Set.Iic m))) :
    corrOp N hN q ∈ Submodule.span ℝ (Set.image (monomialLp N hN) (Set.Iic m)) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hq
  rintro _ ⟨k, hk, rfl⟩
  have hkm : k ≤ m := hk
  have hdiff := corrOp_monomialLp_sub_eigenval_mem_span hN k
  have hsub_le : Submodule.span ℝ (Set.image (monomialLp N hN) (Set.Iio k)) ≤
      Submodule.span ℝ (Set.image (monomialLp N hN) (Set.Iic m)) :=
    Submodule.span_mono (Set.image_mono fun j hj ↦ le_trans (le_of_lt hj) hkm)
  have hmon_mem : monomialLp N hN k ∈
      Submodule.span ℝ (Set.image (monomialLp N hN) (Set.Iic m)) :=
    Submodule.subset_span ⟨k, hkm, rfl⟩
  have hadd := add_mem (hsub_le hdiff) (Submodule.smul_mem _ (corrEigenval N k) hmon_mem)
  simpa using hadd

private theorem corrOp_mem_span_Iio {N : ℕ} (hN : 2 ≤ N) (n : ℕ)
    {q : MarginalSpace N} (hq : q ∈ Submodule.span ℝ (Set.image (monomialLp N hN) (Set.Iio n))) :
    corrOp N hN q ∈ Submodule.span ℝ (Set.image (monomialLp N hN) (Set.Iio n)) := by
  cases n with
  | zero =>
    have h0 : Set.Iio (0 : ℕ) = ∅ := by ext k; simp
    rw [h0, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hq ⊢
    rw [hq, map_zero]
  | succ m =>
    have hset : Set.Iio (m + 1) = Set.Iic m := by ext k; simp
    rw [hset] at hq ⊢
    exact corrOp_mem_span_Iic hN m hq

/-- Theorem `\label{KOPSPEC}` (eigenfunction equation): `K ϕ_n = κ_n ϕ_n` for all `n ≥ 0`. -/
theorem corrOp_orthoPoly {N : ℕ} (hN : 2 ≤ N) (n : ℕ) :
    corrOp N hN (orthoPoly N hN n) = corrEigenval N n • orthoPoly N hN n := by
  let p := monomialLp N hN
  let gs := InnerProductSpace.gramSchmidt ℝ p
  let ϕ := orthoPoly N hN
  let P_lt : Submodule ℝ (MarginalSpace N) := Submodule.span ℝ (Set.image p (Set.Iio n))
  let P_le : Submodule ℝ (MarginalSpace N) := Submodule.span ℝ (Set.image p (Set.Iic n))
  have hli := linearIndependent_monomialLp hN
  have hgs_ne : gs n ≠ 0 := InnerProductSpace.gramSchmidt_ne_zero n hli
  have hnorm_ne : (‖gs n‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hgs_ne
  have hϕ_def : ϕ n = ‖gs n‖⁻¹ • gs n := rfl
  have hϕ_mem_le : ϕ n ∈ P_le :=
    Submodule.smul_mem _ _ (InnerProductSpace.gramSchmidt_mem_span ℝ p le_rfl)
  have hϕ_ortho : ∀ q ∈ P_lt, ⟪ϕ n, q⟫_ℝ = 0 := by
    intro q hq
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hq
    rintro _ ⟨k, hk, rfl⟩
    simp only [hϕ_def, inner_smul_left, RCLike.conj_to_real]
    rw [InnerProductSpace.gramSchmidt_inv_triangular ℝ p hk, mul_zero]
  have hKϕ_mem_le : corrOp N hN (ϕ n) ∈ P_le := corrOp_mem_span_Iic hN n hϕ_mem_le
  have hKϕ_ortho : ∀ q ∈ P_lt, ⟪corrOp N hN (ϕ n), q⟫_ℝ = 0 := by
    intro q hq
    rw [corrOp_symm hN]
    exact hϕ_ortho (corrOp N hN q) (corrOp_mem_span_Iio hN n hq)
  have hdecomp : ∀ v ∈ P_le, ∃ (c : ℝ) (q : MarginalSpace N), q ∈ P_lt ∧ v = c • ϕ n + q := by
    intro v hv
    have hv_gs : v ∈ Submodule.span ℝ (Set.image gs (Set.Iic n)) := by
      rwa [InnerProductSpace.span_gramSchmidt_Iic]
    have hIic : Set.Iic n = insert n (Set.Iio n) := by
      ext k; simp only [Set.mem_Iic, Set.mem_insert_iff, Set.mem_Iio]; omega
    rw [hIic, Set.image_insert_eq, Submodule.mem_span_insert] at hv_gs
    obtain ⟨c, w, hw, rfl⟩ := hv_gs
    refine ⟨c * ‖gs n‖, w, ?_, ?_⟩
    · rwa [InnerProductSpace.span_gramSchmidt_Iio] at hw
    · simp only [hϕ_def, smul_smul]
      congr 1
      rw [mul_assoc, mul_inv_cancel₀ hnorm_ne, mul_one]
  obtain ⟨μ, q₀, hq₀_lt, hKϕ_eq⟩ := hdecomp (corrOp N hN (ϕ n)) hKϕ_mem_le
  have hq₀_zero : q₀ = 0 := by
    have h1 : ⟪corrOp N hN (ϕ n), q₀⟫_ℝ = 0 := hKϕ_ortho q₀ hq₀_lt
    rw [hKϕ_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real, hϕ_ortho q₀ hq₀_lt,
      mul_zero, zero_add, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h1
    exact h1
  have heig_μ : corrOp N hN (ϕ n) = μ • ϕ n := by rw [hKϕ_eq, hq₀_zero, add_zero]
  have hpn_mem : p n ∈ P_le := Submodule.subset_span ⟨n, Set.mem_Iic.mpr le_rfl, rfl⟩
  obtain ⟨α, q₁, hq₁_lt, hpn_eq⟩ := hdecomp (p n) hpn_mem
  have hα_ne : α ≠ 0 := by
    intro hα0
    rw [hα0, zero_smul, zero_add] at hpn_eq
    have hpn_lt : p n ∈ P_lt := hpn_eq ▸ hq₁_lt
    exact hli.notMem_span_image (x := n) Set.self_notMem_Iio hpn_lt
  have hunit : ⟪ϕ n, ϕ n⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    change ‖InnerProductSpace.gramSchmidtNormed ℝ (monomialLp N hN) n‖ ^ 2 = 1
    rw [InnerProductSpace.gramSchmidtNormed_unit_length n hli, one_pow]
  have h1 : ⟪ϕ n, corrOp N hN (p n)⟫_ℝ = α * μ := by
    rw [hpn_eq, map_add, map_smul, heig_μ, smul_smul, inner_add_right, inner_smul_right,
      hunit, mul_one, hϕ_ortho _ (corrOp_mem_span_Iio hN n hq₁_lt), add_zero]
  have h2 : ⟪ϕ n, corrOp N hN (p n)⟫_ℝ = α * corrEigenval N n := by
    have hdiff := corrOp_monomialLp_sub_eigenval_mem_span hN n
    have hsplit : corrOp N hN (p n) =
        corrEigenval N n • p n + (corrOp N hN (p n) - corrEigenval N n • p n) := by simp
    rw [hsplit, inner_add_right, hϕ_ortho _ hdiff, add_zero, hpn_eq, smul_add, smul_smul,
      inner_add_right, inner_smul_right, hunit, mul_one,
      hϕ_ortho _ (Submodule.smul_mem _ _ hq₁_lt), add_zero, mul_comm]
  have hμ_eq : μ = corrEigenval N n := mul_left_cancel₀ hα_ne (h1.symm.trans h2)
  rwa [hμ_eq] at heig_μ

/-- Theorem `\label{KOPSPEC}` (monotone decay of `|κ_n|`): `|κ_{n+1}| ≤ |κ_n|` for all `n ≥ 0`. -/
theorem abs_corrEigenval_antitone {N : ℕ} (hN : 2 ≤ N) (n : ℕ) :
    |corrEigenval N (n + 1)| ≤ |corrEigenval N n| := by
  have hpos : ∀ k : ℕ, 0 ≤ (k.factorial : ℝ) * ((N - 2).factorial : ℝ) /
      ((k + N - 2).factorial : ℝ) := fun k ↦ by positivity
  simp only [corrEigenval, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (hpos _)]
  have hstep : n + 1 + N - 2 = (n + N - 2) + 1 := by omega
  have hfac_n : ((n + N - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hden_pos : (0 : ℝ) < ((n + N - 2 : ℕ) : ℝ) + 1 := by positivity
  rw [hstep, Nat.factorial_succ n, Nat.factorial_succ (n + N - 2)]
  push_cast
  have hratio : ((n : ℝ) + 1) / (((n + N - 2 : ℕ) : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hden_pos]
    have hle : n + 1 ≤ (n + N - 2) + 1 := by omega
    exact_mod_cast hle
  calc (((n : ℝ) + 1) * (n.factorial : ℝ)) * ((N - 2).factorial : ℝ) /
          ((((n + N - 2 : ℕ) : ℝ) + 1) * ((n + N - 2).factorial : ℝ))
      = ((n.factorial : ℝ) * ((N - 2).factorial : ℝ) / ((n + N - 2).factorial : ℝ)) *
          (((n : ℝ) + 1) / (((n + N - 2 : ℕ) : ℝ) + 1)) := by
          field_simp [hfac_n, hden_pos.ne']
    _ ≤ ((n.factorial : ℝ) * ((N - 2).factorial : ℝ) / ((n + N - 2).factorial : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hratio (hpos n)
    _ = (n.factorial : ℝ) * ((N - 2).factorial : ℝ) / ((n + N - 2).factorial : ℝ) := mul_one _

/-- Every eigenvalue `κ_n` is nonzero. -/
theorem corrEigenval_ne_zero {N : ℕ} (n : ℕ) : corrEigenval N n ≠ 0 := by
  simp only [corrEigenval, ne_eq, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero, one_ne_zero,
    false_and, false_or, div_eq_zero_iff, Nat.cast_eq_zero]
  exact not_or.mpr ⟨not_or.mpr ⟨Nat.factorial_ne_zero n, Nat.factorial_ne_zero (N - 2)⟩,
    Nat.factorial_ne_zero (n + N - 2)⟩

/-- For `3 ≤ N`, `κ_n → 0` as `n → ∞`. -/
theorem tendsto_corrEigenval_zero {N : ℕ} (hN : 3 ≤ N) :
    Filter.Tendsto (corrEigenval N) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ((N - 2).factorial : ℝ) / ((n : ℝ) + 1))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  refine squeeze_zero (g := fun n : ℕ ↦ ((N - 2).factorial : ℝ) / ((n : ℝ) + 1))
    (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hlim
  have hpos : 0 ≤ (n.factorial : ℝ) * ((N - 2).factorial : ℝ) / ((n + N - 2).factorial : ℝ) := by
    positivity
  simp only [corrEigenval, Function.comp_apply, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg hpos]
  have hle_fac : (n + 1).factorial ≤ (n + N - 2).factorial := Nat.factorial_le (by omega)
  have hle_cast : ((n : ℝ) + 1) * (n.factorial : ℝ) ≤ ((n + N - 2).factorial : ℝ) := by
    have : ((n + 1).factorial : ℝ) ≤ ((n + N - 2).factorial : ℝ) := Nat.cast_le.mpr hle_fac
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
    exact this
  have hden_pos : (0 : ℝ) < ((n : ℝ) + 1) * (n.factorial : ℝ) := by positivity
  calc (n.factorial : ℝ) * ((N - 2).factorial : ℝ) / ((n + N - 2).factorial : ℝ)
      ≤ (n.factorial : ℝ) * ((N - 2).factorial : ℝ) / (((n : ℝ) + 1) * (n.factorial : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hle_cast
    _ = ((N - 2).factorial : ℝ) / ((n : ℝ) + 1) := by
        have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hfn]

/-- Leading eigenvalue `κ_0 = 1` (equation `\label{Kpoly2}`). -/
@[simp]
theorem corrEigenval_zero (N : ℕ) : corrEigenval N 0 = 1 := by
  have hfac : ((N - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp [corrEigenval, hfac]

/-- First nontrivial eigenvalue `κ_1 = -1 / (N - 1)` (equation `\label{Kpoly2}`). -/
theorem corrEigenval_one {N : ℕ} (hN : 2 ≤ N) : corrEigenval N 1 = -1 / ((N : ℝ) - 1) := by
  have hstep : 1 + N - 2 = (N - 2) + 1 := by omega
  have hfac : ((N - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hadd1 : ((N - 2 : ℕ) : ℝ) + 1 = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_ofNat]; ring
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN; linarith
  simp only [corrEigenval, pow_one, Nat.factorial_one, Nat.cast_one, one_mul, hstep,
    Nat.factorial_succ (N - 2), Nat.cast_mul, Nat.cast_add, hadd1]
  field_simp [hfac, hN1]

/-- Second nontrivial eigenvalue `κ_2 = 2 / (N(N - 1))` (equation `\label{Kpoly2}`). -/
theorem corrEigenval_two {N : ℕ} (hN : 2 ≤ N) :
    corrEigenval N 2 = 2 / ((N : ℝ) * ((N : ℝ) - 1)) := by
  have hstep1 : 2 + N - 2 = ((N - 2) + 1) + 1 := by omega
  have hfac : ((N - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hadd1 : ((N - 2 : ℕ) : ℝ) + 1 = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_ofNat]; ring
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN; linarith
  simp only [corrEigenval, hstep1, Nat.factorial_succ ((N - 2) + 1), Nat.factorial_succ (N - 2),
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, hadd1]
  norm_num
  field_simp [hfac, hN0, hN1]

/-- Leading eigenfunction `ϕ_0 = 1` (equation `\label{Kpoly2EF}`). -/
@[simp]
theorem orthoPoly_zero {N : ℕ} (hN : 2 ≤ N) : orthoPoly N hN 0 = marginalConstOne N := by
  have hgs0 : InnerProductSpace.gramSchmidt ℝ (monomialLp N hN) 0 = marginalConstOne N := by
    rw [InnerProductSpace.gramSchmidt_def]
    simp
  simp [orthoPoly, InnerProductSpace.gramSchmidtNormed, hgs0, norm_marginalConstOne hN]

/-- First nontrivial eigenfunction `ϕ_1(η) = √((N + 1)/(N - 1)) (η - 1)`
(equation `\label{Kpoly2EF}`). -/
theorem coeFn_orthoPoly_one {N : ℕ} (hN : 2 ≤ N) :
    (orthoPoly N hN 1 : ℝ → ℝ) =ᵐ[marginalMeasure N]
      fun η ↦ Real.sqrt (((N : ℝ) + 1) / ((N : ℝ) - 1)) * (η - 1) := by
  have _ : IsProbabilityMeasure (marginalMeasure N) := isProbabilityMeasure_marginalMeasure hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN; linarith
  have hN_add1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  let gs := InnerProductSpace.gramSchmidt ℝ (monomialLp N hN)
  have hgs0 : gs 0 = marginalConstOne N := by
    change InnerProductSpace.gramSchmidt ℝ (monomialLp N hN) 0 = marginalConstOne N
    rw [InnerProductSpace.gramSchmidt_def]
    simp
  have hmom1 : ∫ η, η ∂marginalMeasure N = 1 := by
    have h := integral_pow_marginalMeasure_eq_prod hN 1
    simp only [pow_one, Finset.range_one, Finset.prod_singleton, Nat.cast_zero, add_zero] at h
    rw [h]
    field_simp [hNpos.ne']
  have hmom2 : ∫ η, η ^ 2 ∂marginalMeasure N = 2 * (N : ℝ) / ((N : ℝ) + 1) := by
    have h := integral_pow_marginalMeasure_eq_prod hN 2
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero] at h
    simp only [Nat.cast_zero, Nat.cast_one, add_zero, one_mul] at h
    rw [h]
    field_simp [hNpos.ne', hN_add1_pos.ne']
    ring
  have hinner01 : ⟪marginalConstOne N, monomialLp N hN 1⟫_ℝ = 1 := by
    rw [real_inner_comm, inner_marginalConstOne_eq_integral]
    calc ∫ η, (monomialLp N hN 1) η ∂marginalMeasure N
        = ∫ η, η ^ 1 ∂marginalMeasure N := integral_congr_ae (coeFn_monomialLp N hN 1)
      _ = 1 := by simpa using hmom1
  have hgs1 : gs 1 = monomialLp N hN 1 - marginalConstOne N := by
    rw [show gs 1 = monomialLp N hN 1 -
        ∑ i ∈ Finset.Iio 1, (ℝ ∙ gs i).starProjection (monomialLp N hN 1) from
      InnerProductSpace.gramSchmidt_def ℝ (monomialLp N hN) 1]
    have hIio1 : Finset.Iio (1 : ℕ) = {0} := by decide
    rw [hIio1, Finset.sum_singleton, hgs0, Submodule.starProjection_singleton,
      hinner01, norm_marginalConstOne hN]
    norm_num
  have hgs1_ae : (gs 1 : ℝ → ℝ) =ᵐ[marginalMeasure N] fun η ↦ η - 1 := by
    rw [hgs1]
    filter_upwards [Lp.coeFn_sub (monomialLp N hN 1) (marginalConstOne N),
      coeFn_monomialLp N hN 1, coeFn_marginalConstOne N] with η hsub h1 h0
    simp only [Pi.sub_apply] at hsub ⊢
    rw [hsub, h1, h0, pow_one]
  have hgs1_norm_sq : ‖gs 1‖ ^ 2 = ((N : ℝ) - 1) / ((N : ℝ) + 1) := by
    rw [norm_sq_eq_integral_sq]
    have hsq_ae :
        (fun η ↦ (gs 1) η ^ 2) =ᵐ[marginalMeasure N] fun η ↦ (η ^ 2 - 2 * η ^ 1) + 1 := by
      filter_upwards [hgs1_ae] with η hη
      rw [hη]
      ring
    have hint1 : Integrable (fun η : ℝ ↦ 2 * η ^ 1) (marginalMeasure N) :=
      ((memLp_pow_marginalMeasure hN 1 1).integrable le_rfl).const_mul 2
    have hint2 : Integrable (fun η : ℝ ↦ η ^ 2) (marginalMeasure N) :=
      (memLp_pow_marginalMeasure hN 2 1).integrable le_rfl
    have hint_sub : Integrable (fun η : ℝ ↦ η ^ 2 - 2 * η ^ 1) (marginalMeasure N) :=
      hint2.sub hint1
    rw [integral_congr_ae hsq_ae, integral_add hint_sub (integrable_const 1),
      integral_sub hint2 hint1, integral_const_mul]
    simp only [pow_one, integral_const, smul_eq_mul]
    have huniv : (marginalMeasure N).real Set.univ = 1 := by simp
    rw [huniv, one_mul, hmom2, hmom1]
    field_simp [hN_add1_pos.ne']
    ring
  have hgs1_norm : ‖gs 1‖ = Real.sqrt (((N : ℝ) - 1) / ((N : ℝ) + 1)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hgs1_norm_sq]
  have hinv_sqrt : (Real.sqrt (((N : ℝ) - 1) / ((N : ℝ) + 1)))⁻¹ =
      Real.sqrt (((N : ℝ) + 1) / ((N : ℝ) - 1)) := by
    rw [Real.sqrt_div hN1_pos.le, Real.sqrt_div hN_add1_pos.le, inv_div]
  have hortho1 : orthoPoly N hN 1 = (‖gs 1‖⁻¹ : ℝ) • gs 1 := rfl
  rw [hortho1]
  filter_upwards [Lp.coeFn_smul (‖gs 1‖⁻¹ : ℝ) (gs 1), hgs1_ae] with η hsmul h1
  simp only [Pi.smul_apply, smul_eq_mul] at hsmul ⊢
  rw [hsmul, hgs1_norm, hinv_sqrt, h1]

private theorem abs_corrEigenval_le_of_le {N : ℕ} (hN : 2 ≤ N) {m n : ℕ} (hmn : m ≤ n) :
    |corrEigenval N n| ≤ |corrEigenval N m| := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (abs_corrEigenval_antitone hN k).trans ih

/-- Spectral contraction on `ϕ_0^⊥`: `‖K φ‖ ≤ |κ_1| ‖φ‖` whenever `⟪φ, ϕ_0⟫ = 0`. -/
theorem norm_corrOp_le_of_ortho_zero {N : ℕ} (hN : 2 ≤ N) {φ : MarginalSpace N}
    (h0 : ⟪φ, orthoPoly N hN 0⟫_ℝ = 0) :
    ‖corrOp N hN φ‖ ≤ |corrEigenval N 1| * ‖φ‖ := by
  let b := orthoPolyBasis N hN
  have hsum_φ : Summable (fun n : ℕ ↦ ⟪b n, φ⟫_ℝ ^ 2) := by
    simpa only [real_inner_comm, sq] using b.summable_inner_mul_inner φ φ
  have htsum_φ : ∑' n : ℕ, ⟪b n, φ⟫_ℝ ^ 2 = ‖φ‖ ^ 2 := by
    simpa only [real_inner_comm, sq, real_inner_self_eq_norm_sq] using b.tsum_inner_mul_inner φ φ
  have hcoeff : ∀ n : ℕ, ⟪b n, corrOp N hN φ⟫_ℝ = corrEigenval N n * ⟪b n, φ⟫_ℝ := by
    intro n
    rw [← corrOp_symm hN]
    simp only [b, orthoPolyBasis_apply, corrOp_orthoPoly hN n, inner_smul_left,
      RCLike.conj_to_real]
  have hsum_Kφ : Summable (fun n : ℕ ↦ (corrEigenval N n * ⟪b n, φ⟫_ℝ) ^ 2) := by
    have h := b.summable_inner_mul_inner (corrOp N hN φ) (corrOp N hN φ)
    simpa only [real_inner_comm, sq, hcoeff] using h
  have htsum_Kφ : ∑' n : ℕ, (corrEigenval N n * ⟪b n, φ⟫_ℝ) ^ 2 = ‖corrOp N hN φ‖ ^ 2 := by
    have h := b.tsum_inner_mul_inner (corrOp N hN φ) (corrOp N hN φ)
    simpa only [real_inner_comm, sq, real_inner_self_eq_norm_sq, hcoeff] using h
  have hterm_le : ∀ n : ℕ,
      (corrEigenval N n * ⟪b n, φ⟫_ℝ) ^ 2 ≤ (corrEigenval N 1) ^ 2 * ⟪b n, φ⟫_ℝ ^ 2 := by
    intro n
    cases n with
    | zero =>
      have hb0 : ⟪b 0, φ⟫_ℝ = 0 := by
        rw [real_inner_comm]; simpa [b] using h0
      simp [hb0]
    | succ k =>
      have hκ : (corrEigenval N (k + 1)) ^ 2 ≤ (corrEigenval N 1) ^ 2 :=
        sq_le_sq.mpr (abs_corrEigenval_le_of_le hN (by omega))
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hκ (sq_nonneg _)
  have hsq_le : ‖corrOp N hN φ‖ ^ 2 ≤ (|corrEigenval N 1| * ‖φ‖) ^ 2 := by
    calc ‖corrOp N hN φ‖ ^ 2
        = ∑' n : ℕ, (corrEigenval N n * ⟪b n, φ⟫_ℝ) ^ 2 := htsum_Kφ.symm
      _ ≤ ∑' n : ℕ, (corrEigenval N 1) ^ 2 * ⟪b n, φ⟫_ℝ ^ 2 :=
          hsum_Kφ.tsum_le_tsum hterm_le (hsum_φ.mul_left _)
      _ = (corrEigenval N 1) ^ 2 * ∑' n : ℕ, ⟪b n, φ⟫_ℝ ^ 2 := tsum_mul_left
      _ = (|corrEigenval N 1| * ‖φ‖) ^ 2 := by rw [htsum_φ, mul_pow, sq_abs]
  nlinarith [norm_nonneg (corrOp N hN φ),
    mul_nonneg (abs_nonneg (corrEigenval N 1)) (norm_nonneg φ)]

/-- Spectral contraction on `span{ϕ_0, ϕ_1}^⊥`: `‖K φ‖ ≤ |κ_2| ‖φ‖` whenever
`⟪φ, ϕ_0⟫ = 0` and `⟪φ, ϕ_1⟫ = 0`. -/
theorem norm_corrOp_le_of_ortho_zero_one {N : ℕ} (hN : 2 ≤ N) {φ : MarginalSpace N}
    (h0 : ⟪φ, orthoPoly N hN 0⟫_ℝ = 0) (h1 : ⟪φ, orthoPoly N hN 1⟫_ℝ = 0) :
    ‖corrOp N hN φ‖ ≤ |corrEigenval N 2| * ‖φ‖ := by
  let b := orthoPolyBasis N hN
  have hsum_φ : Summable (fun n : ℕ ↦ ⟪b n, φ⟫_ℝ ^ 2) := by
    simpa only [real_inner_comm, sq] using b.summable_inner_mul_inner φ φ
  have htsum_φ : ∑' n : ℕ, ⟪b n, φ⟫_ℝ ^ 2 = ‖φ‖ ^ 2 := by
    simpa only [real_inner_comm, sq, real_inner_self_eq_norm_sq] using b.tsum_inner_mul_inner φ φ
  have hcoeff : ∀ n : ℕ, ⟪b n, corrOp N hN φ⟫_ℝ = corrEigenval N n * ⟪b n, φ⟫_ℝ := by
    intro n
    rw [← corrOp_symm hN]
    simp only [b, orthoPolyBasis_apply, corrOp_orthoPoly hN n, inner_smul_left,
      RCLike.conj_to_real]
  have hsum_Kφ : Summable (fun n : ℕ ↦ (corrEigenval N n * ⟪b n, φ⟫_ℝ) ^ 2) := by
    have h := b.summable_inner_mul_inner (corrOp N hN φ) (corrOp N hN φ)
    simpa only [real_inner_comm, sq, hcoeff] using h
  have htsum_Kφ : ∑' n : ℕ, (corrEigenval N n * ⟪b n, φ⟫_ℝ) ^ 2 = ‖corrOp N hN φ‖ ^ 2 := by
    have h := b.tsum_inner_mul_inner (corrOp N hN φ) (corrOp N hN φ)
    simpa only [real_inner_comm, sq, real_inner_self_eq_norm_sq, hcoeff] using h
  have hterm_le : ∀ n : ℕ,
      (corrEigenval N n * ⟪b n, φ⟫_ℝ) ^ 2 ≤ (corrEigenval N 2) ^ 2 * ⟪b n, φ⟫_ℝ ^ 2 := by
    intro n
    rcases n with _ | _ | k
    · have hb0 : ⟪b 0, φ⟫_ℝ = 0 := by rw [real_inner_comm]; simpa [b] using h0
      simp [hb0]
    · have hb1 : ⟪b 1, φ⟫_ℝ = 0 := by rw [real_inner_comm]; simpa [b] using h1
      simp [hb1]
    · have hκ : (corrEigenval N (k + 2)) ^ 2 ≤ (corrEigenval N 2) ^ 2 :=
        sq_le_sq.mpr (abs_corrEigenval_le_of_le hN (by omega))
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hκ (sq_nonneg _)
  have hsq_le : ‖corrOp N hN φ‖ ^ 2 ≤ (|corrEigenval N 2| * ‖φ‖) ^ 2 := by
    calc ‖corrOp N hN φ‖ ^ 2
        = ∑' n : ℕ, (corrEigenval N n * ⟪b n, φ⟫_ℝ) ^ 2 := htsum_Kφ.symm
      _ ≤ ∑' n : ℕ, (corrEigenval N 2) ^ 2 * ⟪b n, φ⟫_ℝ ^ 2 :=
          hsum_Kφ.tsum_le_tsum hterm_le (hsum_φ.mul_left _)
      _ = (corrEigenval N 2) ^ 2 * ∑' n : ℕ, ⟪b n, φ⟫_ℝ ^ 2 := tsum_mul_left
      _ = (|corrEigenval N 2| * ‖φ‖) ^ 2 := by rw [htsum_φ, mul_pow, sq_abs]
  nlinarith [norm_nonneg (corrOp N hN φ),
    mul_nonneg (abs_nonneg (corrEigenval N 2)) (norm_nonneg φ)]

end Spectrum

/-! ### Conditional second and fourth moment bounds (Lemma `\label{SUPBND1}`) -/

section ConditionalMomentBounds

/-- Conditional second moment `E[η_i^2 | η_j] = 2 (N - η_j)^2 / (N(N - 1))` for `3 ≤ N` and
`i ≠ j` (Lemma `\label{SUPBND1}`). -/
theorem condExp_coord_sq_given_coord {N : ℕ} (hN : 3 ≤ N) {i j : Fin N} (hij : i ≠ j) :
    (uniformSimplexMeasure N 1)[fun η ↦ η i ^ 2 | coordSigma N j]
      =ᵐ[uniformSimplexMeasure N 1]
      fun η ↦ 2 * ((N : ℝ) - η j) ^ 2 / ((N : ℝ) * ((N : ℝ) - 1)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN; linarith
  refine (condExp_coord_pow_given_coord hN hij 2).trans ?_
  filter_upwards with η
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
  simp only [Nat.cast_zero, Nat.cast_one, add_zero, one_mul]
  have hadd : ((N : ℝ) - 1) + 1 = (N : ℝ) := by ring
  rw [hadd]
  field_simp [hN0, hN1]
  ring

/-- Uniform upper bound `2 (N - η)^2 / (N(N - 1)) ≤ 3` for `3 ≤ N` and `0 ≤ η ≤ N`
(Lemma `\label{SUPBND1}`). -/
theorem condExp_coord_sq_given_coord_le {N : ℕ} (hN : 3 ≤ N) {η : ℝ} (hη0 : 0 ≤ η)
    (hηN : η ≤ (N : ℝ)) :
    2 * ((N : ℝ) - η) ^ 2 / ((N : ℝ) * ((N : ℝ) - 1)) ≤ 3 := by
  have hNR : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hden : 0 < (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
  rw [div_le_iff₀ hden]
  have hsq : ((N : ℝ) - η) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- Conditional second moment `E[η_i^2 | η_j, η_k] = 2 (N - η_j - η_k)^2 / ((N - 1)(N - 2))`
for `3 ≤ N` and pairwise distinct `i, j, k` (Lemma `\label{SUPBND1}`). -/
theorem condExp_coord_sq_given_pair {N : ℕ} (hN : 3 ≤ N) {i j k : Fin N} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    (uniformSimplexMeasure N 1)[fun η ↦ η i ^ 2 | coordPairSigma N j k]
      =ᵐ[uniformSimplexMeasure N 1]
      fun η ↦ 2 * ((N : ℝ) - η j - η k) ^ 2 / (((N : ℝ) - 1) * ((N : ℝ) - 2)) := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN; linarith
  have hN2 : (N : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN; linarith
  refine (condExp_coord_pow_given_pair hN hij hik hjk 2).trans ?_
  filter_upwards with η
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
  simp only [Nat.cast_zero, Nat.cast_one, add_zero, one_mul]
  have hadd : ((N : ℝ) - 2) + 1 = (N : ℝ) - 1 := by ring
  rw [hadd]
  field_simp [hN1, hN2]
  ring

/-- Uniform upper bound `2 (N - η - ξ)^2 / ((N - 1)(N - 2)) ≤ 9` for `3 ≤ N` and
`η, ξ ≥ 0`, `η + ξ ≤ N` (Lemma `\label{SUPBND1}`). -/
theorem condExp_coord_sq_given_pair_le {N : ℕ} (hN : 3 ≤ N) {η ξ : ℝ} (hη0 : 0 ≤ η)
    (hξ0 : 0 ≤ ξ) (hηξ : η + ξ ≤ (N : ℝ)) :
    2 * ((N : ℝ) - η - ξ) ^ 2 / (((N : ℝ) - 1) * ((N : ℝ) - 2)) ≤ 9 := by
  have hNR : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hden : 0 < ((N : ℝ) - 1) * ((N : ℝ) - 2) := by nlinarith
  rw [div_le_iff₀ hden]
  have hsq : ((N : ℝ) - η - ξ) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- Conditional fourth moment `E[η_i^4 | η_j] = 24 (N - η_j)^4 / ((N + 2)(N + 1)N(N - 1))`
for `3 ≤ N` and `i ≠ j` (Lemma `\label{SUPBND1}`). -/
theorem condExp_coord_pow_four_given_coord {N : ℕ} (hN : 3 ≤ N) {i j : Fin N} (hij : i ≠ j) :
    (uniformSimplexMeasure N 1)[fun η ↦ η i ^ 4 | coordSigma N j]
      =ᵐ[uniformSimplexMeasure N 1]
      fun η ↦ 24 * ((N : ℝ) - η j) ^ 4 /
        (((N : ℝ) + 2) * ((N : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 1)) := by
  have hNR : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hNp1 : (N : ℝ) + 1 ≠ 0 := by linarith
  have hNp2 : (N : ℝ) + 2 ≠ 0 := by linarith
  refine (condExp_coord_pow_given_coord hN hij 4).trans ?_
  filter_upwards with η
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_zero]
  simp only [Nat.cast_zero, Nat.cast_one, add_zero, one_mul]
  have ha1 : ((N : ℝ) - 1) + 1 = (N : ℝ) := by ring
  have ha2 : ((N : ℝ) - 1) + (2 : ℕ) = (N : ℝ) + 1 := by push_cast; ring
  have ha3 : ((N : ℝ) - 1) + (3 : ℕ) = (N : ℝ) + 2 := by push_cast; ring
  rw [ha1, ha2, ha3]
  norm_num
  field_simp [hN0, hN1, hNp1, hNp2]
  ring

/-- Uniform upper bound `24 (N - η)^4 / ((N + 2)(N + 1)N(N - 1)) ≤ 24` for `3 ≤ N` and
`0 ≤ η ≤ N` (Lemma `\label{SUPBND1}`). -/
theorem condExp_coord_pow_four_given_coord_le {N : ℕ} (hN : 3 ≤ N) {η : ℝ} (hη0 : 0 ≤ η)
    (hηN : η ≤ (N : ℝ)) :
    24 * ((N : ℝ) - η) ^ 4 /
      (((N : ℝ) + 2) * ((N : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 1)) ≤ 24 := by
  have hNR : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hden : 0 < ((N : ℝ) + 2) * ((N : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 1) :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  rw [div_le_iff₀ hden]
  have hsq : ((N : ℝ) - η) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith
  have hfour : ((N : ℝ) - η) ^ 4 ≤ (N : ℝ) ^ 4 := by
    have h1 : ((N : ℝ) - η) ^ 4 = (((N : ℝ) - η) ^ 2) ^ 2 := by ring
    have h2 : (N : ℝ) ^ 4 = ((N : ℝ) ^ 2) ^ 2 := by ring
    rw [h1, h2]
    nlinarith [sq_nonneg ((N : ℝ) - η)]
  have hpoly : (N : ℝ) ^ 4 ≤ ((N : ℝ) + 2) * ((N : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 1) := by
    have hid : ((N : ℝ) + 2) * ((N : ℝ) + 1) * (N : ℝ) * ((N : ℝ) - 1) - (N : ℝ) ^ 4 =
        (N : ℝ) * (2 * (N : ℝ) ^ 2 - (N : ℝ) - 2) := by ring
    nlinarith
  nlinarith

end ConditionalMomentBounds

end Papers.arxiv_2504_13533
