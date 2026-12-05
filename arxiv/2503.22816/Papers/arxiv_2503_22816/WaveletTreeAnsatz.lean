/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Lexing Ying, "Solving the
   Fokker–Planck Equation of Discretized Dean–Kawasaki Models with Functional Hierarchical
   Tensor", arXiv:2503.22816, https://arxiv.org/abs/2503.22816, DOI:
   https://doi.org/10.1137/25m1746318. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import PaperLib.NumericalAnalysis.LinearAlgebra.TreeTensorNetwork.Recovery
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2503_22816.ObservablesAndExperiments
public import Papers.arxiv_2503_22816.SimplexWaveletPipeline

/-!
# Functional Hierarchical Tensor Over a Wavelet Basis (FHT-W) and Interpolation

This module formalizes the functional hierarchical tensor over a wavelet basis (FHT-W) density and
observable ansatz, its $L^2([-1, 1]^{2^L - 1})$ orthonormal contraction properties, observable
pushforwards to normalized wavelet coordinates, and the point-query interpolation and exact
recovery algorithm from Tang and Ying, *Solving the Fokker-Planck Equation of Discretized
Dean-Kawasaki Models with Functional Hierarchical Tensor*
(`main.tex`, Sections 3.2, 3.3, and 4.1):

1. **Probability-orthonormal Legendre basis on `[-1, 1]`**:
   `fhtwRefMeasure` (`TauCeti.Probability.uniformMeasure (-1) 1`),
   `fhtwLegendreBasis` (`Polynomial.probLegendreFun (-1) 1`), low-degree evaluations,
   continuity, measurability, $L^2([-1, 1])$ orthonormality, and product reference measures
   `waveletProdRefMeasure` and `fhtwProdRefMeasure`.
2. **FHT-W tree tensor network ansatz**:
   vertex-set equivalences `fhtwExtEquiv` and `fhtwIntEquiv`,
   `FHTWTensor`, coefficient tensor `fhtwCoeffTensor`, functional
   evaluation `fhtwEvalFun`, explicit dyadic contraction and Cartesian basis
   expansions, continuity, and $L^2([-1, 1]^{2^L - 1})$ Parseval / expectation contraction
   (`integral_fhtwEvalFun_mul_fhtwEvalFun`, `integral_sq_fhtwEvalFun`,
   `integral_fhtwEvalFun`).
3. **Wavelet observable pushforwards and empirical expectation bounds**:
   `waveletObservable1D`, `waveletObservable2D`, specializations to
   Shannon and 2-Rényi entropies, exact empirical sample expectations, and uniform surrogate
   approximation error bounds (`abs_integral_empiricalNormWavelet1D_sub_le`).
4. **Point-query interpolation and Algorithm 1 exact recovery on `fhtwTreeGraph L`**:
   point-evaluation sketch tensors `fhtwPointSketch` and `fhtwNodeSketch`,
   distinct-node Vandermonde/Legendre injectivity (`mulVec_injective_fhtwNodeSketch`),
   core-determining and sketched linear equations, pseudoinverse and Euclidean least-squares
   recovery of external $B_k$, direct point-query evaluation of internal $B_k$ and edge matrices
   $Z_{(k, v)}$, rank bound $\mathrm{rank}(Z_{(k, v)}) \le r_e$, and end-to-end exact FHT-W
   recovery (`existsUnique_fhtw_exactRecovery`).
5. **`L = 6` (`d = 64`) FHT-W tree architecture and nontrivial concrete witnesses**:
   exact tree/vertex/edge/degree counts for `fhtwTreeGraph 6` (`fhtwTreeGraph_six_architecture`)
   and an explicit rank-2, degree-1 FHT-W witness on `L = 2` (`witnessFHTWTensorL2`).

## Main declarations

- `fhtwRefMeasure`, `fhtwLegendreBasis`,
  `fhtwLegendreBasis_zero`, `fhtwLegendreBasis_one`,
  `continuous_fhtwLegendreBasis`, `measurable_fhtwLegendreBasis`,
  `integrable_fhtwLegendreBasis_mul`, `integral_fhtwLegendreBasis_mul`,
  `waveletProdRefMeasure`, `fhtwProdRefMeasure`.
- `fhtwExtEquiv`, `fhtwIntEquiv`, `fhtwCoordOfWavelet`,
  `waveletOfFhtwCoord`, `FHTWTensor`, `fhtwCoeffTensor`,
  `fhtwCoeffTensor_eq_sum`, `fhtwEvalFun`,
  `fhtwEvalFun_eq_sum_contraction`, `fhtwEvalFun_eq_sum_coeff_mul_prod`,
  `continuous_fhtwEvalFun`, `measurable_fhtwEvalFun`,
  `integral_fhtwEvalFun_mul_fhtwEvalFun`, `integral_sq_fhtwEvalFun`,
  `integral_fhtwEvalFun`.
- `waveletObservable1D`, `waveletObservable2D`,
  `waveletObservable1D_simplexToNormWavelet1D`,
  `waveletObservable2D_simplexToNormWavelet2D`,
  `continuous_waveletObservable1D`, `continuous_waveletObservable2D`,
  `shannonWaveletObservable1D`, `renyiTwoWaveletObservable1D`,
  `shannonWaveletObservable2D`, `renyiTwoWaveletObservable2D`,
  `integral_empiricalNormWavelet1D_waveletObservable1D`,
  `integral_empiricalNormWavelet2D_waveletObservable2D`,
  `abs_integral_empiricalNormWavelet1D_sub_le`.
- `fhtwPointSketch`, `fhtwNodeSketch`,
  `mulVec_injective_fhtwNodeSketch`, `fhtw_core_determining_ext`,
  `fhtw_core_determining_int`, `fhtw_sketched_linear_eq_ext`,
  `fhtw_sketched_linear_eq_int`,
  `fhtwNodeSketch_mulVec_sketchedExtRHS`,
  `fhtw_sketchedExtRHS_eq_pinv_mulVec`,
  `fhtw_isLeastSquaresSol_sketchedExtRHS_iff`,
  `fhtw_sketchedIntRHS_pointSketch`,
  `fhtw_sketchedEdgeMatrix_pointSketch`,
  `rank_fhtw_sketchedEdgeMatrix_le`, `existsUnique_fhtw_exactRecovery`.
- `fhtwTreeGraph_six_architecture`, `witnessFHTWTensorL2`,
  `fhtwCoeffTensor_witnessFHTWTensorL2`,
  `fhtwEvalFun_witnessFHTWTensorL2`,
  `witness_fhtw_L2_moments_and_sketch`.

## Source correspondence

Read against `main.tex`:

- `\label{sec: ansatz}`,
  `\label{fig:wavelet_FHT_L_3}`:
  `fhtwLegendreBasis`, `FHTWTensor`, `fhtwCoeffTensor`,
  `fhtwEvalFun`, `fhtwCoeffTensor_eq_sum`,
  `fhtwEvalFun_eq_sum_contraction`,
  `integral_fhtwEvalFun_mul_fhtwEvalFun`.
- `\label{sec: interpolation}`, `\label{alg:tree-based FTN interpolation internal}`:
  `waveletObservable1D`, `waveletObservable2D`,
  `fhtwPointSketch`, `fhtwNodeSketch`,
  `fhtw_core_determining_ext`, `fhtw_core_determining_int`,
  `fhtw_sketched_linear_eq_ext`, `fhtw_sketched_linear_eq_int`,
  `fhtwNodeSketch_mulVec_sketchedExtRHS`,
  `fhtw_sketchedExtRHS_eq_pinv_mulVec`,
  `fhtw_sketchedIntRHS_pointSketch`,
  `fhtw_sketchedEdgeMatrix_pointSketch`,
  `existsUnique_fhtw_exactRecovery`.
- `\label{sec: protocol}`, `\label{tab:parameters}`:
  `fhtwTreeGraph_six_architecture`.

## Formalization Notes

None (see `README.md#formalization-notes` for the project-wide source discrepancy record).
-/

@[expose] public section

namespace Papers.arxiv_2503_22816

open MeasureTheory ProbabilityTheory Finset Set SimpleGraph
open scoped BigOperators ENNReal Matrix Polynomial Topology

/-! ### 1. Probability-Orthonormal Legendre Basis on `[-1, 1]` -/

section LegendreBasis

/-- Normalized uniform probability measure on `[-1, 1]`. -/
noncomputable def fhtwRefMeasure : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1

lemma fhtwRefMeasure_def : fhtwRefMeasure = TauCeti.Probability.uniformMeasure (-1) 1 := rfl

/-- Probability measure instance for `fhtwRefMeasure`. -/
instance instIsProbabilityMeasureFhtwRefMeasure : IsProbabilityMeasure fhtwRefMeasure :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)

/-- Univariate probability-orthonormal Legendre basis `{ψ_i}_{i = 0}^q` of degree at most `q` on
`[-1, 1]` (`n_k = q + 1`). -/
noncomputable def fhtwLegendreBasis (q : ℕ) (i : Fin (q + 1)) (x : ℝ) : ℝ :=
  Polynomial.probLegendreFun (-1) 1 i.1 x

lemma fhtwLegendreBasis_def (q : ℕ) (i : Fin (q + 1)) (x : ℝ) :
    fhtwLegendreBasis q i x = Polynomial.probLegendreFun (-1) 1 i.1 x := rfl

/-- The degree-0 basis function is identically `1`. -/
@[simp, grind =]
lemma fhtwLegendreBasis_zero (q : ℕ) (x : ℝ) : fhtwLegendreBasis q 0 x = 1 :=
  Polynomial.probLegendreFun_zero (-1) 1 x

/-- The degree-1 basis function on `[-1, 1]` is `√3 * x`. -/
theorem fhtwLegendreBasis_one (q : ℕ) (x : ℝ) :
    fhtwLegendreBasis (q + 1) 1 x = Real.sqrt 3 * x := by
  rw [fhtwLegendreBasis_def, Fin.val_one, Polynomial.probLegendreFun_one (-1) 1 x]
  ring

/-- Every `fhtwLegendreBasis q i` is continuous on `ℝ`. -/
theorem continuous_fhtwLegendreBasis (q : ℕ) (i : Fin (q + 1)) :
    Continuous (fhtwLegendreBasis q i) :=
  Polynomial.continuous_probLegendreFun (-1) 1 i.1

/-- Every `fhtwLegendreBasis q i` is measurable. -/
theorem measurable_fhtwLegendreBasis (q : ℕ) (i : Fin (q + 1)) :
    Measurable (fhtwLegendreBasis q i) :=
  (continuous_fhtwLegendreBasis q i).measurable

/-- Product integrability of `fhtwLegendreBasis q` under `fhtwRefMeasure`.
-/
theorem integrable_fhtwLegendreBasis_mul (q : ℕ) (i j : Fin (q + 1)) :
    Integrable (fun x ↦ fhtwLegendreBasis q i x * fhtwLegendreBasis q j x) fhtwRefMeasure :=
  Polynomial.integrable_probLegendreFun_mul_uniformMeasure (-1) 1 i.1 j.1

/-- Exact `L²([-1, 1])` orthonormality of `fhtwLegendreBasis q` under
`fhtwRefMeasure`. -/
theorem integral_fhtwLegendreBasis_mul (q : ℕ) (i j : Fin (q + 1)) :
    ∫ x, fhtwLegendreBasis q i x * fhtwLegendreBasis q j x ∂fhtwRefMeasure =
      if i = j then 1 else 0 := by
  unfold fhtwLegendreBasis fhtwRefMeasure
  rw [Polynomial.integral_probLegendreFun_mul_uniformMeasure (by norm_num : (-1 : ℝ) < 1) i.1 j.1]
  simp [Fin.ext_iff]

/-- Product uniform reference measure on the `L`-level wavelet hypercube
`Fourier.HaarDetailIdx L → ℝ`. -/
noncomputable def waveletProdRefMeasure (L : ℕ) : Measure (Fourier.HaarDetailIdx L → ℝ) :=
  Measure.pi fun _ ↦ fhtwRefMeasure

lemma waveletProdRefMeasure_def (L : ℕ) :
    waveletProdRefMeasure L = Measure.pi fun _ : Fourier.HaarDetailIdx L ↦ fhtwRefMeasure := rfl

/-- Product probability measure instance for `waveletProdRefMeasure L`. -/
instance instIsProbabilityMeasureWaveletProdRefMeasure (L : ℕ) :
    IsProbabilityMeasure (waveletProdRefMeasure L) := by
  rw [waveletProdRefMeasure_def]
  infer_instance

/-- Product uniform reference measure indexed by external vertices `(k : fhtwExtFinset L) → ℝ`. -/
noncomputable def fhtwProdRefMeasure (L : ℕ) : Measure ((k : fhtwExtFinset L) → ℝ) :=
  Measure.pi fun _ ↦ fhtwRefMeasure

lemma fhtwProdRefMeasure_def (L : ℕ) :
    fhtwProdRefMeasure L = Measure.pi fun _ : fhtwExtFinset L ↦ fhtwRefMeasure := rfl

/-- Product probability measure instance for `fhtwProdRefMeasure L`. -/
instance instIsProbabilityMeasureFhtwProdRefMeasure (L : ℕ) :
    IsProbabilityMeasure (fhtwProdRefMeasure L) := by
  rw [fhtwProdRefMeasure_def]
  infer_instance

end LegendreBasis

/-! ### 2. FHT-W Functional Tree Tensor Network Ansatz -/

section FHTWAnsatz

/-- Canonical bijection between wavelet detail indices `Fourier.HaarDetailIdx L` and the external
vertex subtype `fhtwExtFinset L` of `fhtwTreeGraph L`. -/
def fhtwExtEquiv (L : ℕ) : Fourier.HaarDetailIdx L ≃ fhtwExtFinset L where
  toFun v := ⟨Sum.inl v, mem_fhtwExtFinset.mpr ⟨v, rfl⟩⟩
  invFun u := by
    rcases u with ⟨x, hu⟩
    cases x with
    | inl v => exact v
    | inr w =>
      exact False.elim (by
        obtain ⟨v, hv⟩ := mem_fhtwExtFinset.mp hu
        exact Sum.inl_ne_inr hv.symm)
  left_inv _ := rfl
  right_inv u := by
    rcases u with ⟨x, hu⟩
    cases x with
    | inl v => rfl
    | inr w =>
      exact False.elim (by
        obtain ⟨v, hv⟩ := mem_fhtwExtFinset.mp hu
        exact Sum.inl_ne_inr hv.symm)

@[simp, grind =]
lemma fhtwExtEquiv_apply (L : ℕ) (v : Fourier.HaarDetailIdx L) :
    (fhtwExtEquiv L v).1 = Sum.inl v := rfl

@[simp, grind =]
lemma inl_fhtwExtEquiv_symm (L : ℕ) (u : fhtwExtFinset L) :
    (Sum.inl ((fhtwExtEquiv L).symm u) : FHTWVertex L) = u.1 := by
  rcases u with ⟨x, hu⟩
  cases x with
  | inl v => rfl
  | inr w =>
    exact False.elim (by
      obtain ⟨v, hv⟩ := mem_fhtwExtFinset.mp hu
      exact Sum.inl_ne_inr hv.symm)

/-- Canonical bijection between internal wavelet indices `Fourier.HaarDetailIdx (L - 1)` and the
internal vertex subtype `{x : FHTWVertex L // x ∉ fhtwExtFinset L}`. -/
def fhtwIntEquiv (L : ℕ) :
    Fourier.HaarDetailIdx (L - 1) ≃ {x : FHTWVertex L // x ∉ fhtwExtFinset L} where
  toFun w := ⟨Sum.inr w, fun h ↦ by
    obtain ⟨v, hv⟩ := mem_fhtwExtFinset.mp h
    exact Sum.inl_ne_inr hv.symm⟩
  invFun u := by
    rcases u with ⟨x, hu⟩
    cases x with
    | inl v => exact False.elim (hu (mem_fhtwExtFinset.mpr ⟨v, rfl⟩))
    | inr w => exact w
  left_inv _ := rfl
  right_inv u := by
    rcases u with ⟨x, hu⟩
    cases x with
    | inl v => exact False.elim (hu (mem_fhtwExtFinset.mpr ⟨v, rfl⟩))
    | inr w => rfl

@[simp, grind =]
lemma fhtwIntEquiv_apply (L : ℕ) (w : Fourier.HaarDetailIdx (L - 1)) :
    (fhtwIntEquiv L w).1 = Sum.inr w := rfl

@[simp, grind =]
lemma inr_fhtwIntEquiv_symm (L : ℕ) (u : {x : FHTWVertex L // x ∉ fhtwExtFinset L}) :
    (Sum.inr ((fhtwIntEquiv L).symm u) : FHTWVertex L) = u.1 := by
  rcases u with ⟨x, hu⟩
  cases x with
  | inl v => exact False.elim (hu (mem_fhtwExtFinset.mpr ⟨v, rfl⟩))
  | inr w => rfl

/-- Reindexes a wavelet-indexed tuple `Fourier.HaarDetailIdx L → X` to `(u : fhtwExtFinset L) → X`.
-/
def fhtwCoordOfWavelet {L : ℕ} {X : Type*} (c : Fourier.HaarDetailIdx L → X)
    (u : fhtwExtFinset L) : X :=
  c ((fhtwExtEquiv L).symm u)

/-- Reindexes an external-vertex tuple `(u : fhtwExtFinset L) → X` to `Fourier.HaarDetailIdx L → X`.
-/
def waveletOfFhtwCoord {L : ℕ} {X : Type*} (x : (u : fhtwExtFinset L) → X)
    (v : Fourier.HaarDetailIdx L) : X :=
  x (fhtwExtEquiv L v)

lemma fhtwCoordOfWavelet_def {L : ℕ} {X : Type*} (c : Fourier.HaarDetailIdx L → X)
    (u : fhtwExtFinset L) :
    fhtwCoordOfWavelet c u = c ((fhtwExtEquiv L).symm u) := rfl

lemma waveletOfFhtwCoord_def {L : ℕ} {X : Type*} (x : (u : fhtwExtFinset L) → X)
    (v : Fourier.HaarDetailIdx L) :
    waveletOfFhtwCoord x v = x (fhtwExtEquiv L v) := rfl

@[simp]
lemma fhtwCoordOfWavelet_waveletOfFhtwCoord {L : ℕ} {X : Type*}
    (x : (u : fhtwExtFinset L) → X) :
    fhtwCoordOfWavelet (waveletOfFhtwCoord x) = x := by
  ext u
  simp [fhtwCoordOfWavelet_def, waveletOfFhtwCoord_def]

@[simp]
lemma waveletOfFhtwCoord_fhtwCoordOfWavelet {L : ℕ} {X : Type*}
    (c : Fourier.HaarDetailIdx L → X) :
    waveletOfFhtwCoord (fhtwCoordOfWavelet c) = c := by
  ext v
  simp [fhtwCoordOfWavelet_def, waveletOfFhtwCoord_def]

/-- Functional hierarchical tensor over a wavelet basis (FHT-W) with `L` dyadic levels, edge bond
dimensions `r : (fhtwTreeGraph L).edgeSet → ℕ`, and univariate Legendre degree bound `q`
(physical mode dimension `q + 1` at each external node). -/
abbrev FHTWTensor (L : ℕ) (r : (fhtwTreeGraph L).edgeSet → ℕ) (q : ℕ) : Type :=
  TreeTensorNetwork.TreeTensor (fhtwTreeGraph L) (fhtwExtFinset L) (fun _ ↦ q + 1) r ℝ

/-- Discrete coefficient tensor `D(i)` of an FHT-W tensor `G` indexed by wavelet multi-indices
`i : Fourier.HaarDetailIdx L → Fin (q + 1)`. -/
noncomputable def fhtwCoeffTensor {L : ℕ} {r : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ}
    (G : FHTWTensor L r q) (i : Fourier.HaarDetailIdx L → Fin (q + 1)) : ℝ :=
  G.eval (fhtwCoordOfWavelet i)

lemma fhtwCoeffTensor_def {L : ℕ} {r : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ}
    (G : FHTWTensor L r q) (i : Fourier.HaarDetailIdx L → Fin (q + 1)) :
    fhtwCoeffTensor G i = G.eval (fhtwCoordOfWavelet i) := rfl

/-- Explicit dyadic vertex contraction formula for `fhtwCoeffTensor`. -/
theorem fhtwCoeffTensor_eq_sum {L : ℕ} {r : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ}
    (G : FHTWTensor L r q) (i : Fourier.HaarDetailIdx L → Fin (q + 1)) :
    fhtwCoeffTensor G i =
      ∑ α : (e : (fhtwTreeGraph L).edgeSet) → Fin (r e),
        (∏ v : Fourier.HaarDetailIdx L,
          G.extCore (fhtwExtEquiv L v) (i v) (TreeTensorNetwork.restrictBond α (Sum.inl v))) *
        (∏ w : Fourier.HaarDetailIdx (L - 1),
          G.intCore (fhtwIntEquiv L w) (TreeTensorNetwork.restrictBond α (Sum.inr w))) := by
  rw [fhtwCoeffTensor_def, TreeTensorNetwork.TreeTensor.eval_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← (fhtwExtEquiv L).prod_comp, ← (fhtwIntEquiv L).prod_comp]
  rfl

/-- Functional evaluation `p(c)` of an FHT-W tensor `G` on the normalized wavelet coordinate space
`Fourier.HaarDetailIdx L → ℝ` using `fhtwLegendreBasis q`. -/
noncomputable def fhtwEvalFun {L : ℕ} {r : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ}
    (G : FHTWTensor L r q) (c : Fourier.HaarDetailIdx L → ℝ) : ℝ :=
  G.evalFun (fun _ ↦ fhtwLegendreBasis q) (fhtwCoordOfWavelet c)

lemma fhtwEvalFun_def {L : ℕ} {r : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ}
    (G : FHTWTensor L r q) (c : Fourier.HaarDetailIdx L → ℝ) :
    fhtwEvalFun G c = G.evalFun (fun _ ↦ fhtwLegendreBasis q) (fhtwCoordOfWavelet c) := rfl

/-- Explicit dyadic functional contraction formula for `fhtwEvalFun`. -/
theorem fhtwEvalFun_eq_sum_contraction {L : ℕ} {r : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ}
    (G : FHTWTensor L r q) (c : Fourier.HaarDetailIdx L → ℝ) :
    fhtwEvalFun G c =
      ∑ α : (e : (fhtwTreeGraph L).edgeSet) → Fin (r e),
        (∏ v : Fourier.HaarDetailIdx L,
          ∑ i_v : Fin (q + 1),
            G.extCore (fhtwExtEquiv L v) i_v (TreeTensorNetwork.restrictBond α (Sum.inl v)) *
              fhtwLegendreBasis q i_v (c v)) *
        (∏ w : Fourier.HaarDetailIdx (L - 1),
          G.intCore (fhtwIntEquiv L w) (TreeTensorNetwork.restrictBond α (Sum.inr w))) := by
  rw [fhtwEvalFun_def, TreeTensorNetwork.TreeTensor.evalFun_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← (fhtwExtEquiv L).prod_comp, ← (fhtwIntEquiv L).prod_comp]
  rfl

private def fhtwMultiIdxEquiv (L q : ℕ) :
    (Fourier.HaarDetailIdx L → Fin (q + 1)) ≃ ((k : fhtwExtFinset L) → Fin (q + 1)) where
  toFun := fhtwCoordOfWavelet
  invFun := waveletOfFhtwCoord
  left_inv := waveletOfFhtwCoord_fhtwCoordOfWavelet
  right_inv := fhtwCoordOfWavelet_waveletOfFhtwCoord

/-- Cartesian Legendre polynomial chaos expansion of `fhtwEvalFun G c` in terms of
`fhtwCoeffTensor G`. -/
theorem fhtwEvalFun_eq_sum_coeff_mul_prod {L : ℕ} {r : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ}
    (G : FHTWTensor L r q) (c : Fourier.HaarDetailIdx L → ℝ) :
    fhtwEvalFun G c =
      ∑ i : Fourier.HaarDetailIdx L → Fin (q + 1),
        fhtwCoeffTensor G i * ∏ v : Fourier.HaarDetailIdx L, fhtwLegendreBasis q (i v) (c v) := by
  rw [fhtwEvalFun_def, TreeTensorNetwork.TreeTensor.evalFun_eq_sum_eval_mul_prod,
    ← (fhtwMultiIdxEquiv L q).sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change fhtwCoeffTensor G i * ∏ k : fhtwExtFinset L,
      fhtwLegendreBasis q (fhtwCoordOfWavelet i k) (fhtwCoordOfWavelet c k) = _
  rw [← (fhtwExtEquiv L).prod_comp]
  rfl

/-- Every FHT-W functional evaluation `fhtwEvalFun G` is continuous on
`Fourier.HaarDetailIdx L → ℝ`. -/
theorem continuous_fhtwEvalFun {L : ℕ} {r : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ}
    (G : FHTWTensor L r q) : Continuous (fhtwEvalFun G) := by
  have heq : fhtwEvalFun G = fun c ↦
      ∑ i : Fourier.HaarDetailIdx L → Fin (q + 1),
        fhtwCoeffTensor G i * ∏ v : Fourier.HaarDetailIdx L, fhtwLegendreBasis q (i v) (c v) :=
    funext (fhtwEvalFun_eq_sum_coeff_mul_prod G)
  rw [heq]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    continuous_const.mul (continuous_finsetProd Finset.univ fun v _ ↦
      (continuous_fhtwLegendreBasis q (i v)).comp (continuous_apply v))

/-- Every FHT-W functional evaluation `fhtwEvalFun G` is measurable. -/
theorem measurable_fhtwEvalFun {L : ℕ} {r : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ}
    (G : FHTWTensor L r q) : Measurable (fhtwEvalFun G) :=
  (continuous_fhtwEvalFun G).measurable

/-- Orthonormal $L^2([-1, 1]^{2^L - 1})$ inner-product contraction between two FHT-W functional
evaluations over `waveletProdRefMeasure L`. -/
theorem integral_fhtwEvalFun_mul_fhtwEvalFun (L : ℕ)
    {r r' : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ}
    (G : FHTWTensor L r q) (H : FHTWTensor L r' q) :
    ∫ c, fhtwEvalFun G c * fhtwEvalFun H c ∂(waveletProdRefMeasure L) =
      ∑ i : Fourier.HaarDetailIdx L → Fin (q + 1),
        fhtwCoeffTensor G i * fhtwCoeffTensor H i := by
  rw [waveletProdRefMeasure_def]
  have hint : ∀ (i j : Fourier.HaarDetailIdx L → Fin (q + 1)),
      Integrable (fun c : Fourier.HaarDetailIdx L → ℝ ↦
        (fhtwCoeffTensor G i * fhtwCoeffTensor H j) *
          ∏ v : Fourier.HaarDetailIdx L,
            (fhtwLegendreBasis q (i v) (c v) * fhtwLegendreBasis q (j v) (c v)))
        (Measure.pi fun _ : Fourier.HaarDetailIdx L ↦ fhtwRefMeasure) := fun i j ↦
    (Integrable.fintype_prod_dep (μ := fun _ : Fourier.HaarDetailIdx L ↦ fhtwRefMeasure)
      fun v ↦ integrable_fhtwLegendreBasis_mul q (i v) (j v)).const_mul _
  have hexp : (fun c ↦ fhtwEvalFun G c * fhtwEvalFun H c) = fun c ↦
      ∑ i : Fourier.HaarDetailIdx L → Fin (q + 1),
      ∑ j : Fourier.HaarDetailIdx L → Fin (q + 1),
        (fhtwCoeffTensor G i * fhtwCoeffTensor H j) *
          ∏ v : Fourier.HaarDetailIdx L,
            (fhtwLegendreBasis q (i v) (c v) * fhtwLegendreBasis q (j v) (c v)) := by
    ext c
    rw [fhtwEvalFun_eq_sum_coeff_mul_prod, fhtwEvalFun_eq_sum_coeff_mul_prod, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  rw [hexp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  have hpi : ∀ j : Fourier.HaarDetailIdx L → Fin (q + 1),
      (∫ c, (fhtwCoeffTensor G i * fhtwCoeffTensor H j) *
        ∏ v : Fourier.HaarDetailIdx L,
          (fhtwLegendreBasis q (i v) (c v) * fhtwLegendreBasis q (j v) (c v))
        ∂(Measure.pi fun _ : Fourier.HaarDetailIdx L ↦ fhtwRefMeasure)) =
      (fhtwCoeffTensor G i * fhtwCoeffTensor H j) *
        ∏ v : Fourier.HaarDetailIdx L, if i v = j v then 1 else 0 := fun j ↦ by
    rw [integral_const_mul,
      integral_fintype_prod_eq_prod (μ := fun _ : Fourier.HaarDetailIdx L ↦ fhtwRefMeasure)
        (fun v x ↦ fhtwLegendreBasis q (i v) x * fhtwLegendreBasis q (j v) x)]
    congr 1
    exact Finset.prod_congr rfl fun v _ ↦ integral_fhtwLegendreBasis_mul q (i v) (j v)
  simp_rw [hpi]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne
    obtain ⟨v, hv⟩ := Function.ne_iff.mp (Ne.symm hne)
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), mul_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Orthonormal $L^2([-1, 1]^{2^L - 1})$ Parseval energy identity for an FHT-W function. -/
theorem integral_sq_fhtwEvalFun (L : ℕ) {r : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ}
    (G : FHTWTensor L r q) :
    ∫ c, (fhtwEvalFun G c) ^ 2 ∂(waveletProdRefMeasure L) =
      ∑ i : Fourier.HaarDetailIdx L → Fin (q + 1), (fhtwCoeffTensor G i) ^ 2 := by
  simpa only [sq] using integral_fhtwEvalFun_mul_fhtwEvalFun L G G

/-- Expectation of an FHT-W function under `waveletProdRefMeasure L` equals its
zero-multi-index coefficient `fhtwCoeffTensor G 0`. -/
theorem integral_fhtwEvalFun (L : ℕ) {r : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ}
    (G : FHTWTensor L r q) :
    ∫ c, fhtwEvalFun G c ∂(waveletProdRefMeasure L) = fhtwCoeffTensor G 0 := by
  rw [waveletProdRefMeasure_def]
  have hint : ∀ i : Fourier.HaarDetailIdx L → Fin (q + 1),
      Integrable (fun c : Fourier.HaarDetailIdx L → ℝ ↦
        fhtwCoeffTensor G i *
          ∏ v : Fourier.HaarDetailIdx L, fhtwLegendreBasis q (i v) (c v))
        (Measure.pi fun _ : Fourier.HaarDetailIdx L ↦ fhtwRefMeasure) := fun i ↦
    (Integrable.fintype_prod_dep (μ := fun _ : Fourier.HaarDetailIdx L ↦ fhtwRefMeasure)
      fun v ↦ by simpa only [fhtwLegendreBasis_zero, mul_one] using
        integrable_fhtwLegendreBasis_mul q (i v) 0).const_mul _
  have hexp : fhtwEvalFun G = fun c ↦
      ∑ i : Fourier.HaarDetailIdx L → Fin (q + 1),
        fhtwCoeffTensor G i *
          ∏ v : Fourier.HaarDetailIdx L, fhtwLegendreBasis q (i v) (c v) :=
    funext (fhtwEvalFun_eq_sum_coeff_mul_prod G)
  rw [hexp, integral_finsetSum _ fun i _ ↦ hint i]
  have hpi : ∀ i : Fourier.HaarDetailIdx L → Fin (q + 1),
      (∫ c, fhtwCoeffTensor G i *
        ∏ v : Fourier.HaarDetailIdx L, fhtwLegendreBasis q (i v) (c v)
        ∂(Measure.pi fun _ : Fourier.HaarDetailIdx L ↦ fhtwRefMeasure)) =
      fhtwCoeffTensor G i * ∏ v : Fourier.HaarDetailIdx L, if i v = 0 then 1 else 0 := fun i ↦ by
    rw [integral_const_mul,
      integral_fintype_prod_eq_prod (μ := fun _ : Fourier.HaarDetailIdx L ↦ fhtwRefMeasure)
        (fun v x ↦ fhtwLegendreBasis q (i v) x)]
    congr 1
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    simpa only [fhtwLegendreBasis_zero, mul_one] using integral_fhtwLegendreBasis_mul q (i v) 0
  simp_rw [hpi]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hne
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hne
    have hv' : i v ≠ 0 := hv
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv']), mul_zero]
  · intro h0
    exact False.elim (h0 (Finset.mem_univ 0))

/-- Product-measure $L^2$ contraction on `(k : fhtwExtFinset L) → ℝ` via
`TreeTensorNetwork.TreeTensor.integral_evalFun_mul_evalFun`. -/
theorem integral_evalFun_fhtwProdRefMeasure (L : ℕ)
    {r r' : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ}
    (G : FHTWTensor L r q) (H : FHTWTensor L r' q) :
    ∫ x, G.evalFun (fun _ ↦ fhtwLegendreBasis q) x *
        H.evalFun (fun _ ↦ fhtwLegendreBasis q) x ∂(fhtwProdRefMeasure L) =
      ∑ i : (k : fhtwExtFinset L) → Fin (q + 1), G.eval i * H.eval i :=
  G.integral_evalFun_mul_evalFun (fun _ ↦ fhtwRefMeasure) H (fun _ ↦ fhtwLegendreBasis q)
    (fun _ a b ↦ integrable_fhtwLegendreBasis_mul q a b)
    (fun _ a b ↦ integral_fhtwLegendreBasis_mul q a b)

end FHTWAnsatz

/-! ### 3. Wavelet Observable Pushforwards & Empirical Expectation Bounds -/

section WaveletObservables

/-- Pushforward `M(c) = M(s⁻¹(IDWT(affineUnnormalize(c))))` of a 1D simplex observable `M` to
normalized wavelet coordinates `Fourier.HaarDetailIdx L → ℝ`. -/
noncomputable def waveletObservable1D (L : ℕ) (μ σ : Fourier.HaarDetailIdx L → ℝ) (α : ℝ)
    (M : Convexity.openSimplex (Fin (2 ^ L)) → ℝ) (c : Fourier.HaarDetailIdx L → ℝ) : ℝ :=
  M (normWaveletToSimplex1D L μ σ α c)

/-- Pushforward `M(c) = M(s⁻¹(IDWT₂(affineUnnormalize(c))))` of a 2D simplex observable `M` to
normalized wavelet coordinates `Fourier.HaarDetailIdx (2 * k) → ℝ`. -/
noncomputable def waveletObservable2D (k : ℕ) (μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ) (α : ℝ)
    (M : Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k)) → ℝ)
    (c : Fourier.HaarDetailIdx (2 * k) → ℝ) : ℝ :=
  M (normWaveletToSimplex2D k μ σ α c)

lemma waveletObservable1D_def (L : ℕ) (μ σ : Fourier.HaarDetailIdx L → ℝ) (α : ℝ)
    (M : Convexity.openSimplex (Fin (2 ^ L)) → ℝ) (c : Fourier.HaarDetailIdx L → ℝ) :
    waveletObservable1D L μ σ α M c = M (normWaveletToSimplex1D L μ σ α c) := rfl

lemma waveletObservable2D_def (k : ℕ) (μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ) (α : ℝ)
    (M : Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k)) → ℝ)
    (c : Fourier.HaarDetailIdx (2 * k) → ℝ) :
    waveletObservable2D k μ σ α M c = M (normWaveletToSimplex2D k μ σ α c) := rfl

/-- Composing `waveletObservable1D` with `simplexToNormWavelet1D` recovers
the original simplex observable `M`. -/
@[simp]
theorem waveletObservable1D_simplexToNormWavelet1D (L : ℕ)
    {μ σ : Fourier.HaarDetailIdx L → ℝ} {α : ℝ} (hα : α ≠ 0) (hσ : ∀ idx, σ idx ≠ 0)
    (M : Convexity.openSimplex (Fin (2 ^ L)) → ℝ)
    (π : Convexity.openSimplex (Fin (2 ^ L))) :
    waveletObservable1D L μ σ α M (simplexToNormWavelet1D L μ σ α π) = M π := by
  rw [waveletObservable1D_def, normWaveletToSimplex1D_simplexToNormWavelet1D L hα hσ]

/-- Composing `waveletObservable2D` with `simplexToNormWavelet2D` recovers
the original 2D simplex observable `M`. -/
@[simp]
theorem waveletObservable2D_simplexToNormWavelet2D (k : ℕ)
    {μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ} {α : ℝ} (hα : α ≠ 0) (hσ : ∀ idx, σ idx ≠ 0)
    (M : Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k)) → ℝ)
    (π : Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))) :
    waveletObservable2D k μ σ α M (simplexToNormWavelet2D k μ σ α π) = M π := by
  rw [waveletObservable2D_def, normWaveletToSimplex2D_simplexToNormWavelet2D k hα hσ]

/-- Continuity of `waveletObservable1D` for any continuous simplex observable `M`. -/
theorem continuous_waveletObservable1D (L : ℕ) (μ σ : Fourier.HaarDetailIdx L → ℝ) (α : ℝ)
    {M : Convexity.openSimplex (Fin (2 ^ L)) → ℝ} (hM : Continuous M) :
    Continuous (waveletObservable1D L μ σ α M) :=
  hM.comp (continuous_normWaveletToSimplex1D L μ σ α)

/-- Continuity of `waveletObservable2D` for any continuous 2D simplex observable `M`.
-/
theorem continuous_waveletObservable2D (k : ℕ) (μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ) (α : ℝ)
    {M : Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k)) → ℝ} (hM : Continuous M) :
    Continuous (waveletObservable2D k μ σ α M) :=
  hM.comp (continuous_normWaveletToSimplex2D k μ σ α)

/-- 1D Shannon entropy observable pushed forward to normalized wavelet coordinates. -/
noncomputable def shannonWaveletObservable1D (L : ℕ) (μ σ : Fourier.HaarDetailIdx L → ℝ)
    (α : ℝ) (c : Fourier.HaarDetailIdx L → ℝ) : ℝ :=
  waveletObservable1D L μ σ α shannonObservable c

lemma shannonWaveletObservable1D_def (L : ℕ) (μ σ : Fourier.HaarDetailIdx L → ℝ)
    (α : ℝ) (c : Fourier.HaarDetailIdx L → ℝ) :
    shannonWaveletObservable1D L μ σ α c = waveletObservable1D L μ σ α shannonObservable c := rfl

@[simp]
theorem shannonWaveletObservable1D_simplexToNormWavelet1D (L : ℕ)
    {μ σ : Fourier.HaarDetailIdx L → ℝ} {α : ℝ} (hα : α ≠ 0) (hσ : ∀ idx, σ idx ≠ 0)
    (π : Convexity.openSimplex (Fin (2 ^ L))) :
    shannonWaveletObservable1D L μ σ α (simplexToNormWavelet1D L μ σ α π) =
      shannonObservable π :=
  waveletObservable1D_simplexToNormWavelet1D L hα hσ shannonObservable π

/-- 1D 2-Rényi entropy observable pushed forward to normalized wavelet coordinates. -/
noncomputable def renyiTwoWaveletObservable1D (L : ℕ) (μ σ : Fourier.HaarDetailIdx L → ℝ)
    (α : ℝ) (c : Fourier.HaarDetailIdx L → ℝ) : ℝ :=
  waveletObservable1D L μ σ α renyiTwoObservable c

lemma renyiTwoWaveletObservable1D_def (L : ℕ) (μ σ : Fourier.HaarDetailIdx L → ℝ)
    (α : ℝ) (c : Fourier.HaarDetailIdx L → ℝ) :
    renyiTwoWaveletObservable1D L μ σ α c = waveletObservable1D L μ σ α renyiTwoObservable c := rfl

@[simp]
theorem renyiTwoWaveletObservable1D_simplexToNormWavelet1D (L : ℕ)
    {μ σ : Fourier.HaarDetailIdx L → ℝ} {α : ℝ} (hα : α ≠ 0) (hσ : ∀ idx, σ idx ≠ 0)
    (π : Convexity.openSimplex (Fin (2 ^ L))) :
    renyiTwoWaveletObservable1D L μ σ α (simplexToNormWavelet1D L μ σ α π) =
      renyiTwoObservable π :=
  waveletObservable1D_simplexToNormWavelet1D L hα hσ renyiTwoObservable π

/-- 2D Shannon entropy observable pushed forward to normalized wavelet coordinates. -/
noncomputable def shannonWaveletObservable2D (k : ℕ) (μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ)
    (α : ℝ) (c : Fourier.HaarDetailIdx (2 * k) → ℝ) : ℝ :=
  waveletObservable2D k μ σ α shannonObservable c

lemma shannonWaveletObservable2D_def (k : ℕ) (μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ)
    (α : ℝ) (c : Fourier.HaarDetailIdx (2 * k) → ℝ) :
    shannonWaveletObservable2D k μ σ α c = waveletObservable2D k μ σ α shannonObservable c := rfl

@[simp]
theorem shannonWaveletObservable2D_simplexToNormWavelet2D (k : ℕ)
    {μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ} {α : ℝ} (hα : α ≠ 0) (hσ : ∀ idx, σ idx ≠ 0)
    (π : Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))) :
    shannonWaveletObservable2D k μ σ α (simplexToNormWavelet2D k μ σ α π) =
      shannonObservable π :=
  waveletObservable2D_simplexToNormWavelet2D k hα hσ shannonObservable π

/-- 2D 2-Rényi entropy observable pushed forward to normalized wavelet coordinates. -/
noncomputable def renyiTwoWaveletObservable2D (k : ℕ) (μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ)
    (α : ℝ) (c : Fourier.HaarDetailIdx (2 * k) → ℝ) : ℝ :=
  waveletObservable2D k μ σ α renyiTwoObservable c

lemma renyiTwoWaveletObservable2D_def (k : ℕ) (μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ)
    (α : ℝ) (c : Fourier.HaarDetailIdx (2 * k) → ℝ) :
    renyiTwoWaveletObservable2D k μ σ α c = waveletObservable2D k μ σ α renyiTwoObservable c := rfl

@[simp]
theorem renyiTwoWaveletObservable2D_simplexToNormWavelet2D (k : ℕ)
    {μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ} {α : ℝ} (hα : α ≠ 0) (hσ : ∀ idx, σ idx ≠ 0)
    (π : Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k))) :
    renyiTwoWaveletObservable2D k μ σ α (simplexToNormWavelet2D k μ σ α π) =
      renyiTwoObservable π :=
  waveletObservable2D_simplexToNormWavelet2D k hα hσ renyiTwoObservable π

/-- Continuity of `shannonWaveletObservable1D`. -/
theorem continuous_shannonWaveletObservable1D (L : ℕ) (μ σ : Fourier.HaarDetailIdx L → ℝ)
    (α : ℝ) : Continuous (shannonWaveletObservable1D L μ σ α) :=
  continuous_waveletObservable1D L μ σ α continuous_shannonObservable

/-- Continuity of `renyiTwoWaveletObservable1D`. -/
theorem continuous_renyiTwoWaveletObservable1D (L : ℕ) (μ σ : Fourier.HaarDetailIdx L → ℝ)
    (α : ℝ) : Continuous (renyiTwoWaveletObservable1D L μ σ α) :=
  continuous_waveletObservable1D L μ σ α continuous_renyiTwoObservable

/-- Continuity of `shannonWaveletObservable2D`. -/
theorem continuous_shannonWaveletObservable2D (k : ℕ) (μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ)
    (α : ℝ) : Continuous (shannonWaveletObservable2D k μ σ α) :=
  continuous_waveletObservable2D k μ σ α continuous_shannonObservable

/-- Continuity of `renyiTwoWaveletObservable2D`. -/
theorem continuous_renyiTwoWaveletObservable2D (k : ℕ) (μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ)
    (α : ℝ) : Continuous (renyiTwoWaveletObservable2D k μ σ α) :=
  continuous_waveletObservable2D k μ σ α continuous_renyiTwoObservable

/-- Exact empirical expectation of `waveletObservable1D` under
`empiricalNormWavelet1D`. -/
theorem integral_empiricalNormWavelet1D_waveletObservable1D (L : ℕ) {B : ℕ} [NeZero B]
    {μ σ : Fourier.HaarDetailIdx L → ℝ} {α : ℝ} (hα : α ≠ 0) (hσ : ∀ idx, σ idx ≠ 0)
    (samples : Fin B → Convexity.openSimplex (Fin (2 ^ L)))
    {M : Convexity.openSimplex (Fin (2 ^ L)) → ℝ} (hM : Continuous M) :
    ∫ c, waveletObservable1D L μ σ α M c
        ∂(empiricalNormWavelet1D L μ σ α samples : Measure (Fourier.HaarDetailIdx L → ℝ)) =
      (B : ℝ)⁻¹ * ∑ b : Fin B, M (samples b) :=
  integral_empiricalNormWavelet1D L hα hσ samples
    (continuous_waveletObservable1D L μ σ α hM).stronglyMeasurable

/-- Exact empirical expectation of `waveletObservable2D` under
`empiricalNormWavelet2D`. -/
theorem integral_empiricalNormWavelet2D_waveletObservable2D (k : ℕ) {B : ℕ} [NeZero B]
    {μ σ : Fourier.HaarDetailIdx (2 * k) → ℝ} {α : ℝ} (hα : α ≠ 0) (hσ : ∀ idx, σ idx ≠ 0)
    (samples : Fin B → Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k)))
    {M : Convexity.openSimplex (Fin (2 ^ k) × Fin (2 ^ k)) → ℝ} (hM : Continuous M) :
    ∫ c, waveletObservable2D k μ σ α M c
        ∂(empiricalNormWavelet2D k μ σ α samples : Measure (Fourier.HaarDetailIdx (2 * k) → ℝ)) =
      (B : ℝ)⁻¹ * ∑ b : Fin B, M (samples b) :=
  integral_empiricalNormWavelet2D k hα hσ samples
    (continuous_waveletObservable2D k μ σ α hM).stronglyMeasurable

/-- Empirical expectation error bound between an FHT-W observable surrogate `G_M` and the true
sample average of `M` when `fhtwEvalFun G_M` approximates `waveletObservable1D L μ σ α M` within
`ε` on the transformed sample points. -/
theorem abs_integral_empiricalNormWavelet1D_sub_le (L : ℕ) {B : ℕ} [NeZero B]
    (μ σ : Fourier.HaarDetailIdx L → ℝ) (α : ℝ) {ε : ℝ}
    (samples : Fin B → Convexity.openSimplex (Fin (2 ^ L)))
    (M : Convexity.openSimplex (Fin (2 ^ L)) → ℝ)
    {r : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ} (G_M : FHTWTensor L r q)
    (herr : ∀ b : Fin B,
      |fhtwEvalFun G_M (simplexToNormWavelet1D L μ σ α (samples b)) - M (samples b)| ≤ ε) :
    |∫ c, fhtwEvalFun G_M c
        ∂(empiricalNormWavelet1D L μ σ α samples : Measure (Fourier.HaarDetailIdx L → ℝ)) -
      (B : ℝ)⁻¹ * ∑ b : Fin B, M (samples b)| ≤ ε := by
  have hint :
      ∫ c, fhtwEvalFun G_M c
          ∂(empiricalNormWavelet1D L μ σ α samples : Measure (Fourier.HaarDetailIdx L → ℝ)) =
        (B : ℝ)⁻¹ * ∑ b : Fin B, fhtwEvalFun G_M (simplexToNormWavelet1D L μ σ α (samples b)) := by
    rw [empiricalNormWavelet1D_eq_empiricalMeasure]
    simpa only [Function.comp_apply, Fintype.card_fin, smul_eq_mul] using
      TauCeti.Probability.integral_empiricalMeasureOfFintype
        (x := simplexToNormWavelet1D L μ σ α ∘ samples)
        (continuous_fhtwEvalFun G_M).stronglyMeasurable
  rw [hint, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, Nat.abs_cast]
  have hB : (0 : ℝ) < B := Nat.cast_pos.mpr (NeZero.pos B)
  have hsum : |∑ b : Fin B,
      (fhtwEvalFun G_M (simplexToNormWavelet1D L μ σ α (samples b)) - M (samples b))| ≤
      (B : ℝ) * ε := by
    calc |∑ b : Fin B,
          (fhtwEvalFun G_M (simplexToNormWavelet1D L μ σ α (samples b)) - M (samples b))|
        ≤ ∑ b : Fin B,
          |fhtwEvalFun G_M (simplexToNormWavelet1D L μ σ α (samples b)) - M (samples b)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : Fin B, ε := Finset.sum_le_sum fun b _ ↦ herr b
      _ = (B : ℝ) * ε := by simp
  calc (B : ℝ)⁻¹ * |∑ b : Fin B,
        (fhtwEvalFun G_M (simplexToNormWavelet1D L μ σ α (samples b)) - M (samples b))|
      ≤ (B : ℝ)⁻¹ * ((B : ℝ) * ε) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hB.le)
    _ = ε := inv_mul_cancel_left₀ hB.ne' ε

end WaveletObservables

/-! ### 4. Point-Query Interpolation & Algorithm 1 Exact Recovery on FHT-W -/

section FHTWInterpolation

/-- Rank-1 point-evaluation sketch tensor `S_{v → k}(β, ·)` on `fhtwTreeGraph L`
using `fhtwLegendreBasis q`. -/
noncomputable def fhtwPointSketch (L q : ℕ) (v k : FHTWVertex L) {ι : Type*}
    (w : ι → ((u : TreeTensorNetwork.sideExt (fhtwTreeGraph L) (fhtwExtFinset L) v k) → ℝ))
    (β : ι)
    (i_sub : (u : TreeTensorNetwork.sideExt (fhtwTreeGraph L) (fhtwExtFinset L) v k) →
      Fin (q + 1)) : ℝ :=
  TreeTensorNetwork.pointSketchTensor (T := fhtwTreeGraph L) (n := fun _ ↦ q + 1)
    (fun _ ↦ fhtwLegendreBasis q) v k w β i_sub

lemma fhtwPointSketch_def (L q : ℕ) (v k : FHTWVertex L) {ι : Type*}
    (w : ι → ((u : TreeTensorNetwork.sideExt (fhtwTreeGraph L) (fhtwExtFinset L) v k) → ℝ))
    (β : ι)
    (i_sub : (u : TreeTensorNetwork.sideExt (fhtwTreeGraph L) (fhtwExtFinset L) v k) →
      Fin (q + 1)) :
    fhtwPointSketch L q v k w β i_sub =
      TreeTensorNetwork.pointSketchTensor (T := fhtwTreeGraph L) (n := fun _ ↦ q + 1)
        (fun _ ↦ fhtwLegendreBasis q) v k w β i_sub := rfl

/-- Univariate node sketch matrix `S_k(μ, i_k) = ψ_{i_k}(w_k^μ)` at an external FHT-W vertex
`k : fhtwExtFinset L`. -/
noncomputable def fhtwNodeSketch (L q : ℕ) (k : fhtwExtFinset L) {μType : Type*}
    (w_k : μType → ℝ) : Matrix μType (Fin (q + 1)) ℝ :=
  TreeTensorNetwork.nodeSketchMatrix (Vext := fhtwExtFinset L) (n := fun _ ↦ q + 1)
    (fun _ ↦ fhtwLegendreBasis q) k w_k

lemma fhtwNodeSketch_def (L q : ℕ) (k : fhtwExtFinset L) {μType : Type*} (w_k : μType → ℝ) :
    fhtwNodeSketch L q k w_k =
      TreeTensorNetwork.nodeSketchMatrix (Vext := fhtwExtFinset L) (n := fun _ ↦ q + 1)
        (fun _ ↦ fhtwLegendreBasis q) k w_k := rfl

@[simp, grind =]
lemma fhtwNodeSketch_apply (L q : ℕ) (k : fhtwExtFinset L) {μType : Type*} (w_k : μType → ℝ)
    (μ : μType) (i_k : Fin (q + 1)) :
    fhtwNodeSketch L q k w_k μ i_k = fhtwLegendreBasis q i_k (w_k μ) := rfl

/-- Any `q + 1` distinct interpolation nodes `w_k : Fin (q + 1) → ℝ` make the univariate Legendre
node sketch matrix `fhtwNodeSketch L q k w_k` full column rank (`mulVec` injective).
-/
theorem mulVec_injective_fhtwNodeSketch (L q : ℕ) (k : fhtwExtFinset L)
    (w_k : Fin (q + 1) → ℝ) (hw : Function.Injective w_k) :
    Function.Injective (fhtwNodeSketch L q k w_k).mulVec := by
  intro c₁ c₂ hc
  have hdiff : (fhtwNodeSketch L q k w_k).mulVec (c₁ - c₂) = 0 := by
    rw [Matrix.mulVec_sub, hc, sub_self]
  let c : Fin (q + 1) → ℝ := c₁ - c₂
  let P : ℝ[X] := ∑ i : Fin (q + 1),
    Polynomial.C (c i * Real.sqrt (2 * (i.1 : ℝ) + 1)) *
      (PaperLib.Polynomial.legendre i.1).map (algebraMap ℚ ℝ)
  have hPeval : ∀ x : ℝ, P.eval x = ∑ i : Fin (q + 1), c i * fhtwLegendreBasis q i x := by
    intro x
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_C_mul,
      Polynomial.eval_map_algebraMap, fhtwLegendreBasis_def,
      Polynomial.probLegendreFun_symm_eq 1 _ x, div_one]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hroot : ∀ μ : Fin (q + 1), P.eval (w_k μ) = 0 := fun μ ↦ by
    rw [hPeval]
    have hμ := congr_fun hdiff μ
    simpa only [Matrix.mulVec, dotProduct, fhtwNodeSketch_apply, Pi.zero_apply,
      mul_comm] using hμ
  have hP0 : P = 0 := by
    by_contra hne
    have hsub : Finset.univ.image w_k ⊆ P.roots.toFinset := by
      intro x hx
      obtain ⟨μ, -, rfl⟩ := Finset.mem_image.mp hx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hroot μ))
    have hcard_le : (Finset.univ.image w_k).card ≤ P.natDegree :=
      (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
    rw [Finset.card_image_of_injective _ hw, Finset.card_univ, Fintype.card_fin] at hcard_le
    have hdeg_le : P.natDegree ≤ q := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le q, fun i _ ↦ ?_⟩
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((PaperLib.Polynomial.natDegree_map_legendre (R := ℝ) i.1).le.trans
          (Nat.lt_succ_iff.mp i.2))
    omega
  have hc0 : c = 0 := by
    ext j
    have hint0 : ∫ x, (∑ i : Fin (q + 1), c i * fhtwLegendreBasis q i x) *
        fhtwLegendreBasis q j x ∂fhtwRefMeasure = 0 := by
      have hzero : (fun x ↦ (∑ i : Fin (q + 1), c i * fhtwLegendreBasis q i x) *
          fhtwLegendreBasis q j x) = fun _ ↦ 0 := by
        ext x
        rw [← hPeval x, hP0, Polynomial.eval_zero, zero_mul]
      rw [hzero, integral_zero]
    have hsum_int :
        (∫ x, (∑ i : Fin (q + 1), c i * fhtwLegendreBasis q i x) *
          fhtwLegendreBasis q j x ∂fhtwRefMeasure) = c j := by
      have hexp : (fun x ↦ (∑ i : Fin (q + 1), c i * fhtwLegendreBasis q i x) *
          fhtwLegendreBasis q j x) = fun x ↦
          ∑ i : Fin (q + 1), c i * (fhtwLegendreBasis q i x * fhtwLegendreBasis q j x) := by
        ext x
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hexp, integral_finsetSum _ fun i _ ↦
        (integrable_fhtwLegendreBasis_mul q i j).const_mul (c i)]
      simp_rw [integral_const_mul, integral_fhtwLegendreBasis_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    rw [hsum_int] at hint0
    exact hint0
  exact sub_eq_zero.mp hc0

/-- **Core-determining equation** at an external FHT-W vertex `k : fhtwExtFinset L` (`1 ≤ L`). -/
theorem fhtw_core_determining_ext {L : ℕ} (hL : 1 ≤ L)
    {r : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ} (G : FHTWTensor L r q)
    (k : fhtwExtFinset L) (i : (u : fhtwExtFinset L) → Fin (q + 1)) :
    G.eval i =
      ∑ α_k : (v : (fhtwTreeGraph L).neighborSet k.1) → Fin (r ⟨s(k.1, v.1), v.2⟩),
        G.extCore k (i k) α_k *
          ∏ v : (fhtwTreeGraph L).neighborSet k.1,
            G.subtreeEval v.1 k.1
              (((fhtwTreeGraph L).mem_neighborSet k.1 v.1).mp v.2).symm
              (TreeTensorNetwork.adjEdgeCast r v.2 (α_k v))
              (TreeTensorNetwork.restrictSide (T := fhtwTreeGraph L)
                (Vext := fhtwExtFinset L) v.1 k.1 i) :=
  G.eval_eq_sum_extCore_prod_subtreeEval (isTree_fhtwTreeGraph hL) k i

/-- **Core-determining equation** at an internal FHT-W vertex
`k : {w : FHTWVertex L // w ∉ fhtwExtFinset L}` (`1 ≤ L`). -/
theorem fhtw_core_determining_int {L : ℕ} (hL : 1 ≤ L)
    {r : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ} (G : FHTWTensor L r q)
    (k : {w : FHTWVertex L // w ∉ fhtwExtFinset L})
    (i : (u : fhtwExtFinset L) → Fin (q + 1)) :
    G.eval i =
      ∑ α_k : (v : (fhtwTreeGraph L).neighborSet k.1) → Fin (r ⟨s(k.1, v.1), v.2⟩),
        G.intCore k α_k *
          ∏ v : (fhtwTreeGraph L).neighborSet k.1,
            G.subtreeEval v.1 k.1
              (((fhtwTreeGraph L).mem_neighborSet k.1 v.1).mp v.2).symm
              (TreeTensorNetwork.adjEdgeCast r v.2 (α_k v))
              (TreeTensorNetwork.restrictSide (T := fhtwTreeGraph L)
                (Vext := fhtwExtFinset L) v.1 k.1 i) :=
  G.eval_eq_sum_intCore_prod_subtreeEval (isTree_fhtwTreeGraph hL) k i

/-- **Sketched linear equation** for `G.extCore k i_k` at an external FHT-W vertex `k` (`1 ≤ L`).
-/
theorem fhtw_sketched_linear_eq_ext {L : ℕ} (hL : 1 ≤ L)
    {r : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ} (G : FHTWTensor L r q)
    (k : fhtwExtFinset L) {ι : (fhtwTreeGraph L).neighborSet k.1 → Type*}
    (S : (v : (fhtwTreeGraph L).neighborSet k.1) → ι v →
      ((u : TreeTensorNetwork.sideExt (fhtwTreeGraph L) (fhtwExtFinset L) v.1 k.1) →
        Fin (q + 1)) → ℝ)
    (i_k : Fin (q + 1)) :
    G.sketchedExtRHS (isTree_fhtwTreeGraph hL) k S i_k =
      Matrix.multilinearContract (fun v : (fhtwTreeGraph L).neighborSet k.1 ↦
        TreeTensorNetwork.castEdgeCols v.2
          (G.sketchedFactor (((fhtwTreeGraph L).mem_neighborSet k.1 v.1).mp v.2).symm (S v)))
        (G.extCore k i_k) :=
  G.sketchedExtRHS_eq_multilinearContract (isTree_fhtwTreeGraph hL) k S i_k

/-- **Sketched linear equation** for `G.intCore k` at an internal FHT-W vertex `k` (`1 ≤ L`). -/
theorem fhtw_sketched_linear_eq_int {L : ℕ} (hL : 1 ≤ L)
    {r : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ} (G : FHTWTensor L r q)
    (k : {w : FHTWVertex L // w ∉ fhtwExtFinset L})
    {ι : (fhtwTreeGraph L).neighborSet k.1 → Type*}
    (S : (v : (fhtwTreeGraph L).neighborSet k.1) → ι v →
      ((u : TreeTensorNetwork.sideExt (fhtwTreeGraph L) (fhtwExtFinset L) v.1 k.1) →
        Fin (q + 1)) → ℝ) :
    G.sketchedIntRHS (isTree_fhtwTreeGraph hL) k S =
      Matrix.multilinearContract (fun v : (fhtwTreeGraph L).neighborSet k.1 ↦
        TreeTensorNetwork.castEdgeCols v.2
          (G.sketchedFactor (((fhtwTreeGraph L).mem_neighborSet k.1 v.1).mp v.2).symm (S v)))
        (G.intCore k) :=
  G.sketchedIntRHS_eq_multilinearContract (isTree_fhtwTreeGraph hL) k S

/-- **Point-query equation for external `B_k`**: `S_k *ᵥ B_k(·, β)` equals direct evaluation of
`G` at the spliced sample point (`1 ≤ L`). -/
theorem fhtwNodeSketch_mulVec_sketchedExtRHS {L : ℕ} (hL : 1 ≤ L)
    {r : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ} (G : FHTWTensor L r q)
    (k : fhtwExtFinset L) {μType : Type*} (w_k : μType → ℝ)
    {ι : (fhtwTreeGraph L).neighborSet k.1 → Type*}
    (w_nbr : (v : (fhtwTreeGraph L).neighborSet k.1) → ι v →
      ((u : TreeTensorNetwork.sideExt (fhtwTreeGraph L) (fhtwExtFinset L) v.1 k.1) → ℝ))
    (β : (v : (fhtwTreeGraph L).neighborSet k.1) → ι v) (μ : μType) :
    (fhtwNodeSketch L q k w_k *ᵥ
      fun i_k ↦ G.sketchedExtRHS (isTree_fhtwTreeGraph hL) k
        (fun v ↦ fhtwPointSketch L q v.1 k.1 (w_nbr v)) i_k β) μ =
      G.evalFun (fun _ ↦ fhtwLegendreBasis q)
        (TreeTensorNetwork.spliceStarExt (isTree_fhtwTreeGraph hL) k (w_k μ)
          (fun v ↦ w_nbr v (β v))) :=
  G.nodeSketchMatrix_mulVec_sketchedExtRHS (isTree_fhtwTreeGraph hL)
    (fun _ ↦ fhtwLegendreBasis q) k w_k w_nbr β μ

/-- **Pseudoinverse formula for external `B_k`**: `B_k(·, β) = S_k† *ᵥ M(w_{v_1→k}^{β_1}, ...,
w_k^·)` whenever `S_k` has full column rank (`1 ≤ L`). -/
theorem fhtw_sketchedExtRHS_eq_pinv_mulVec {L : ℕ} (hL : 1 ≤ L)
    {r : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ} (G : FHTWTensor L r q)
    (k : fhtwExtFinset L) {μType : Type*} [Fintype μType] (w_k : μType → ℝ)
    (hinj : Function.Injective (fhtwNodeSketch L q k w_k).mulVec)
    {ι : (fhtwTreeGraph L).neighborSet k.1 → Type*}
    (w_nbr : (v : (fhtwTreeGraph L).neighborSet k.1) → ι v →
      ((u : TreeTensorNetwork.sideExt (fhtwTreeGraph L) (fhtwExtFinset L) v.1 k.1) → ℝ))
    (β : (v : (fhtwTreeGraph L).neighborSet k.1) → ι v) :
    (fun i_k ↦ G.sketchedExtRHS (isTree_fhtwTreeGraph hL) k
      (fun v ↦ fhtwPointSketch L q v.1 k.1 (w_nbr v)) i_k β) =
      (fhtwNodeSketch L q k w_k).pinv *ᵥ
        (fun μ ↦ G.evalFun (fun _ ↦ fhtwLegendreBasis q)
          (TreeTensorNetwork.spliceStarExt (isTree_fhtwTreeGraph hL) k (w_k μ)
            (fun v ↦ w_nbr v (β v)))) :=
  G.sketchedExtRHS_eq_pinv_mulVec (isTree_fhtwTreeGraph hL)
    (fun _ ↦ fhtwLegendreBasis q) k w_k hinj w_nbr β

/-- **Unique Euclidean least-squares characterization of external `B_k`** (`1 ≤ L`). -/
theorem fhtw_isLeastSquaresSol_sketchedExtRHS_iff {L : ℕ} (hL : 1 ≤ L)
    {r : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ} (G : FHTWTensor L r q)
    (k : fhtwExtFinset L) {μType : Type*} [Fintype μType] (w_k : μType → ℝ)
    (hinj : Function.Injective (fhtwNodeSketch L q k w_k).mulVec)
    {ι : (fhtwTreeGraph L).neighborSet k.1 → Type*}
    (w_nbr : (v : (fhtwTreeGraph L).neighborSet k.1) → ι v →
      ((u : TreeTensorNetwork.sideExt (fhtwTreeGraph L) (fhtwExtFinset L) v.1 k.1) → ℝ))
    (β : (v : (fhtwTreeGraph L).neighborSet k.1) → ι v) (y : EuclideanSpace ℝ (Fin (q + 1))) :
    (fhtwNodeSketch L q k w_k).IsLeastSquaresSol
        (WithLp.toLp 2 fun μ ↦ G.evalFun (fun _ ↦ fhtwLegendreBasis q)
          (TreeTensorNetwork.spliceStarExt (isTree_fhtwTreeGraph hL) k (w_k μ)
            (fun v ↦ w_nbr v (β v))))
        y ↔
      y = WithLp.toLp 2 ((fhtwNodeSketch L q k w_k).pinv *ᵥ
        fun μ ↦ G.evalFun (fun _ ↦ fhtwLegendreBasis q)
          (TreeTensorNetwork.spliceStarExt (isTree_fhtwTreeGraph hL) k (w_k μ)
            (fun v ↦ w_nbr v (β v)))) :=
  G.isLeastSquaresSol_sketchedExtRHS_iff (isTree_fhtwTreeGraph hL)
    (fun _ ↦ fhtwLegendreBasis q) k w_k hinj w_nbr β y

/-- **Direct point-query formula for internal `B_k`**: at an internal vertex `k ∉ fhtwExtFinset L`,
`B_k(β)` equals a single function evaluation at the spliced branch point (`1 ≤ L`). -/
theorem fhtw_sketchedIntRHS_pointSketch {L : ℕ} (hL : 1 ≤ L)
    {r : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ} (G : FHTWTensor L r q)
    (k : {w : FHTWVertex L // w ∉ fhtwExtFinset L})
    {ι : (fhtwTreeGraph L).neighborSet k.1 → Type*}
    (w_nbr : (v : (fhtwTreeGraph L).neighborSet k.1) → ι v →
      ((u : TreeTensorNetwork.sideExt (fhtwTreeGraph L) (fhtwExtFinset L) v.1 k.1) → ℝ))
    (β : (v : (fhtwTreeGraph L).neighborSet k.1) → ι v) :
    G.sketchedIntRHS (isTree_fhtwTreeGraph hL) k
        (fun v ↦ fhtwPointSketch L q v.1 k.1 (w_nbr v)) β =
      G.evalFun (fun _ ↦ fhtwLegendreBasis q)
        (TreeTensorNetwork.spliceStarInt (isTree_fhtwTreeGraph hL) k
          (fun v ↦ w_nbr v (β v))) :=
  G.sketchedIntRHS_pointSketch (isTree_fhtwTreeGraph hL)
    (fun _ ↦ fhtwLegendreBasis q) k w_nbr β

/-- **Direct point-query formula for `Z_{(k, v)}`**: `Z_{(k, v)}(β, γ)` equals a single function
evaluation at the edge-cut spliced point `(w_{k→v}^β, w_{v→k}^γ)` (`1 ≤ L`). -/
theorem fhtw_sketchedEdgeMatrix_pointSketch {L : ℕ} (hL : 1 ≤ L)
    {r : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ} (G : FHTWTensor L r q)
    {k v : FHTWVertex L} (hkv : (fhtwTreeGraph L).Adj k v) {ι₁ ι₂ : Type*}
    (w_kv : ι₁ → ((u : TreeTensorNetwork.sideExt (fhtwTreeGraph L) (fhtwExtFinset L) k v) → ℝ))
    (w_vk : ι₂ → ((u : TreeTensorNetwork.sideExt (fhtwTreeGraph L) (fhtwExtFinset L) v k) → ℝ))
    (β : ι₁) (γ : ι₂) :
    G.sketchedEdgeMatrix (isTree_fhtwTreeGraph hL) hkv
        (fhtwPointSketch L q k v w_kv) (fhtwPointSketch L q v k w_vk) β γ =
      G.evalFun (fun _ ↦ fhtwLegendreBasis q)
        (TreeTensorNetwork.spliceSide (isTree_fhtwTreeGraph hL) hkv (w_kv β) (w_vk γ)) :=
  G.sketchedEdgeMatrix_pointSketch (isTree_fhtwTreeGraph hL)
    (fun _ ↦ fhtwLegendreBasis q) hkv w_kv w_vk β γ

/-- Rank bound `rank(Z_{(k, v)}) ≤ r ⟨s(k, v), hkv⟩` for every sketched FHT-W edge matrix. -/
theorem rank_fhtw_sketchedEdgeMatrix_le {L : ℕ} (hL : 1 ≤ L)
    {r : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ} (G : FHTWTensor L r q)
    {k v : FHTWVertex L} (hkv : (fhtwTreeGraph L).Adj k v) {ι₁ ι₂ : Type*} [Fintype ι₂]
    (w_kv : ι₁ → ((u : TreeTensorNetwork.sideExt (fhtwTreeGraph L) (fhtwExtFinset L) k v) → ℝ))
    (w_vk : ι₂ → ((u : TreeTensorNetwork.sideExt (fhtwTreeGraph L) (fhtwExtFinset L) v k) → ℝ)) :
    (G.sketchedEdgeMatrix (isTree_fhtwTreeGraph hL) hkv
      (fhtwPointSketch L q k v w_kv) (fhtwPointSketch L q v k w_vk)).rank ≤ r ⟨s(k, v), hkv⟩ :=
  G.rank_sketchedEdgeMatrix_le (isTree_fhtwTreeGraph hL) hkv
    (fhtwPointSketch L q k v w_kv) (fhtwPointSketch L q v k w_vk)

/-- **End-to-end exact recovery theorem for FHT-W**: given informative point-evaluation
sketches on `fhtwTreeGraph L` (`1 ≤ L`) and gauge-consistent rank-`r` factorizations
`U` of the queried edge matrices `Z_{(u, v)}`, solving the local overdetermined linear systems
`(⨂ A_{v_j → k}) G_k = B_k` uniquely determines every tensor core and recovers both
`fhtwCoeffTensor G` and `fhtwEvalFun G` identically. -/
theorem existsUnique_fhtw_exactRecovery {L : ℕ} (hL : 1 ≤ L)
    {r : (fhtwTreeGraph L).edgeSet → ℕ} {q : ℕ} (G : FHTWTensor L r q)
    {ι : ∀ ⦃u v : FHTWVertex L⦄, (fhtwTreeGraph L).Adj u v → Type*}
    [∀ ⦃u v : FHTWVertex L⦄ (h : (fhtwTreeGraph L).Adj u v), Finite (ι h)]
    (w : ∀ ⦃u v : FHTWVertex L⦄ (h : (fhtwTreeGraph L).Adj u v),
      ι h → ((x : TreeTensorNetwork.sideExt (fhtwTreeGraph L) (fhtwExtFinset L) u v) → ℝ))
    (hA_inj : ∀ ⦃u v : FHTWVertex L⦄ (h : (fhtwTreeGraph L).Adj u v),
      Function.Injective (G.sketchedFactor h
        (fhtwPointSketch L q u v (w h))).mulVec)
    (U : ∀ ⦃u v : FHTWVertex L⦄ (h : (fhtwTreeGraph L).Adj u v),
      Matrix (ι h) (Fin (r ⟨s(u, v), h⟩)) ℝ)
    (hZ : ∀ ⦃u v : FHTWVertex L⦄ (h : (fhtwTreeGraph L).Adj u v),
      G.sketchedEdgeMatrix (isTree_fhtwTreeGraph hL) h
          (fhtwPointSketch L q u v (w h)) (fhtwPointSketch L q v u (w h.symm)) =
        U h * (TreeTensorNetwork.castEdgeCols h (U h.symm))ᵀ) :
    ∃ Gtilde : FHTWTensor L r q,
      (∀ (k : fhtwExtFinset L) (i_k : Fin (q + 1)),
        Matrix.multilinearContract (fun v : (fhtwTreeGraph L).neighborSet k.1 ↦
            TreeTensorNetwork.castEdgeCols v.2
              (U (((fhtwTreeGraph L).mem_neighborSet k.1 v.1).mp v.2).symm))
            (Gtilde.extCore k i_k) =
          G.sketchedExtRHS (isTree_fhtwTreeGraph hL) k
            (fun v ↦ fhtwPointSketch L q v.1 k.1
              (w (((fhtwTreeGraph L).mem_neighborSet k.1 v.1).mp v.2).symm)) i_k ∧
        ∀ core_k, Matrix.multilinearContract (fun v : (fhtwTreeGraph L).neighborSet k.1 ↦
            TreeTensorNetwork.castEdgeCols v.2
              (U (((fhtwTreeGraph L).mem_neighborSet k.1 v.1).mp v.2).symm)) core_k =
            G.sketchedExtRHS (isTree_fhtwTreeGraph hL) k
              (fun v ↦ fhtwPointSketch L q v.1 k.1
                (w (((fhtwTreeGraph L).mem_neighborSet k.1 v.1).mp v.2).symm)) i_k →
            core_k = Gtilde.extCore k i_k) ∧
      (∀ (k : {w₀ : FHTWVertex L // w₀ ∉ fhtwExtFinset L}),
        Matrix.multilinearContract (fun v : (fhtwTreeGraph L).neighborSet k.1 ↦
            TreeTensorNetwork.castEdgeCols v.2
              (U (((fhtwTreeGraph L).mem_neighborSet k.1 v.1).mp v.2).symm))
            (Gtilde.intCore k) =
          G.sketchedIntRHS (isTree_fhtwTreeGraph hL) k
            (fun v ↦ fhtwPointSketch L q v.1 k.1
              (w (((fhtwTreeGraph L).mem_neighborSet k.1 v.1).mp v.2).symm)) ∧
        ∀ core_k, Matrix.multilinearContract (fun v : (fhtwTreeGraph L).neighborSet k.1 ↦
            TreeTensorNetwork.castEdgeCols v.2
              (U (((fhtwTreeGraph L).mem_neighborSet k.1 v.1).mp v.2).symm)) core_k =
            G.sketchedIntRHS (isTree_fhtwTreeGraph hL) k
              (fun v ↦ fhtwPointSketch L q v.1 k.1
                (w (((fhtwTreeGraph L).mem_neighborSet k.1 v.1).mp v.2).symm)) →
            core_k = Gtilde.intCore k) ∧
      fhtwCoeffTensor Gtilde = fhtwCoeffTensor G ∧
      fhtwEvalFun Gtilde = fhtwEvalFun G := by
  obtain ⟨Gtilde, hext, hint, heval, hevalFun⟩ :=
    G.existsUnique_exactRecovery_of_sketchedEdgeMatrix (isTree_fhtwTreeGraph hL)
      (fun _ _ h ↦ fhtwPointSketch L q _ _ (w h)) hA_inj U hZ
  refine ⟨Gtilde, hext, hint, funext fun i ↦ ?_, funext fun c ↦ ?_⟩
  · rw [fhtwCoeffTensor_def, fhtwCoeffTensor_def, heval]
  · rw [fhtwEvalFun_def, fhtwEvalFun_def, hevalFun (fun _ ↦ fhtwLegendreBasis q)]

end FHTWInterpolation

/-! ### 5. `L = 6` (`d = 64`) FHT-W Tree Architecture & Concrete Nontrivial Witnesses -/

section ParametersAndWitnesses

/-- Architectural summary of the `L = 6` (`d = 64`) FHT-W dyadic tree graph: `fhtwTreeGraph 6`
is a tree with `63 = 2 ^ 6 - 1` external wavelet nodes, `31 = 2 ^ 5 - 1` degree-`3` internal
nodes, and `93 = 3 * (2 ^ 5 - 1)` edges. -/
theorem fhtwTreeGraph_six_architecture :
    (fhtwTreeGraph 6).IsTree ∧
      (fhtwExtFinset 6).card = 63 ∧
      (fhtwIntFinset 6).card = 31 ∧
      (fhtwTreeGraph 6).edgeFinset.card = 93 ∧
      ∀ w : Fourier.HaarDetailIdx 5, (fhtwTreeGraph 6).degree (Sum.inr w) = 3 := by
  refine ⟨isTree_fhtwTreeGraph (by decide), ?_, ?_, ?_,
    fun w ↦ degree_fhtwTreeGraph_inr 6 w⟩
  · rw [card_fhtwExtFinset]; decide
  · rw [card_fhtwIntFinset]; decide
  · rw [card_edgeFinset_fhtwTreeGraph]; decide

/-- Every external vertex of `fhtwTreeGraph 2` is adjacent to the unique internal root
node `(0, 0)`. -/
lemma adj_ext_inr_zero_L2 (k : fhtwExtFinset 2) :
    (fhtwTreeGraph 2).Adj k.1 (Sum.inr ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩) := by
  rcases k with ⟨x, hk⟩
  cases x with
  | inl v =>
    rcases v with ⟨⟨l, hl⟩, ⟨m, hm⟩⟩
    rw [fhtwTreeGraph_adj_inl_inr, fhtwInc_def]
    have hl01 : l = 0 ∨ l = 1 := by omega
    rcases hl01 with rfl | rfl
    · have hm0 : m = 0 := by norm_num at hm; omega
      subst hm0
      exact Or.inl rfl
    · have hm01 : m = 0 ∨ m = 1 := by norm_num at hm; omega
      rcases hm01 with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  | inr w =>
    exact False.elim (by
      obtain ⟨v, hv⟩ := mem_fhtwExtFinset.mp hk
      exact Sum.inl_ne_inr hv.symm)

/-- Nontrivial bond-rank-2, degree-1 FHT-W tensor network on `fhtwTreeGraph 2`
(`3` external wavelet nodes and `1` degree-3 internal node), realizing `1 + ∏ v, √3 c_v`. -/
def witnessFHTWTensorL2 : FHTWTensor 2 (fun _ ↦ 2) 1 where
  extCore k i_k α :=
    if i_k.1 = 0 then
      if α ⟨Sum.inr ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩, adj_ext_inr_zero_L2 k⟩ = 0 then 1
      else 0
    else
      if α ⟨Sum.inr ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩, adj_ext_inr_zero_L2 k⟩ = 1 then 1
      else 0
  intCore _ α :=
    if (∀ nbr, α nbr = 0) ∨ (∀ nbr, α nbr = 1) then 1 else 0

private lemma witnessFHTWTensorL2_coeff_cases (i : Fourier.HaarDetailIdx 2 → Fin 2) :
    fhtwCoeffTensor witnessFHTWTensorL2 i =
      (if ∀ v, i v = 0 then 1 else 0) + (if ∀ v, i v = 1 then 1 else 0) := by
  let wInt : Fourier.HaarDetailIdx (2 - 1) := ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  let α₀ : (e : (fhtwTreeGraph 2).edgeSet) → Fin 2 := fun _ ↦ 0
  let α₁ : (e : (fhtwTreeGraph 2).edgeSet) → Fin 2 := fun _ ↦ 1
  have hne01 : α₀ ≠ α₁ := fun h ↦ by
    have he := congr_fun h ⟨s(Sum.inr wInt, Sum.inl (fhtwParentExt wInt)),
      (fhtwTreeGraph_adj_inr_inl 2 wInt _).mpr (Or.inl rfl)⟩
    exact absurd he (by decide)
  have hterm_other : ∀ α : (e : (fhtwTreeGraph 2).edgeSet) → Fin 2,
      α ≠ α₀ → α ≠ α₁ →
      (∏ k : fhtwExtFinset 2,
        witnessFHTWTensorL2.extCore k (fhtwCoordOfWavelet i k)
          (TreeTensorNetwork.restrictBond α k.1)) *
      (∏ k : {w : FHTWVertex 2 // w ∉ fhtwExtFinset 2},
        witnessFHTWTensorL2.intCore k (TreeTensorNetwork.restrictBond α k.1)) = 0 := by
    intro α h0 h1
    obtain ⟨e₀, he₀⟩ := Function.ne_iff.mp h0
    obtain ⟨e₁, he₁⟩ := Function.ne_iff.mp h1
    have hsurj : ∀ e : (fhtwTreeGraph 2).edgeSet,
        ∃ nbr : (fhtwTreeGraph 2).neighborSet (Sum.inr wInt),
          (⟨s(Sum.inr wInt, nbr.1), nbr.2⟩ : (fhtwTreeGraph 2).edgeSet) = e := by
      intro e
      obtain ⟨⟨w, j⟩, rfl⟩ := fhtwEdgeMap_surjective 2 e
      have hw : w = wInt := by
        rcases w with ⟨⟨l, hl⟩, ⟨m, hm⟩⟩
        have hl0 : l = 0 := by omega
        subst hl0
        have hm0 : m = 0 := by norm_num at hm; omega
        subst hm0
        rfl
      subst hw
      fin_cases j
      · exact ⟨⟨Sum.inl (fhtwParentExt wInt),
          (fhtwTreeGraph_adj_inr_inl 2 wInt _).mpr (Or.inl rfl)⟩, rfl⟩
      · exact ⟨⟨Sum.inl (fhtwLeftChildExt wInt),
          (fhtwTreeGraph_adj_inr_inl 2 wInt _).mpr (Or.inr (Or.inl rfl))⟩, rfl⟩
      · exact ⟨⟨Sum.inl (fhtwRightChildExt wInt),
          (fhtwTreeGraph_adj_inr_inl 2 wInt _).mpr (Or.inr (Or.inr rfl))⟩, rfl⟩
    obtain ⟨nbr₀, hnbr₀⟩ := hsurj e₀
    obtain ⟨nbr₁, hnbr₁⟩ := hsurj e₁
    let kInt : {w : FHTWVertex 2 // w ∉ fhtwExtFinset 2} :=
      ⟨Sum.inr wInt, fun h ↦ by
        obtain ⟨v, hv⟩ := mem_fhtwExtFinset.mp h
        exact Sum.inl_ne_inr hv.symm⟩
    have hint_zero :
        witnessFHTWTensorL2.intCore kInt (TreeTensorNetwork.restrictBond α kInt.1) = 0 := by
      dsimp only [witnessFHTWTensorL2, kInt]
      split_ifs with h
      · exfalso
        rcases h with hall0 | hall1
        · exact he₀ (by simpa only [TreeTensorNetwork.restrictBond_apply, hnbr₀] using hall0 nbr₀)
        · exact he₁ (by simpa only [TreeTensorNetwork.restrictBond_apply, hnbr₁] using hall1 nbr₁)
      · rfl
    rw [Finset.prod_eq_zero (Finset.mem_univ kInt) hint_zero, mul_zero]
  rw [fhtwCoeffTensor_def, TreeTensorNetwork.TreeTensor.eval_def,
    Finset.sum_eq_add α₀ α₁ hne01 (fun α _ h ↦ hterm_other α h.1 h.2)
      (fun h ↦ False.elim (h (Finset.mem_univ α₀)))
      (fun h ↦ False.elim (h (Finset.mem_univ α₁)))]
  have hint_const : ∀ (b : Fin 2),
      (∏ k : {w : FHTWVertex 2 // w ∉ fhtwExtFinset 2},
        witnessFHTWTensorL2.intCore k (TreeTensorNetwork.restrictBond (fun _ ↦ b) k.1)) = 1 :=
    fun b ↦ Finset.prod_eq_one fun k _ ↦ by
      fin_cases b
      · dsimp only [witnessFHTWTensorL2]
        split_ifs with h
        · rfl
        · exfalso; exact h (Or.inl fun _ ↦ rfl)
      · dsimp only [witnessFHTWTensorL2]
        split_ifs with h
        · rfl
        · exfalso; exact h (Or.inr fun _ ↦ rfl)
  have hext0 : (∏ k : fhtwExtFinset 2,
      witnessFHTWTensorL2.extCore k (fhtwCoordOfWavelet i k)
        (TreeTensorNetwork.restrictBond α₀ k.1)) = if ∀ v, i v = 0 then 1 else 0 := by
    have hterm : ∀ k : fhtwExtFinset 2,
        witnessFHTWTensorL2.extCore k (fhtwCoordOfWavelet i k)
          (TreeTensorNetwork.restrictBond α₀ k.1) =
        if (fhtwCoordOfWavelet i k).1 = 0 then 1 else 0 := fun k ↦ by
      dsimp only [witnessFHTWTensorL2, α₀, TreeTensorNetwork.restrictBond_apply]; simp
    simp_rw [hterm]
    split_ifs with hall
    · refine Finset.prod_eq_one fun k _ ↦ ?_
      split_ifs with hk
      · rfl
      · exfalso; exact hk (by simp [fhtwCoordOfWavelet_def, hall])
    · push Not at hall
      obtain ⟨v, hv⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ (fhtwExtEquiv 2 v)) ?_
      split_ifs with hk
      · exfalso; exact hv (Fin.ext (by simpa [fhtwCoordOfWavelet_def] using hk))
      · rfl
  have hext1 : (∏ k : fhtwExtFinset 2,
      witnessFHTWTensorL2.extCore k (fhtwCoordOfWavelet i k)
        (TreeTensorNetwork.restrictBond α₁ k.1)) = if ∀ v, i v = 1 then 1 else 0 := by
    have hterm : ∀ k : fhtwExtFinset 2,
        witnessFHTWTensorL2.extCore k (fhtwCoordOfWavelet i k)
          (TreeTensorNetwork.restrictBond α₁ k.1) =
        if (fhtwCoordOfWavelet i k).1 = 1 then 1 else 0 := fun k ↦ by
      dsimp only [witnessFHTWTensorL2, α₁, TreeTensorNetwork.restrictBond_apply]
      by_cases hi : (fhtwCoordOfWavelet i k).1 = 0
      · simp [hi]
      · have hi1 : (fhtwCoordOfWavelet i k).1 = 1 := by
          have hlt := (fhtwCoordOfWavelet i k).2
          omega
        simp [hi1]
    simp_rw [hterm]
    split_ifs with hall
    · refine Finset.prod_eq_one fun k _ ↦ ?_
      split_ifs with hk
      · rfl
      · exfalso; exact hk (by simp [fhtwCoordOfWavelet_def, hall])
    · push Not at hall
      obtain ⟨v, hv⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ (fhtwExtEquiv 2 v)) ?_
      split_ifs with hk
      · exfalso; exact hv (Fin.ext (by simpa [fhtwCoordOfWavelet_def] using hk))
      · rfl
  rw [hext0, hint_const 0, mul_one, hext1, hint_const 1, mul_one]

/-- Exact coefficient tensor evaluation of `witnessFHTWTensorL2`:
`D(i) = 1` when `i ≡ 0` or `i ≡ 1`, and `0` otherwise. -/
theorem fhtwCoeffTensor_witnessFHTWTensorL2
    (i : Fourier.HaarDetailIdx 2 → Fin 2) :
    fhtwCoeffTensor witnessFHTWTensorL2 i =
      (if ∀ v, i v = 0 then 1 else 0) + (if ∀ v, i v = 1 then 1 else 0) :=
  witnessFHTWTensorL2_coeff_cases i

/-- Exact functional evaluation of `witnessFHTWTensorL2`:
`fhtwEvalFun witnessFHTWTensorL2 c = 1 + ∏ v, √3 * c v`. -/
theorem fhtwEvalFun_witnessFHTWTensorL2 (c : Fourier.HaarDetailIdx 2 → ℝ) :
    fhtwEvalFun witnessFHTWTensorL2 c =
      1 + ∏ v : Fourier.HaarDetailIdx 2, (Real.sqrt 3 * c v) := by
  let i₀ : Fourier.HaarDetailIdx 2 → Fin 2 := fun _ ↦ 0
  let i₁ : Fourier.HaarDetailIdx 2 → Fin 2 := fun _ ↦ 1
  have hne : i₀ ≠ i₁ := fun h ↦ by
    have hv := congr_fun h ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
    exact absurd hv (by decide)
  rw [fhtwEvalFun_eq_sum_coeff_mul_prod,
    Finset.sum_eq_add i₀ i₁ hne
      (fun i _ h ↦ by
        rw [fhtwCoeffTensor_witnessFHTWTensorL2]
        have hn0 : ¬ ∀ v, i v = 0 := fun hall ↦ h.1 (funext hall)
        have hn1 : ¬ ∀ v, i v = 1 := fun hall ↦ h.2 (funext hall)
        simp [hn0, hn1])
      (fun h ↦ False.elim (h (Finset.mem_univ i₀)))
      (fun h ↦ False.elim (h (Finset.mem_univ i₁)))]
  have hc0 : fhtwCoeffTensor witnessFHTWTensorL2 i₀ = 1 := by
    rw [fhtwCoeffTensor_witnessFHTWTensorL2]
    have h0 : ∀ v : Fourier.HaarDetailIdx 2, i₀ v = 0 := fun _ ↦ rfl
    simp [h0]
  have hc1 : fhtwCoeffTensor witnessFHTWTensorL2 i₁ = 1 := by
    rw [fhtwCoeffTensor_witnessFHTWTensorL2]
    have h1 : ∀ v : Fourier.HaarDetailIdx 2, i₁ v = 1 := fun _ ↦ rfl
    simp [h1]
  rw [hc0, hc1, one_mul, one_mul]
  congr 1
  · refine Finset.prod_eq_one fun v _ ↦ ?_
    exact fhtwLegendreBasis_zero 1 (c v)
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    exact fhtwLegendreBasis_one 0 (c v)

/-- Nontriviality, $L^2([-1, 1]^3)$ mean & second moment, and distinct-node sketch injectivity for
`witnessFHTWTensorL2`. -/
theorem witness_fhtw_L2_moments_and_sketch (k : fhtwExtFinset 2) :
    fhtwEvalFun witnessFHTWTensorL2 ≠ 0 ∧
      (∫ c, fhtwEvalFun witnessFHTWTensorL2 c ∂(waveletProdRefMeasure 2) = 1) ∧
      (∫ c, (fhtwEvalFun witnessFHTWTensorL2 c) ^ 2 ∂(waveletProdRefMeasure 2) = 2) ∧
      Function.Injective (fhtwNodeSketch 2 1 k ![(-1 : ℝ), 1]).mulVec := by
  let i₀ : Fourier.HaarDetailIdx 2 → Fin 2 := fun _ ↦ 0
  let i₁ : Fourier.HaarDetailIdx 2 → Fin 2 := fun _ ↦ 1
  have hne : i₀ ≠ i₁ := fun h ↦ by
    have hv := congr_fun h ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
    exact absurd hv (by decide)
  have hnonz : fhtwEvalFun witnessFHTWTensorL2 ≠ 0 := fun h0 ↦ by
    have hev := congr_fun h0 0
    rw [fhtwEvalFun_witnessFHTWTensorL2, Pi.zero_apply] at hev
    have hprod0 :
        (∏ v : Fourier.HaarDetailIdx 2, (Real.sqrt 3 * (0 : Fourier.HaarDetailIdx 2 → ℝ) v)) =
          0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩) (by simp)
    linarith
  have hc0 : fhtwCoeffTensor witnessFHTWTensorL2 i₀ = 1 := by
    rw [fhtwCoeffTensor_witnessFHTWTensorL2]
    have h0 : ∀ v : Fourier.HaarDetailIdx 2, i₀ v = 0 := fun _ ↦ rfl
    simp [h0]
  have hc1 : fhtwCoeffTensor witnessFHTWTensorL2 i₁ = 1 := by
    rw [fhtwCoeffTensor_witnessFHTWTensorL2]
    have h1 : ∀ v : Fourier.HaarDetailIdx 2, i₁ v = 1 := fun _ ↦ rfl
    simp [h1]
  have hmean : ∫ c, fhtwEvalFun witnessFHTWTensorL2 c ∂(waveletProdRefMeasure 2) = 1 := by
    rw [integral_fhtwEvalFun]; exact hc0
  have hsq : ∫ c, (fhtwEvalFun witnessFHTWTensorL2 c) ^ 2 ∂(waveletProdRefMeasure 2) = 2 := by
    rw [integral_sq_fhtwEvalFun,
      Finset.sum_eq_add i₀ i₁ hne
        (fun i _ h ↦ by
          rw [fhtwCoeffTensor_witnessFHTWTensorL2]
          have hn0 : ¬ ∀ v, i v = 0 := fun hall ↦ h.1 (funext hall)
          have hn1 : ¬ ∀ v, i v = 1 := fun hall ↦ h.2 (funext hall)
          simp [hn0, hn1])
        (fun h ↦ False.elim (h (Finset.mem_univ i₀)))
        (fun h ↦ False.elim (h (Finset.mem_univ i₁)))]
    rw [hc0, hc1]; norm_num
  have hinj : Function.Injective (fhtwNodeSketch 2 1 k ![(-1 : ℝ), 1]).mulVec := by
    refine mulVec_injective_fhtwNodeSketch 2 1 k ![(-1 : ℝ), 1] fun a b hab ↦ ?_
    fin_cases a <;> fin_cases b
    · rfl
    · norm_num at hab
    · norm_num at hab
    · rfl
  exact ⟨hnonz, hmean, hsq, hinj⟩

end ParametersAndWitnesses

end Papers.arxiv_2503_22816
