module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingjian Li, Kelvin Kan, Deepanshu Verma,
   Krishna Kumar, Stanley Osher, and Ján Drgoňa, "Zero-Shot Transferable Solution Method for
   Parametric Optimal Control Problems", arXiv:2509.18404 (2026-03-11),
   https://arxiv.org/abs/2509.18404. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_18404.FunctionEncoder
public import Papers.arxiv_2509_18404.ParametricControl
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Universal Function Space Approximation for Function Encoders

This module formalizes the universal function space approximation guarantee (`\Cref{thm:UAT}`,
Section 2, L199-206) of *Zero-Shot Transferable Solution Method for Parametric Optimal Control
Problems* (`arXiv:2509.18404` (`2026-03-11`)):

1. **Coordinate-embedded basis networks & countable sequences**:
   `FunctionEncoder.singleCoordHiddenANN` embeds a scalar `Real.sigmoid`-activated
   single-hidden-layer network into the `r`-th coordinate of `ℝ^d → ℝ^m`
   (`annBasisRealize_singleCoordHiddenANN`). `FunctionEncoder.annBasisRealizeSeq` and
   `FunctionEncoder.annStateTimeBasisSeq` realize countable sequences `ℕ → NeuralNetwork.ANN`
   compatible with finite-prefix restriction `annBasisRealize`.
2. **Uniform compact approximation**:
   `FunctionEncoder.exists_annBasis_uniform_approx_compact` constructs finite `Real.sigmoid`
   basis networks `φ : Fin P → NeuralNetwork.ANN` approximating any `ContinuousOn` map
   `h : ℝ^d → ℝ^m` uniformly on compact `K`.
   `FunctionEncoder.exists_universal_annBasis_uniform_approx_compact` constructs a single fixed
   universal countable sequence `φ : ℕ → NeuralNetwork.ANN` (independent of `K`, `h`, `δ`)
   whose prefixes of positive length `0 < P` uniformly approximate every `ContinuousOn` map on `K`.
3. **Hilbert-space `L²(K, μ)` universal approximation (`\Cref{thm:UAT}`)**:
   `FunctionEncoder.exists_universal_annBasis_l2_approx_lt` and
   `FunctionEncoder.exists_annBasisSeq_l2_approx_lt` establish `\Cref{thm:UAT}` with a countable
   sequence `φ : ℕ → NeuralNetwork.ANN`, positive integer `0 < P`, and coefficients `c : Fin P → ℝ`
   satisfying `‖h - ∑_{j=1}^P c_j φ_j‖_{L²(μ)} < ε * ‖h‖_{L²(μ)}` when `0 < ‖h‖_{L²(μ)}`,
   alongside `FunctionEncoder.exists_universal_annBasis_l2_approx_le`, finite-family forms
   `FunctionEncoder.exists_annBasis_l2_approx_le` / `FunctionEncoder.exists_annBasis_l2_approx_lt`,
   state-time specializations `FunctionEncoder.exists_universal_annStateTimeBasis_l2_approx_lt` /
   `FunctionEncoder.exists_annStateTimeBasis_l2_approx_lt`, and non-vacuity witnesses.

## Source correspondence

From `arxiv-ver.tex`:
- `\Cref{thm:UAT}` (Section 2, L199-206):
  `FunctionEncoder.exists_universal_annBasis_uniform_approx_compact`,
  `FunctionEncoder.exists_universal_annBasis_l2_approx_le`,
  `FunctionEncoder.exists_universal_annBasis_l2_approx_lt`,
  `FunctionEncoder.exists_annBasisSeq_l2_approx_lt`,
  `FunctionEncoder.exists_universal_annStateTimeBasis_l2_approx_lt`,
  `FunctionEncoder.exists_annBasis_uniform_approx_compact`,
  `FunctionEncoder.exists_annBasis_l2_approx_le`,
  `FunctionEncoder.exists_annBasis_l2_approx_lt`,
  `FunctionEncoder.exists_annStateTimeBasis_l2_approx_lt`.

## Formalization notes

- In `\Cref{thm:UAT}` (Section 2, L201-205), the strict bound
  `‖h - ∑_{j=1}^P c_j φ_j‖_ℋ < ε ‖h‖_ℋ` requires `0 < ‖h‖_ℋ`; at `h = 0` the RHS vanishes while
  the LHS is nonnegative. `exists_universal_annBasis_l2_approx_lt` and
  `exists_annBasis_l2_approx_lt` state the strict bound for `0 < ‖h‖_{L²(μ)}`, while
  `exists_universal_annBasis_l2_approx_le` and `exists_annBasis_l2_approx_le` cover all `h`.
  See `Papers/arxiv_2509_18404/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open MeasureTheory NeuralNetwork
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2509_18404

namespace FunctionEncoder

/-! ### Coordinate-Embedded Single-Hidden-Layer Basis Networks -/

section CoordinateBasisANN

/-- Embeds a scalar single-hidden-layer network with parameters `(W₁, b₁, w₂, b₂)` into output
coordinate `r : Fin m` of a two-layer network `ℝ^d → ℝ^m` (zero on all other coordinates). -/
def singleCoordHiddenANN {d m N : ℕ} (r : Fin m) (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) : ANN :=
  ⟨d, m, ANNChain.cons ⟨W₁, b₁⟩
    (ANNChain.single ⟨Matrix.of fun i k ↦ if i = r then w₂ k else 0,
      fun i ↦ if i = r then b₂ else 0⟩)⟩

/-- Definitional expansion of `FunctionEncoder.singleCoordHiddenANN`. -/
lemma singleCoordHiddenANN_def {d m N : ℕ} (r : Fin m) (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) :
    singleCoordHiddenANN r W₁ b₁ w₂ b₂ =
      ⟨d, m, ANNChain.cons ⟨W₁, b₁⟩
        (ANNChain.single ⟨Matrix.of fun i k ↦ if i = r then w₂ k else 0,
          fun i ↦ if i = r then b₂ else 0⟩)⟩ := rfl

@[simp, grind =]
lemma inDim_singleCoordHiddenANN {d m N : ℕ} (r : Fin m) (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) :
    (singleCoordHiddenANN r W₁ b₁ w₂ b₂).inDim = d := rfl

@[simp, grind =]
lemma outDim_singleCoordHiddenANN {d m N : ℕ} (r : Fin m) (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) :
    (singleCoordHiddenANN r W₁ b₁ w₂ b₂).outDim = m := rfl

/-- Evaluating a family of coordinate-embedded single-hidden-layer basis networks along
`annBasisRealize` places each scalar network into its designated Euclidean coordinate. -/
theorem annBasisRealize_singleCoordHiddenANN {d m : ℕ}
    (N : Fin m → ℕ) (W₁ : ∀ r : Fin m, Matrix (Fin (N r)) (Fin d) ℝ)
    (b₁ w₂ : ∀ r : Fin m, Fin (N r) → ℝ) (b₂ : Fin m → ℝ)
    (a : ℝ → ℝ) (r : Fin m) (x : EuclideanSpace ℝ (Fin d)) :
    annBasisRealize (fun j : Fin m ↦ singleCoordHiddenANN j (W₁ j) (b₁ j) (w₂ j) (b₂ j))
        a (fun _ ↦ rfl) (fun _ ↦ rfl) r x =
      EuclideanSpace.single r
        ((ANN.singleHiddenLayer (W₁ r) (b₁ r) (w₂ r) (b₂ r)).realizeEuclidScalar a rfl rfl x) := by
  refine PiLp.ext fun i ↦ ?_
  simp only [ANN.realizeEuclidScalar_singleHiddenLayer]
  change (∑ k : Fin (N r),
      (if i = r then w₂ r k else 0) * a (((W₁ r).mulVec x.ofLp) k + b₁ r k)) +
    (if i = r then b₂ r else 0) = _
  by_cases hir : i = r
  · subst hir
    simp [EuclideanSpace.single]
  · simp [EuclideanSpace.single, hir]

end CoordinateBasisANN

/-! ### Countable Neural Network Basis Sequences -/

section CountableBasisSequences

/-- Realizes each neural network in a countable sequence `nets : ℕ → NeuralNetwork.ANN` as a
basis map `EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)` along common input/output
dimensions. -/
def annBasisRealizeSeq {d m : ℕ} (nets : ℕ → NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : ∀ j, (nets j).inDim = d) (hout : ∀ j, (nets j).outDim = m)
    (j : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 ((nets j).realizeAt a (hin j) (hout j) x.ofLp)

/-- Definitional expansion of `FunctionEncoder.annBasisRealizeSeq`. -/
lemma annBasisRealizeSeq_def {d m : ℕ} (nets : ℕ → NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : ∀ j, (nets j).inDim = d) (hout : ∀ j, (nets j).outDim = m)
    (j : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    annBasisRealizeSeq nets a hin hout j x =
      WithLp.toLp 2 ((nets j).realizeAt a (hin j) (hout j) x.ofLp) := rfl

/-- Coordinate-space view of `FunctionEncoder.annBasisRealizeSeq`. -/
@[simp, grind =]
lemma ofLp_annBasisRealizeSeq {d m : ℕ} (nets : ℕ → NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : ∀ j, (nets j).inDim = d) (hout : ∀ j, (nets j).outDim = m)
    (j : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (annBasisRealizeSeq nets a hin hout j x).ofLp =
      (nets j).realizeAt a (hin j) (hout j) x.ofLp := rfl

/-- Restricting a countable neural network sequence `nets : ℕ → NeuralNetwork.ANN` to a finite
initial segment `Fin p` along `annBasisRealize` agrees pointwise with `annBasisRealizeSeq`. -/
lemma annBasisRealize_prefix {p d m : ℕ} (nets : ℕ → NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : ∀ j, (nets j).inDim = d) (hout : ∀ j, (nets j).outDim = m)
    (j : Fin p) :
    annBasisRealize (fun k : Fin p ↦ nets k.1) a (fun k ↦ hin k.1) (fun k ↦ hout k.1) j =
      annBasisRealizeSeq nets a hin hout j.1 := rfl

/-- Continuity of `annBasisRealizeSeq nets a hin hout j` for every continuous activation `a`. -/
theorem continuous_annBasisRealizeSeq {d m : ℕ} (nets : ℕ → NeuralNetwork.ANN)
    {a : ℝ → ℝ} (ha : Continuous a)
    (hin : ∀ j, (nets j).inDim = d) (hout : ∀ j, (nets j).outDim = m) (j : ℕ) :
    Continuous (annBasisRealizeSeq nets a hin hout j) :=
  (PiLp.continuous_toLp 2 _).comp
    (((nets j).continuous_realizeAt ha (hin j) (hout j)).comp (PiLp.continuous_ofLp 2 _))

/-- State-time neural network basis sequence `(x, t) ↦ φ_j(packStateTime x t)` for feedback
control parameterization on `EuclideanSpace ℝ (Fin n) × ℝ`. -/
def annStateTimeBasisSeq {n m : ℕ} (nets : ℕ → NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : ∀ j, (nets j).inDim = n + 1) (hout : ∀ j, (nets j).outDim = m)
    (j : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  annBasisRealizeSeq nets a hin hout j (OptimalControl.packStateTime x t)

/-- Definitional expansion of `FunctionEncoder.annStateTimeBasisSeq`. -/
lemma annStateTimeBasisSeq_def {n m : ℕ} (nets : ℕ → NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : ∀ j, (nets j).inDim = n + 1) (hout : ∀ j, (nets j).outDim = m) (j : ℕ) :
    annStateTimeBasisSeq nets a hin hout j =
      fun x t ↦ annBasisRealizeSeq nets a hin hout j (OptimalControl.packStateTime x t) := rfl

/-- Pointwise evaluation of `FunctionEncoder.annStateTimeBasisSeq`. -/
@[simp, grind =]
lemma annStateTimeBasisSeq_apply {n m : ℕ} (nets : ℕ → NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : ∀ j, (nets j).inDim = n + 1) (hout : ∀ j, (nets j).outDim = m)
    (j : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    annStateTimeBasisSeq nets a hin hout j x t =
      annBasisRealizeSeq nets a hin hout j (OptimalControl.packStateTime x t) := rfl

/-- Restricting a countable state-time neural network sequence to `Fin p` along
`annStateTimeBasis` agrees with `annStateTimeBasisSeq`. -/
lemma annStateTimeBasis_prefix {p n m : ℕ} (nets : ℕ → NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : ∀ j, (nets j).inDim = n + 1) (hout : ∀ j, (nets j).outDim = m)
    (j : Fin p) :
    annStateTimeBasis (fun k : Fin p ↦ nets k.1) a (fun k ↦ hin k.1) (fun k ↦ hout k.1) j =
      annStateTimeBasisSeq nets a hin hout j.1 := rfl

/-- Joint continuity in `(x, t)` of `annStateTimeBasisSeq nets a hin hout j` for continuous `a`. -/
theorem continuous_annStateTimeBasisSeq {n m : ℕ} (nets : ℕ → NeuralNetwork.ANN)
    {a : ℝ → ℝ} (ha : Continuous a)
    (hin : ∀ j, (nets j).inDim = n + 1) (hout : ∀ j, (nets j).outDim = m) (j : ℕ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      annStateTimeBasisSeq nets a hin hout j q.1 q.2) :=
  (continuous_annBasisRealizeSeq nets ha hin hout j).comp OptimalControl.continuous_packStateTime

end CountableBasisSequences

/-! ### Uniform Compact Approximation by Function Encoder Basis Networks -/

section UniformCompactApproximation

private lemma ofLp_feEval_apply {p d m : ℕ}
    (Φ : Fin p → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (c : Fin p → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    (feEval Φ c x).ofLp i = ∑ j : Fin p, c j * (Φ j x).ofLp i := by
  classical
  rw [feEval_apply]
  induction (Finset.univ : Finset (Fin p)) using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, ih]

private lemma norm_sub_lt_of_coord_lt {m : ℕ} (hm_pos : 0 < m)
    (u v : EuclideanSpace ℝ (Fin m)) {δ : ℝ} (hδ : 0 < δ)
    (hcoord : ∀ r : Fin m, |u.ofLp r - v.ofLp r| < δ / (m : ℝ)) :
    ‖u - v‖ < δ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have hsq_lt : ‖u - v‖ ^ 2 < δ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ r : Fin m, ‖(u - v).ofLp r‖ ^ 2 < (δ / (m : ℝ)) ^ 2 := by
      intro r
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      exact sq_lt_sq.mpr (by
        rw [abs_of_pos (div_pos hδ (Nat.cast_pos.mpr hm_pos))]
        exact hcoord r)
    calc ∑ r : Fin m, ‖(u - v).ofLp r‖ ^ 2
        < ∑ _r : Fin m, (δ / (m : ℝ)) ^ 2 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ ↦ hterm r
      _ = (m : ℝ) * (δ / (m : ℝ)) ^ 2 := by simp
      _ = δ ^ 2 / (m : ℝ) := by
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
          field_simp [hm_ne]
      _ ≤ δ ^ 2 := by
          have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
          exact div_le_self (sq_nonneg δ) hm_ge_one
  nlinarith [norm_nonneg (u - v), hδ]

/-- **Uniform compact approximation by Function Encoder neural basis functions**: for every
compact set `K ⊆ EuclideanSpace ℝ (Fin d)`, continuous function
`h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)` on `K`, and accuracy `δ > 0`, there
exist `P : ℕ`, `Real.sigmoid`-activated basis networks `φ : Fin P → NeuralNetwork.ANN` with input
dimension `d` and output dimension `m`, and coefficients `c : Fin P → ℝ` such that
`‖feEval (annBasisRealize φ Real.sigmoid hin hout) c x - h x‖ < δ` for all `x ∈ K`. -/
theorem exists_annBasis_uniform_approx_compact {d m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hK : IsCompact K) (hh : ContinuousOn h K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (P : ℕ) (φ : Fin P → ANN) (hin : ∀ j, (φ j).inDim = d) (hout : ∀ j, (φ j).outDim = m)
      (c : Fin P → ℝ),
      ∀ x ∈ K, ‖feEval (annBasisRealize φ Real.sigmoid hin hout) c x - h x‖ < δ := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun _ ↦ 0,
      fun x _ ↦ ?_⟩
    have hzero : feEval
        (annBasisRealize (fun j : Fin 0 ↦ Fin.elim0 j)
          Real.sigmoid (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)) (fun _ ↦ 0) x - h x = 0 :=
      PiLp.ext fun i ↦ Fin.elim0 i
    rw [hzero, norm_zero]
    exact hδ
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hcoord : ∀ r : Fin m, ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ)
        (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
        ∀ x ∈ K,
          |(ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar Real.sigmoid rfl rfl x -
            (h x).ofLp r| < δ / (m : ℝ) := by
      intro r
      have hcont_r : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ (h x).ofLp r) K :=
        (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) r).comp_continuousOn hh
      exact exists_singleHiddenLayer_sigmoid_approx_compact hK hcont_r
        (div_pos hδ (Nat.cast_pos.mpr hm_pos))
    choose N W₁ b₁ w₂ b₂ happrox using hcoord
    let φ : Fin m → ANN := fun r ↦ singleCoordHiddenANN r (W₁ r) (b₁ r) (w₂ r) (b₂ r)
    refine ⟨m, φ, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ 1, fun x hx ↦ ?_⟩
    refine norm_sub_lt_of_coord_lt hm_pos _ (h x) hδ fun r ↦ ?_
    rw [ofLp_feEval_apply]
    have hterm : ∀ j : Fin m,
        (1 : ℝ) * (annBasisRealize φ Real.sigmoid (fun _ ↦ rfl) (fun _ ↦ rfl) j x).ofLp r =
          (EuclideanSpace.single j
            ((ANN.singleHiddenLayer (W₁ j) (b₁ j) (w₂ j) (b₂ j)).realizeEuclidScalar
              Real.sigmoid rfl rfl x)).ofLp r := fun j ↦ by
      rw [one_mul, annBasisRealize_singleCoordHiddenANN N W₁ b₁ w₂ b₂ Real.sigmoid j x]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_eq_single r]
    · simp only [ANN.inDim_singleHiddenLayer, PiLp.single_eq_same, gt_iff_lt]
      exact happrox r x hx
    · intro j _ hjr
      simp [EuclideanSpace.single, hjr.symm]
    · intro hr
      exact False.elim (hr (Finset.mem_univ r))

private lemma realizeAt_singleCoordHiddenANN {d m N : ℕ} (r : Fin m)
    (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ)
    (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    WithLp.toLp 2 ((singleCoordHiddenANN r W₁ b₁ w₂ b₂).realizeAt a rfl rfl x.ofLp) =
      EuclideanSpace.single r
        ((ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar a rfl rfl x) :=
  annBasisRealize_singleCoordHiddenANN (fun _ ↦ N) (fun _ ↦ W₁) (fun _ ↦ b₁)
    (fun _ ↦ w₂) (fun _ ↦ b₂) a r x

private abbrev UniversalBasisIdx (d m : ℕ) : Type :=
  Option (Fin m × (Fin d → ℚ) × ℚ)

private def mkUniversalBasisANN {d m : ℕ} : UniversalBasisIdx d m → ANN
  | none => ANN.single ⟨(0 : Matrix (Fin m) (Fin d) ℝ), 0⟩
  | some (r, w, b) =>
      singleCoordHiddenANN (N := 1) r (Matrix.of fun _ i ↦ (w i : ℝ))
        (fun _ ↦ (b : ℝ)) (fun _ ↦ 1) 0

private lemma inDim_mkUniversalBasisANN {d m : ℕ} (idx : UniversalBasisIdx d m) :
    (mkUniversalBasisANN idx).inDim = d := by cases idx <;> rfl

private lemma outDim_mkUniversalBasisANN {d m : ℕ} (idx : UniversalBasisIdx d m) :
    (mkUniversalBasisANN idx).outDim = m := by cases idx <;> rfl

private lemma realizeAt_mkUniversalBasisANN_of_eq {d m : ℕ} {idx : UniversalBasisIdx d m}
    {r : Fin m} {w : Fin d → ℚ} {b : ℚ} (hidx : idx = some (r, w, b))
    (hin : (mkUniversalBasisANN idx).inDim = d)
    (hout : (mkUniversalBasisANN idx).outDim = m)
    (x : EuclideanSpace ℝ (Fin d)) :
    WithLp.toLp 2 ((mkUniversalBasisANN idx).realizeAt Real.sigmoid hin hout x.ofLp) =
      EuclideanSpace.single r
        (Real.sigmoid ((∑ i : Fin d, (w i : ℝ) * x.ofLp i) + (b : ℝ))) := by
  subst hidx
  have h1 : hin = rfl := rfl
  have h2 : hout = rfl := rfl
  rw [h1, h2]
  change WithLp.toLp 2 ((singleCoordHiddenANN (N := 1) r
    (Matrix.of fun _ i ↦ (w i : ℝ)) (fun _ ↦ (b : ℝ)) (fun _ ↦ 1) 0).realizeAt
      Real.sigmoid rfl rfl x.ofLp) = _
  rw [realizeAt_singleCoordHiddenANN]
  refine congrArg (EuclideanSpace.single r) ?_
  rw [ANN.realizeEuclidScalar_singleHiddenLayer]
  simp [Matrix.mulVec, dotProduct]

private lemma abs_sigmoid_sub_le (u v : ℝ) : |Real.sigmoid u - Real.sigmoid v| ≤ |u - v| := by
  have hlip : LipschitzWith (1 / 4 : NNReal) Real.sigmoid := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun x ↦ (Real.hasDerivAt_sigmoid x).differentiableAt) fun x ↦ ?_
    rw [← NNReal.coe_le_coe, Real.nnNorm_of_nonneg (Real.deriv_sigmoid_pos x).le]
    exact_mod_cast Real.deriv_sigmoid_le_quarter x
  have h := hlip.dist_le_mul u v
  rw [Real.dist_eq, Real.dist_eq] at h
  exact (h.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))).trans_eq (one_mul _)

private lemma exists_rat_abs_sub_lt (x : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ q : ℚ, |x - (q : ℝ)| < η := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : x - η < x + η)
  exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩

private lemma exists_rat_neuron_approx {d : ℕ} {R : ℝ} (hR : 0 < R)
    (w : Fin d → ℝ) (b w₂ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (qw : Fin d → ℚ) (qb : ℚ),
      ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R →
        |w₂ * Real.sigmoid ((∑ i : Fin d, (qw i : ℝ) * x.ofLp i) + (qb : ℝ)) -
          w₂ * Real.sigmoid ((∑ i : Fin d, w i * x.ofLp i) + b)| < τ := by
  have hw_pos : 0 < |w₂| + 1 := by positivity
  have hden_pos : 0 < (d : ℝ) * R + 1 := by positivity
  let η : ℝ := τ / ((|w₂| + 1) * ((d : ℝ) * R + 1))
  have hη : 0 < η := div_pos hτ (mul_pos hw_pos hden_pos)
  choose qw hqw using fun i : Fin d ↦ exists_rat_abs_sub_lt (w i) hη
  obtain ⟨qb, hqb⟩ := exists_rat_abs_sub_lt b hη
  refine ⟨qw, qb, fun x hx ↦ ?_⟩
  let u : ℝ := (∑ i : Fin d, (qw i : ℝ) * x.ofLp i) + (qb : ℝ)
  let v : ℝ := (∑ i : Fin d, w i * x.ofLp i) + b
  have hu_eq : u - v = (∑ i : Fin d, ((qw i : ℝ) - w i) * x.ofLp i) + ((qb : ℝ) - b) := by
    simp only [u, v, sub_mul, Finset.sum_sub_distrib]; ring
  have hsum_le : |∑ i : Fin d, ((qw i : ℝ) - w i) * x.ofLp i| ≤ (d : ℝ) * (η * R) :=
    calc |∑ i : Fin d, ((qw i : ℝ) - w i) * x.ofLp i|
        ≤ ∑ i : Fin d, |((qw i : ℝ) - w i) * x.ofLp i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, η * R := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul (hqw i).le ((PiLp.norm_apply_le x i).trans hx) (abs_nonneg _) hη.le
      _ = (d : ℝ) * (η * R) := by simp
  have hdiff_lt : |u - v| < η * ((d : ℝ) * R + 1) := by
    rw [hu_eq]
    exact ((abs_add_le _ _).trans_lt
      (add_lt_add_of_le_of_lt hsum_le (by rw [abs_sub_comm]; exact hqb))).trans_eq (by ring)
  calc |w₂ * Real.sigmoid u - w₂ * Real.sigmoid v|
      = |w₂| * |Real.sigmoid u - Real.sigmoid v| := by rw [← mul_sub, abs_mul]
    _ ≤ (|w₂| + 1) * |Real.sigmoid u - Real.sigmoid v| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ (|w₂| + 1) * |u - v| := mul_le_mul_of_nonneg_left (abs_sigmoid_sub_le u v) hw_pos.le
    _ < (|w₂| + 1) * (η * ((d : ℝ) * R + 1)) := mul_lt_mul_of_pos_left hdiff_lt hw_pos
    _ = τ := by
        dsimp [η]; have h1 : |w₂| + 1 ≠ 0 := hw_pos.ne'
        have h2 : (d : ℝ) * R + 1 ≠ 0 := hden_pos.ne'; field_simp [h1, h2]

private lemma exists_rat_layer_approx {d N : ℕ} {R : ℝ} (hR : 0 < R)
    (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ)
    {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ (qW : Fin N → Fin d → ℚ) (qb : Fin N → ℚ),
      ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R →
        |(∑ k : Fin N, w₂ k * Real.sigmoid ((∑ i : Fin d, (qW k i : ℝ) * x.ofLp i) + (qb k : ℝ)) +
            (2 * b₂) *
              Real.sigmoid ((∑ i : Fin d, ((0 : ℚ) : ℝ) * x.ofLp i) + ((0 : ℚ) : ℝ))) -
          (ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar
            Real.sigmoid rfl rfl x| < δ' := by
  have hτ : 0 < δ' / ((N : ℝ) + 1) := div_pos hδ' (by positivity)
  choose qW qb happrox using
    fun k : Fin N ↦ exists_rat_neuron_approx hR (fun i ↦ W₁ k i) (b₁ k) (w₂ k) hτ
  refine ⟨qW, qb, fun x hx ↦ ?_⟩
  have hbias : (2 * b₂) *
      Real.sigmoid ((∑ i : Fin d, ((0 : ℚ) : ℝ) * x.ofLp i) + ((0 : ℚ) : ℝ)) = b₂ := by
    simp only [Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, Real.sigmoid_zero]; ring
  have hcyb : (ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar
      Real.sigmoid rfl rfl x =
      ∑ k : Fin N, w₂ k * Real.sigmoid ((∑ i : Fin d, W₁ k i * x.ofLp i) + b₁ k) + b₂ := by
    rw [ANN.realizeEuclidScalar_singleHiddenLayer]; simp [Matrix.mulVec, dotProduct]
  rw [hbias, hcyb, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  have hne : (N : ℝ) + 1 ≠ 0 := by positivity
  calc |∑ k : Fin N,
          (w₂ k * Real.sigmoid ((∑ i : Fin d, (qW k i : ℝ) * x.ofLp i) + (qb k : ℝ)) -
           w₂ k * Real.sigmoid ((∑ i : Fin d, W₁ k i * x.ofLp i) + b₁ k))|
      ≤ ∑ k : Fin N,
          |w₂ k * Real.sigmoid ((∑ i : Fin d, (qW k i : ℝ) * x.ofLp i) + (qb k : ℝ)) -
           w₂ k * Real.sigmoid ((∑ i : Fin d, W₁ k i * x.ofLp i) + b₁ k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin N, δ' / ((N : ℝ) + 1) := Finset.sum_le_sum fun k _ ↦ (happrox k x hx).le
    _ = (N : ℝ) * (δ' / ((N : ℝ) + 1)) := by simp
    _ < ((N : ℝ) + 1) * (δ' / ((N : ℝ) + 1)) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = δ' := by field_simp [hne]

private lemma sum_ite_mul_eq {P : ℕ} (v : Fin P → ℝ) (idx : ℕ) (hidx : idx < P) (α : ℝ) :
    (∑ p : Fin P, (if idx = p.1 then α else 0) * v p) = α * v ⟨idx, hidx⟩ := by
  rw [Finset.sum_eq_single ⟨idx, hidx⟩]
  · simp
  · intro p _ hp; simp [show idx ≠ p.1 from fun h ↦ hp (Fin.ext h.symm)]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma ofLp_feEval_universal_eq {d m P : ℕ}
    (Φ : Fin P → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (N : Fin m → ℕ) (jN : ∀ r : Fin m, Fin (N r) → ℕ) (jB : Fin m → ℕ)
    (hjN_lt : ∀ r k, jN r k < P) (hjB_lt : ∀ r, jB r < P)
    (w₂ : ∀ r : Fin m, Fin (N r) → ℝ) (b₂ : Fin m → ℝ)
    (fN : ∀ r : Fin m, Fin (N r) → ℝ) (fB : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hΦ_N : ∀ r k, Φ ⟨jN r k, hjN_lt r k⟩ x = EuclideanSpace.single r (fN r k))
    (hΦ_B : ∀ r, Φ ⟨jB r, hjB_lt r⟩ x = EuclideanSpace.single r (fB r))
    (r : Fin m) :
    (feEval Φ (fun p : Fin P ↦ ∑ r' : Fin m,
      ((∑ k : Fin (N r'), if jN r' k = p.1 then w₂ r' k else 0) +
        (if jB r' = p.1 then 2 * b₂ r' else 0))) x).ofLp r =
      (∑ k : Fin (N r), w₂ r k * fN r k) + (2 * b₂ r) * fB r := by
  let c_r : Fin m → Fin P → ℝ := fun r' p ↦
    (∑ k : Fin (N r'), if jN r' k = p.1 then w₂ r' k else 0) + (if jB r' =
      p.1 then 2 * b₂ r' else 0)
  rw [ofLp_feEval_apply]
  have hterm_r : ∀ r' : Fin m, (∑ p : Fin P, c_r r' p * (Φ p x).ofLp r) =
      if r = r' then (∑ k : Fin (N r'), w₂ r' k * fN r' k) + (2 * b₂ r') * fB r' else 0 := by
    intro r'
    have hsplit : (∑ p : Fin P, c_r r' p * (Φ p x).ofLp r) =
        (∑ k : Fin (N r'),
          ∑ p : Fin P, (if jN r' k = p.1 then w₂ r' k else 0) * (Φ p x).ofLp r) +
        (∑ p : Fin P, (if jB r' = p.1 then 2 * b₂ r' else 0) * (Φ p x).ofLp r) := by
      simp only [c_r, add_mul, Finset.sum_add_distrib, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [hsplit,
      Finset.sum_congr rfl (fun k _ ↦ sum_ite_mul_eq (fun p ↦ (Φ p x).ofLp r) _ (hjN_lt r' k) _),
      sum_ite_mul_eq (fun p ↦ (Φ p x).ofLp r) _ (hjB_lt r') _]
    by_cases hrr' : r = r'
    · subst hrr'; simp [hΦ_N, hΦ_B, EuclideanSpace.single]
    · simp [hΦ_N, hΦ_B, EuclideanSpace.single, hrr']
  calc ∑ p : Fin P, (∑ r' : Fin m, c_r r' p) * (Φ p x).ofLp r
      = ∑ p : Fin P, ∑ r' : Fin m, c_r r' p * (Φ p x).ofLp r :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_mul _ _ _
    _ = ∑ r' : Fin m, ∑ p : Fin P, c_r r' p * (Φ p x).ofLp r := Finset.sum_comm
    _ = _ := by simp [hterm_r]

/-- **Universal Countable Neural Network Basis Sequence (`\Cref{thm:UAT}`, uniform compact
form)**: for every input dimension `d` and output dimension `m`, there exists a single fixed
countable sequence `φ : ℕ → NeuralNetwork.ANN` of `Real.sigmoid`-activated networks with
`(φ j).inDim = d` and `(φ j).outDim = m` (independent of `K`, `h`, and `δ`) such that for every
compact set `K ⊆ EuclideanSpace ℝ (Fin d)`, every `ContinuousOn` map
`h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)` on `K`, and every accuracy `δ > 0`,
there exist a positive integer `P : ℕ` (`0 < P`) and coefficients `c : Fin P → ℝ` whose finite
initial-segment linear combination approximates `h` within `< δ` uniformly on `K`. -/
theorem exists_universal_annBasis_uniform_approx_compact (d m : ℕ) :
    ∃ (φ : ℕ → ANN) (hin : ∀ j, (φ j).inDim = d) (hout : ∀ j, (φ j).outDim = m),
      ∀ {K : Set (EuclideanSpace ℝ (Fin d))}
        {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)},
        IsCompact K → ContinuousOn h K → ∀ {δ : ℝ}, 0 < δ →
        ∃ (P : ℕ) (c : Fin P → ℝ), 0 < P ∧
          ∀ x ∈ K,
            ‖feEval (annBasisRealize (fun j : Fin P ↦ φ j.1) Real.sigmoid
              (fun j ↦ hin j.1) (fun j ↦ hout j.1)) c x - h x‖ < δ := by
  have hne : Nonempty (UniversalBasisIdx d m) := ⟨none⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (UniversalBasisIdx d m)
  let φ : ℕ → ANN := fun j ↦ mkUniversalBasisANN (e j)
  have hin : ∀ j, (φ j).inDim = d := fun j ↦ inDim_mkUniversalBasisANN (e j)
  have hout : ∀ j, (φ j).outDim = m := fun j ↦ outDim_mkUniversalBasisANN (e j)
  refine ⟨φ, hin, hout, fun {K} {h} hK hh {δ} hδ ↦ ?_⟩
  by_cases hm : m = 0
  · subst hm
    refine ⟨1, 0, Nat.one_pos, fun x _ ↦ ?_⟩
    have hzero : feEval (annBasisRealize (fun j : Fin 1 ↦ φ j.1) Real.sigmoid
        (fun j ↦ hin j.1) (fun j ↦ hout j.1)) 0 x - h x = 0 := PiLp.ext fun i ↦ Fin.elim0 i
    rw [hzero, norm_zero]; exact hδ
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
    let R : ℝ := max R₀ 1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    have hx_bound : ∀ x ∈ K, ‖x‖ ≤ R := fun x hx ↦ by
      have hx0 := hR₀ hx; rw [Metric.mem_closedBall, dist_zero_right] at hx0
      exact hx0.trans (le_max_left R₀ 1)
    have hδ_half : 0 < δ / (2 * (m : ℝ)) := by positivity
    choose N W₁ b₁ w₂ b₂ hcyb_approx using fun r : Fin m ↦
      exists_singleHiddenLayer_sigmoid_approx_compact hK
        ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) r).comp_continuousOn hh) hδ_half
    choose qW qb hrat_approx using fun r : Fin m ↦
      exists_rat_layer_approx hR (W₁ r) (b₁ r) (w₂ r) (b₂ r) hδ_half
    choose jN hjN_eq using fun (r : Fin m) (k : Fin (N r)) ↦ he (some (r, qW r k, qb r k))
    choose jB hjB_eq using fun r : Fin m ↦ he (some (r, 0, 0))
    let P : ℕ := (∑ r : Fin m, ((∑ k : Fin (N r), jN r k) + jB r)) + 1
    have hr_sum_le : ∀ r : Fin m, (∑ k' : Fin (N r), jN r k') + jB r ≤
        ∑ r' : Fin m, ((∑ k' : Fin (N r'), jN r' k') + jB r') := fun r ↦
      Finset.single_le_sum (f := fun r' : Fin m ↦ (∑ k' : Fin (N r'), jN r' k') + jB r')
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    have hjN_lt : ∀ r k, jN r k < P := fun r k ↦ by
      have hk_le := Finset.single_le_sum (f := jN r) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
      have := hr_sum_le r; omega
    have hjB_lt : ∀ r, jB r < P := fun r ↦ by have := hr_sum_le r; omega
    let c : Fin P → ℝ := fun p ↦ ∑ r : Fin m,
      ((∑ k : Fin (N r), if jN r k = p.1 then w₂ r k else 0) +
        (if jB r = p.1 then 2 * b₂ r else 0))
    refine ⟨P, c, Nat.succ_pos _, fun x hx ↦ ?_⟩
    let Φ : Fin P → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) :=
      annBasisRealize (fun j : Fin P ↦ φ j.1) Real.sigmoid (fun j ↦ hin j.1) (fun j ↦ hout j.1)
    refine norm_sub_lt_of_coord_lt hm_pos (feEval Φ c x) (h x) hδ fun r ↦ ?_
    rw [ofLp_feEval_universal_eq Φ N jN jB hjN_lt hjB_lt w₂ b₂
      (fun r k ↦ Real.sigmoid ((∑ i : Fin d, (qW r k i : ℝ) * x.ofLp i) + (qb r k : ℝ)))
      (fun _ ↦ Real.sigmoid ((∑ i : Fin d, ((0 : ℚ) : ℝ) * x.ofLp i) + ((0 : ℚ) : ℝ))) x
      (fun r k ↦ realizeAt_mkUniversalBasisANN_of_eq (hjN_eq r k) _ _ x)
      (fun r ↦ realizeAt_mkUniversalBasisANN_of_eq (hjB_eq r) _ _ x) r]
    have hdiv : δ / (2 * (m : ℝ)) + δ / (2 * (m : ℝ)) = δ / (m : ℝ) := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm; field_simp [hm_ne]; ring
    have htri := ((abs_add_le _ _).trans_lt
      (add_lt_add (hrat_approx r x (hx_bound x hx)) (hcyb_approx r x hx))).trans_eq hdiv
    rwa [sub_add_sub_cancel] at htri

end UniformCompactApproximation

/-! ### `L²(K, μ)` Hilbert-Space Universal Approximation (`\Cref{thm:UAT}`) -/

section L2Approximation

private lemma continuous_sigmoid_fn : Continuous Real.sigmoid :=
  (contDiff_sigmoid' (k := 0)).continuous

private lemma continuous_finset_sum_fn {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using continuous_const
  | @insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

/-- Integrability of the squared norm of a continuous difference on a compact set `K` under a
finite measure `μ` supported on `K`. -/
private lemma integrable_norm_sq_of_continuousOn {d m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hK : IsCompact K) (hsupp : μ Kᶜ = 0)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hg : ContinuousOn g K)
    {δ : ℝ} (hbound : ∀ x ∈ K, ‖g x‖ ≤ δ) :
    MemLp g 2 μ ∧ eLpNorm g 2 μ ≤ ENNReal.ofReal δ * μ Set.univ ^ ((1 : ℝ) / 2) := by
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have haes : AEStronglyMeasurable g μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)]
    exact hg.aestronglyMeasurable hK_meas
  have hae_le : ∀ᵐ x ∂μ, ‖g x‖ ≤ δ := by
    filter_upwards [ae_iff.mpr hsupp] with x hx
    exact hbound x hx
  have hmem : MemLp g 2 μ := MemLp.of_bound haes δ hae_le
  have hnorm_le : eLpNorm g 2 μ ≤ ENNReal.ofReal δ * μ Set.univ ^ ((1 : ℝ) / 2) := by
    have hraw := eLpNorm_le_of_ae_bound (p := 2) haes hae_le
    simpa only [ENNReal.toReal_ofNat, one_div, mul_comm] using hraw
  exact ⟨hmem, hnorm_le⟩

private lemma memLp_annBasisRealize {d m P : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hK : IsCompact K) (hsupp : μ Kᶜ = 0)
    (φ : Fin P → ANN) (hin : ∀ j, (φ j).inDim = d) (hout : ∀ j, (φ j).outDim = m)
    (j : Fin P) :
    MemLp (annBasisRealize φ Real.sigmoid hin hout j) 2 μ := by
  have hcont_j : ContinuousOn (annBasisRealize φ Real.sigmoid hin hout j) K :=
    (continuous_annBasisRealize φ continuous_sigmoid_fn hin hout j).continuousOn
  obtain ⟨M_j, hM_j⟩ := (hK.image_of_continuousOn hcont_j).isBounded.subset_closedBall 0
  refine (integrable_norm_sq_of_continuousOn (δ := M_j) hK hsupp hcont_j fun x hx ↦ ?_).1
  have hx_mem := hM_j ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx_mem
  exact hx_mem

private lemma norm_sub_linearComb_le {d m P : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hK : IsCompact K) (hsupp : μ Kᶜ = 0)
    (φ : Fin P → ANN) (hin : ∀ j, (φ j).inDim = d) (hout : ∀ j, (φ j).outDim = m)
    (hΦ_mem : ∀ j, MemLp (annBasisRealize φ Real.sigmoid hin hout j) 2 μ)
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hh : ContinuousOn h K) (hh_mem : MemLp h 2 μ)
    (c : Fin P → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hunif : ∀ x ∈ K, ‖feEval (annBasisRealize φ Real.sigmoid hin hout) c x - h x‖ < δ) :
    ‖hh_mem.toLp h - linearComb (fun j ↦ (hΦ_mem j).toLp _) c‖ ≤
      δ * (μ Set.univ).toReal ^ ((1 : ℝ) / 2) := by
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) :=
    fun x ↦ h x - feEval (annBasisRealize φ Real.sigmoid hin hout) c x
  have hg_cont : ContinuousOn g K :=
    hh.sub
      (continuous_finset_sum_fn Finset.univ (fun j x ↦
        c j • annBasisRealize φ Real.sigmoid hin hout j x) fun j _ ↦
          (continuous_annBasisRealize φ continuous_sigmoid_fn hin hout j).const_smul
            (c j)).continuousOn
  obtain ⟨hg_mem, hg_elp⟩ :=
    integrable_norm_sq_of_continuousOn (δ := δ) hK hsupp hg_cont fun x hx ↦ by
      rw [norm_sub_rev]
      exact (hunif x hx).le
  have hdiff_eq : hh_mem.toLp h - linearComb (fun j ↦ (hΦ_mem j).toLp _) c = hg_mem.toLp g := by
    rw [Lp.ext_iff]
    have hsum_ae : (∑ j : Fin P, c j • (hΦ_mem j).toLp _) =ᵐ[μ]
        fun y ↦ ∑ j : Fin P, c j • annBasisRealize φ Real.sigmoid hin hout j y := by
      have h_all : ∀ j : Fin P,
          (c j • (hΦ_mem j).toLp _) =ᵐ[μ]
            fun y ↦ c j • annBasisRealize φ Real.sigmoid hin hout j y := by
        intro j
        filter_upwards [Lp.coeFn_smul (c j) ((hΦ_mem j).toLp _),
          (hΦ_mem j).coeFn_toLp] with y hy1 hy2
        rw [hy1, Pi.smul_apply, hy2]
      induction (Finset.univ : Finset (Fin P)) using Finset.induction with
      | empty =>
        filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2 μ] with y hy
        simp only [Finset.sum_empty, hy, Pi.zero_apply]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (c a • (hΦ_mem a).toLp _)
          (∑ j ∈ s, c j • (hΦ_mem j).toLp _), h_all a, ih] with y hy_add hy_a hy_s
        rw [hy_add, Pi.add_apply, hy_a, hy_s, Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_sub (hh_mem.toLp h) (linearComb (fun j ↦ (hΦ_mem j).toLp _) c),
      hh_mem.coeFn_toLp, hg_mem.coeFn_toLp, hsum_ae] with y hy_sub hy1 hy_g hy2
    rw [hy_sub, Pi.sub_apply, hy1, linearComb_apply, hy2, hy_g]
    rfl
  rw [hdiff_eq, Lp.norm_toLp]
  have hfin_rpow : (μ Set.univ ^ ((1 : ℝ) / 2)).toReal = (μ Set.univ).toReal ^ ((1 : ℝ) / 2) := by
    simp [ENNReal.toReal_rpow]
  have hmul_ne : ENNReal.ofReal δ * μ Set.univ ^ ((1 : ℝ) / 2) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ Set.univ))
  calc (eLpNorm g 2 μ).toReal
      ≤ (ENNReal.ofReal δ * μ Set.univ ^ ((1 : ℝ) / 2)).toReal :=
        ENNReal.toReal_mono hmul_ne hg_elp
    _ = (ENNReal.ofReal δ).toReal * (μ Set.univ ^ ((1 : ℝ) / 2)).toReal := ENNReal.toReal_mul
    _ = δ * (μ Set.univ).toReal ^ ((1 : ℝ) / 2) := by
        rw [ENNReal.toReal_ofReal hδ.le, hfin_rpow]

private lemma delta_mul_sqrt_univ_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M) :
    ((ε * M) / ((μ Set.univ).toReal ^ ((1 : ℝ) / 2) + 1)) *
      (μ Set.univ).toReal ^ ((1 : ℝ) / 2) ≤ ε * M := by
  set Mμ : ℝ := (μ Set.univ).toReal ^ ((1 : ℝ) / 2)
  have hMμ : 0 ≤ Mμ := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hpos : 0 < Mμ + 1 := by linarith
  calc ((ε * M) / (Mμ + 1)) * Mμ = (ε * M) * (Mμ / (Mμ + 1)) := by ring
    _ ≤ (ε * M) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr (by linarith)) (mul_nonneg hε hM)
    _ = ε * M := mul_one _

/-- **Universal Countable Neural Network Basis Sequence (`\Cref{thm:UAT}`, non-strict `L²(K, μ)`
form for all `h`)**: there exists a single fixed countable sequence `φ : ℕ → NeuralNetwork.ANN`
of `Real.sigmoid`-activated networks with `(φ j).inDim = d` and `(φ j).outDim = m` such that
for every compact set `K ⊆ EuclideanSpace ℝ (Fin d)` and finite Borel measure `μ` concentrated on
`K` (`μ Kᶜ = 0`), every `φ j` lies in `L²(μ)` and for every continuous `h : K → ℝ^m`
(`hh_mem : MemLp h 2 μ`) and `ε > 0`, there exist `0 < P` and `c : Fin P → ℝ` with
`‖hh_mem.toLp h - linearComb (fun j : Fin P ↦ (hΦ_mem j.1).toLp _) c‖ ≤ ε * ‖hh_mem.toLp h‖`. -/
theorem exists_universal_annBasis_l2_approx_le (d m : ℕ) :
    ∃ (φ : ℕ → ANN) (hin : ∀ j, (φ j).inDim = d) (hout : ∀ j, (φ j).outDim = m),
      ∀ {K : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
        [IsFiniteMeasure μ],
        IsCompact K → μ Kᶜ = 0 →
        ∃ (hΦ_mem : ∀ j : ℕ, MemLp (annBasisRealizeSeq φ Real.sigmoid hin hout j) 2 μ),
          ∀ {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)},
            ContinuousOn h K → ∀ (hh_mem : MemLp h 2 μ) {ε : ℝ}, 0 < ε →
            ∃ (P : ℕ) (c : Fin P → ℝ), 0 < P ∧
              ‖hh_mem.toLp h - linearComb (fun j : Fin P ↦ (hΦ_mem j.1).toLp _) c‖ ≤
                ε * ‖hh_mem.toLp h‖ := by
  obtain ⟨φ, hin, hout, hunif_seq⟩ := exists_universal_annBasis_uniform_approx_compact d m
  refine ⟨φ, hin, hout, fun {K} {μ} _ hK hsupp ↦ ?_⟩
  have hΦ_mem : ∀ j : ℕ, MemLp (annBasisRealizeSeq φ Real.sigmoid hin hout j) 2 μ :=
    fun j ↦ memLp_annBasisRealize hK hsupp (fun k : Fin (j + 1) ↦ φ k.1)
      (fun k ↦ hin k.1) (fun k ↦ hout k.1) ⟨j, Nat.lt_succ_self j⟩
  refine ⟨hΦ_mem, fun {h} hh hh_mem {ε} hε ↦ ?_⟩
  by_cases hh0 : ‖hh_mem.toLp h‖ = 0
  · refine ⟨1, (0 : Fin 1 → ℝ), Nat.one_pos, ?_⟩
    rw [hh0, norm_eq_zero.mp hh0, linearComb_zero, sub_zero, norm_zero, mul_zero]
  · have hh_pos : 0 < ‖hh_mem.toLp h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hh0)
    let δ : ℝ := (ε * ‖hh_mem.toLp h‖) / ((μ Set.univ).toReal ^ ((1 : ℝ) / 2) + 1)
    have hδ : 0 < δ :=
      div_pos (mul_pos hε hh_pos) (add_pos_of_nonneg_of_pos (by positivity) zero_lt_one)
    obtain ⟨P, c, hP_pos, hunif⟩ := hunif_seq hK hh hδ
    have hle := norm_sub_linearComb_le hK hsupp (fun j : Fin P ↦ φ j.1)
      (fun j ↦ hin j.1) (fun j ↦ hout j.1) (fun j ↦ hΦ_mem j.1) hh hh_mem c hδ hunif
    exact ⟨P, c, hP_pos, hle.trans (delta_mul_sqrt_univ_le μ hε.le (norm_nonneg _))⟩

/-- **Universal Function Space Approximation (`\Cref{thm:UAT}`, non-strict form for all `h`)**:
let `K ⊆ EuclideanSpace ℝ (Fin d)` be compact and let `μ` be a finite Borel measure concentrated
on `K` (`μ Kᶜ = 0`). For every `h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)` continuous
on `K` (with `hh_mem : MemLp h 2 μ`) and every `ε > 0`, there exist `P : ℕ`,
`Real.sigmoid`-activated neural basis networks `φ : Fin P → NeuralNetwork.ANN` (each inducing an
`L²(μ)` basis element `Φ j : Lp (EuclideanSpace ℝ (Fin m)) 2 μ`), and coefficients `c : Fin P → ℝ`
such that `‖hh_mem.toLp h - linearComb Φ c‖ ≤ ε * ‖hh_mem.toLp h‖`. -/
theorem exists_annBasis_l2_approx_le {d m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hK : IsCompact K) (hsupp : μ Kᶜ = 0)
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hh : ContinuousOn h K) (hh_mem : MemLp h 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : ℕ) (φ : Fin P → ANN) (hin : ∀ j, (φ j).inDim = d) (hout : ∀ j, (φ j).outDim = m)
      (hΦ_mem : ∀ j, MemLp (annBasisRealize φ Real.sigmoid hin hout j) 2 μ)
      (c : Fin P → ℝ),
      ‖hh_mem.toLp h - linearComb (fun j ↦ (hΦ_mem j).toLp _) c‖ ≤ ε * ‖hh_mem.toLp h‖ := by
  obtain ⟨φ, hin, hout, hmain⟩ := exists_universal_annBasis_l2_approx_le d m
  obtain ⟨hΦ_mem, hle_fn⟩ := hmain hK hsupp
  obtain ⟨P, c, _, hle⟩ := hle_fn hh hh_mem hε
  exact ⟨P, fun j : Fin P ↦ φ j.1, fun j ↦ hin j.1, fun j ↦ hout j.1,
    fun j ↦ hΦ_mem j.1, c, hle⟩

/-- **Universal Countable Neural Network Basis Sequence (`\Cref{thm:UAT}`, strict inequality for
`h ≠ 0`)**: there exists a single fixed countable sequence `φ : ℕ → NeuralNetwork.ANN` of
`Real.sigmoid`-activated basis functions with `(φ j).inDim = d` and `(φ j).outDim = m`
(independent of `K`, `μ`, `h`, and `ε`) such that on every compact `K` with finite measure `μ`
concentrated on `K`, for every continuous `h : K → ℝ^m` with `0 < ‖hh_mem.toLp h‖` and `ε > 0`,
there exist `0 < P` and `c : Fin P → ℝ` with
`‖hh_mem.toLp h - linearComb (fun j : Fin P ↦ (hΦ_mem j.1).toLp _) c‖ < ε * ‖hh_mem.toLp h‖`. -/
theorem exists_universal_annBasis_l2_approx_lt (d m : ℕ) :
    ∃ (φ : ℕ → ANN) (hin : ∀ j, (φ j).inDim = d) (hout : ∀ j, (φ j).outDim = m),
      ∀ {K : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
        [IsFiniteMeasure μ],
        IsCompact K → μ Kᶜ = 0 →
        ∃ (hΦ_mem : ∀ j : ℕ, MemLp (annBasisRealizeSeq φ Real.sigmoid hin hout j) 2 μ),
          ∀ {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)},
            ContinuousOn h K → ∀ (hh_mem : MemLp h 2 μ), 0 < ‖hh_mem.toLp h‖ →
            ∀ {ε : ℝ}, 0 < ε →
            ∃ (P : ℕ) (c : Fin P → ℝ), 0 < P ∧
              ‖hh_mem.toLp h - linearComb (fun j : Fin P ↦ (hΦ_mem j.1).toLp _) c‖ <
                ε * ‖hh_mem.toLp h‖ := by
  obtain ⟨φ, hin, hout, hmain⟩ := exists_universal_annBasis_l2_approx_le d m
  refine ⟨φ, hin, hout, fun {K} {μ} _ hK hsupp ↦ ?_⟩
  obtain ⟨hΦ_mem, hle_fn⟩ := hmain hK hsupp
  refine ⟨hΦ_mem, fun {h} hh hh_mem hh_pos {ε} hε ↦ ?_⟩
  obtain ⟨P, c, hP_pos, hle⟩ := hle_fn hh hh_mem (half_pos hε)
  exact ⟨P, c, hP_pos, hle.trans_lt (by nlinarith)⟩

/-- **Universal Function Space Approximation (`\Cref{thm:UAT}`, countable basis sequence
form)**: for every compact `K ⊆ EuclideanSpace ℝ (Fin d)`, finite Borel measure `μ` concentrated
on `K`, continuous function `h : K → ℝ^m` with `0 < ‖hh_mem.toLp h‖`, and `ε > 0`, there exist a
countable sequence of `Real.sigmoid`-activated neural network basis functions `φ : ℕ → ANN`, a
positive integer `0 < P`, and coefficients `c : Fin P → ℝ` such that
`‖hh_mem.toLp h - linearComb (fun j : Fin P ↦ (hΦ_mem j.1).toLp _) c‖ < ε * ‖hh_mem.toLp h‖`. -/
theorem exists_annBasisSeq_l2_approx_lt {d m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hK : IsCompact K) (hsupp : μ Kᶜ = 0)
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hh : ContinuousOn h K) (hh_mem : MemLp h 2 μ) (hh_pos : 0 < ‖hh_mem.toLp h‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : ℕ → ANN) (hin : ∀ j, (φ j).inDim = d) (hout : ∀ j, (φ j).outDim = m)
      (hΦ_mem : ∀ j : ℕ, MemLp (annBasisRealizeSeq φ Real.sigmoid hin hout j) 2 μ)
      (P : ℕ) (c : Fin P → ℝ),
      0 < P ∧
      ‖hh_mem.toLp h - linearComb (fun j : Fin P ↦ (hΦ_mem j.1).toLp _) c‖ <
        ε * ‖hh_mem.toLp h‖ := by
  obtain ⟨φ, hin, hout, hmain⟩ := exists_universal_annBasis_l2_approx_lt d m
  obtain ⟨hΦ_mem, hlt_fn⟩ := hmain hK hsupp
  exact ⟨φ, hin, hout, hΦ_mem, hlt_fn hh hh_mem hh_pos hε⟩

/-- **Universal Function Space Approximation (`\Cref{thm:UAT}`, strict inequality for `h ≠ 0`)**:
under the hypotheses of `exists_annBasis_l2_approx_le`, whenever `0 < ‖hh_mem.toLp h‖`, there
exist a positive integer `0 < P`, `Real.sigmoid`-activated neural basis networks
`φ : Fin P → NeuralNetwork.ANN`, and coefficients `c : Fin P → ℝ` such that
`‖hh_mem.toLp h - linearComb Φ c‖ < ε * ‖hh_mem.toLp h‖`. -/
theorem exists_annBasis_l2_approx_lt {d m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hK : IsCompact K) (hsupp : μ Kᶜ = 0)
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hh : ContinuousOn h K) (hh_mem : MemLp h 2 μ) (hh_pos : 0 < ‖hh_mem.toLp h‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : ℕ) (φ : Fin P → ANN) (hin : ∀ j, (φ j).inDim = d) (hout : ∀ j, (φ j).outDim = m)
      (hΦ_mem : ∀ j, MemLp (annBasisRealize φ Real.sigmoid hin hout j) 2 μ)
      (c : Fin P → ℝ),
      0 < P ∧
      ‖hh_mem.toLp h - linearComb (fun j ↦ (hΦ_mem j).toLp _) c‖ < ε * ‖hh_mem.toLp h‖ := by
  obtain ⟨φ, hin, hout, hΦ_mem, P, c, hP_pos, hlt⟩ :=
    exists_annBasisSeq_l2_approx_lt hK hsupp hh hh_mem hh_pos hε
  exact ⟨P, fun j : Fin P ↦ φ j.1, fun j ↦ hin j.1, fun j ↦ hout j.1,
    fun j ↦ hΦ_mem j.1, c, hP_pos, hlt⟩

private lemma stateTime_memLp_and_comb_eq {n m P : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (φ : Fin P → ANN) (hin : ∀ j, (φ j).inDim = n + 1) (hout : ∀ j, (φ j).outDim = m)
    (hΦ_mem : ∀ j, MemLp (annBasisRealize φ Real.sigmoid hin hout j) 2 μ)
    (c : Fin P → ℝ) :
    ∃ hΦ_st : ∀ j, MemLp (fun z ↦ annStateTimeBasis φ Real.sigmoid hin hout j
        (OptimalControl.unpackStateTime z).1 (OptimalControl.unpackStateTime z).2) 2 μ,
      linearComb (fun j ↦ (hΦ_st j).toLp _) c = linearComb (fun j ↦ (hΦ_mem j).toLp _) c := by
  have heq : ∀ j : Fin P,
      (fun z ↦ annStateTimeBasis φ Real.sigmoid hin hout j
        (OptimalControl.unpackStateTime z).1 (OptimalControl.unpackStateTime z).2) =
      annBasisRealize φ Real.sigmoid hin hout j := fun j ↦ by
    ext z; rw [annStateTimeBasis_apply, OptimalControl.packStateTime_unpackStateTime]
  have hΦ_st : ∀ j : Fin P, MemLp (fun z ↦ annStateTimeBasis φ Real.sigmoid hin hout j
      (OptimalControl.unpackStateTime z).1 (OptimalControl.unpackStateTime z).2) 2 μ :=
    fun j ↦ (heq j).symm ▸ hΦ_mem j
  refine ⟨hΦ_st, ?_⟩
  congr 1; ext j
  filter_upwards [(hΦ_st j).coeFn_toLp, (hΦ_mem j).coeFn_toLp] with z hz1 hz2
  rw [hz1, hz2]; exact congrFun (heq j) z

private lemma continuousOn_packPolicy_cyl {n m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : ContinuousOn (Function.uncurry u) (K ×ˢ Set.Icc 0 T)) :
    ContinuousOn (OptimalControl.packPolicy u)
      (OptimalControl.homeomorphStateTime n '' (K ×ˢ Set.Icc 0 T)) :=
  hu.comp OptimalControl.continuous_unpackStateTime.continuousOn fun z hz ↦ by
    rcases hz with ⟨⟨x, t⟩, hxt, rfl⟩; simpa using hxt

/-- **Universal State-Time Control Policy Approximation (`\Cref{thm:UAT}` for feedback policies
with a fixed countable basis sequence)**: there exists a single fixed countable sequence
`φ : ℕ → NeuralNetwork.ANN` of `Real.sigmoid`-activated networks with `(φ j).inDim = n + 1` and
`(φ j).outDim = m` such that on any compact state-time cylinder
`OptimalControl.homeomorphStateTime n '' (K ×ˢ Set.Icc 0 T)`, every continuous feedback control
policy `u` with nonzero `L²(μ)` norm is approximated within `< ε * ‖u‖_{L²(μ)}` by a linear
combination of `P > 0` state-time basis functions `annStateTimeBasisSeq`. -/
theorem exists_universal_annStateTimeBasis_l2_approx_lt (n m : ℕ) :
    ∃ (φ : ℕ → ANN) (hin : ∀ j, (φ j).inDim = n + 1) (hout : ∀ j, (φ j).outDim = m),
      ∀ {K : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
        {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [IsFiniteMeasure μ],
        IsCompact K →
        μ (OptimalControl.homeomorphStateTime n '' (K ×ˢ Set.Icc 0 T))ᶜ = 0 →
        ∃ (hΦ_mem : ∀ j : ℕ, MemLp (fun z ↦ annStateTimeBasisSeq φ Real.sigmoid hin hout j
          (OptimalControl.unpackStateTime z).1 (OptimalControl.unpackStateTime z).2) 2 μ),
          ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)},
            ContinuousOn (Function.uncurry u) (K ×ˢ Set.Icc 0 T) →
            ∀ (hu_mem : MemLp (OptimalControl.packPolicy u) 2 μ),
              0 < ‖hu_mem.toLp (OptimalControl.packPolicy u)‖ →
              ∀ {ε : ℝ}, 0 < ε →
              ∃ (P : ℕ) (c : Fin P → ℝ), 0 < P ∧
                ‖hu_mem.toLp (OptimalControl.packPolicy u) -
                  linearComb (fun j : Fin P ↦ (hΦ_mem j.1).toLp _) c‖ <
                  ε * ‖hu_mem.toLp (OptimalControl.packPolicy u)‖ := by
  obtain ⟨φ, hin, hout, hmain⟩ := exists_universal_annBasis_l2_approx_lt (n + 1) m
  refine ⟨φ, hin, hout, fun {K} {T} {μ} _ hK hsupp ↦ ?_⟩
  have hK_cyl : IsCompact (OptimalControl.homeomorphStateTime n '' (K ×ˢ Set.Icc 0 T)) :=
    (hK.prod isCompact_Icc).image (OptimalControl.homeomorphStateTime n).continuous
  obtain ⟨hΦ_mem, hlt_fn⟩ := hmain hK_cyl hsupp
  have heq : ∀ j : ℕ,
      (fun z ↦ annStateTimeBasisSeq φ Real.sigmoid hin hout j
        (OptimalControl.unpackStateTime z).1 (OptimalControl.unpackStateTime z).2) =
      annBasisRealizeSeq φ Real.sigmoid hin hout j := fun j ↦ by
    ext z; rw [annStateTimeBasisSeq_apply, OptimalControl.packStateTime_unpackStateTime]
  have hΦ_st : ∀ j : ℕ, MemLp (fun z ↦ annStateTimeBasisSeq φ Real.sigmoid hin hout j
      (OptimalControl.unpackStateTime z).1 (OptimalControl.unpackStateTime z).2) 2 μ :=
    fun j ↦ (heq j).symm ▸ hΦ_mem j
  refine ⟨hΦ_st, fun {u} hu hu_mem hu_pos {ε} hε ↦ ?_⟩
  obtain ⟨P, c, hP_pos, hlt⟩ := hlt_fn (continuousOn_packPolicy_cyl hu) hu_mem hu_pos hε
  have hcomb_eq : linearComb (fun j : Fin P ↦ (hΦ_st j.1).toLp _) c =
      linearComb (fun j : Fin P ↦ (hΦ_mem j.1).toLp _) c := by
    congr 1; ext j
    filter_upwards [(hΦ_st j.1).coeFn_toLp, (hΦ_mem j.1).coeFn_toLp] with z hz1 hz2
    rw [hz1, hz2]; exact congrFun (heq j.1) z
  refine ⟨P, c, hP_pos, ?_⟩
  rw [hcomb_eq]
  exact hlt

/-- **State-time control policy universal approximation (`\Cref{thm:UAT}` for feedback policies)**:
on any compact state-time cylinder `OptimalControl.homeomorphStateTime n '' (K ×ˢ Set.Icc 0 T)` in
`EuclideanSpace ℝ (Fin (n + 1))`, every continuous feedback control policy `u` with nonzero
`L²(μ)` norm is approximated within `< ε * ‖u‖_{L²(μ)}` by a linear combination of `P > 0`
`Real.sigmoid`-activated state-time neural basis functions `annStateTimeBasis`. -/
theorem exists_annStateTimeBasis_l2_approx_lt {n m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [IsFiniteMeasure μ]
    (hK : IsCompact K)
    (hsupp : μ (OptimalControl.homeomorphStateTime n '' (K ×ˢ Set.Icc 0 T))ᶜ = 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : ContinuousOn (Function.uncurry u) (K ×ˢ Set.Icc 0 T))
    (hu_mem : MemLp (OptimalControl.packPolicy u) 2 μ)
    (hu_pos : 0 < ‖hu_mem.toLp (OptimalControl.packPolicy u)‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : ℕ) (φ : Fin P → ANN) (hin : ∀ j, (φ j).inDim = n + 1) (hout : ∀ j, (φ j).outDim = m)
      (hΦ_mem : ∀ j, MemLp (fun z ↦ annStateTimeBasis φ Real.sigmoid hin hout j
        (OptimalControl.unpackStateTime z).1 (OptimalControl.unpackStateTime z).2) 2 μ)
      (c : Fin P → ℝ),
      0 < P ∧
      ‖hu_mem.toLp (OptimalControl.packPolicy u) -
        linearComb (fun j ↦ (hΦ_mem j).toLp _) c‖ <
        ε * ‖hu_mem.toLp (OptimalControl.packPolicy u)‖ := by
  have hK_cyl : IsCompact (OptimalControl.homeomorphStateTime n '' (K ×ˢ Set.Icc 0 T)) :=
    (hK.prod isCompact_Icc).image (OptimalControl.homeomorphStateTime n).continuous
  obtain ⟨P, φ, hin, hout, hΦ_mem, c, hP_pos, hlt⟩ :=
    exists_annBasis_l2_approx_lt hK_cyl hsupp (continuousOn_packPolicy_cyl hu) hu_mem hu_pos hε
  obtain ⟨hΦ_st, hcomb_eq⟩ := stateTime_memLp_and_comb_eq φ hin hout hΦ_mem c
  refine ⟨P, φ, hin, hout, hΦ_st, c, hP_pos, ?_⟩
  rw [hcomb_eq]
  exact hlt

end L2Approximation

/-! ### Non-Vacuity Witness -/

section Witness

private lemma witness_const_one_norm_pos
    (hh_mem : MemLp (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (!₂[1] : EuclideanSpace ℝ (Fin 1)))
      2 (Measure.dirac 0)) :
    0 < ‖hh_mem.toLp (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (!₂[1] : EuclideanSpace ℝ (Fin 1)))‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  have hae : (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1))) =ᵐ[Measure.dirac 0]
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (!₂[1] : EuclideanSpace ℝ (Fin 1))) := by
    filter_upwards [hh_mem.coeFn_toLp,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 2 (Measure.dirac 0)] with x hx1 hx2
    rw [h0] at hx1; rw [Pi.zero_apply] at hx2; rw [← hx2, ← hx1]
  have h0' := (ae_dirac_iff (measurableSet_eq_fun measurable_const measurable_const)).mp hae
  have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0'
  simp at hv

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` with Dirac measure at `0`:
approximates the nonzero constant target `h(x) = 1` within relative error `< 1 / 2` in `L²(δ₀)`
using `Real.sigmoid`-activated Function Encoder neural basis functions. -/
theorem exists_annBasis_l2_approx_witness :
    let K : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ !₂[1]
    have hh_mem : MemLp h 2 μ := memLp_dirac (by simp [h])
    μ Kᶜ = 0 ∧
    ∃ (P : ℕ) (φ : Fin P → ANN) (hin : ∀ j, (φ j).inDim = 1) (hout : ∀ j, (φ j).outDim = 1)
      (hΦ_mem : ∀ j, MemLp (annBasisRealize φ Real.sigmoid hin hout j) 2 μ)
      (c : Fin P → ℝ),
      0 < ‖hh_mem.toLp h‖ ∧
      ‖hh_mem.toLp h - linearComb (fun j ↦ (hΦ_mem j).toLp _) c‖ <
        (1 / 2 : ℝ) * ‖hh_mem.toLp h‖ := by
  intro K μ h hh_mem
  have hh_pos : 0 < ‖hh_mem.toLp h‖ := witness_const_one_norm_pos hh_mem
  have hsupp : μ Kᶜ = 0 := by simp [μ, K]
  obtain ⟨P, φ, hin, hout, hΦ_mem, c, _, hlt⟩ :=
    exists_annBasis_l2_approx_lt isCompact_singleton hsupp continuousOn_const
      hh_mem hh_pos (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨hsupp, P, φ, hin, hout, hΦ_mem, c, hh_pos, hlt⟩

/-- Concrete non-vacuity witness for the universal countable neural network basis sequence
`exists_universal_annBasis_l2_approx_lt` on `EuclideanSpace ℝ (Fin 1)` with Dirac measure `δ₀`. -/
theorem exists_universal_annBasis_l2_approx_witness :
    let K : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ !₂[1]
    have hh_mem : MemLp h 2 μ := memLp_dirac (by simp [h])
    μ Kᶜ = 0 ∧
    ∃ (φ : ℕ → ANN) (hin : ∀ j, (φ j).inDim = 1) (hout : ∀ j, (φ j).outDim = 1)
      (hΦ_mem : ∀ j : ℕ, MemLp (annBasisRealizeSeq φ Real.sigmoid hin hout j) 2 μ)
      (P : ℕ) (c : Fin P → ℝ),
      0 < P ∧ 0 < ‖hh_mem.toLp h‖ ∧
      ‖hh_mem.toLp h - linearComb (fun j : Fin P ↦ (hΦ_mem j.1).toLp _) c‖ <
        (1 / 2 : ℝ) * ‖hh_mem.toLp h‖ := by
  intro K μ h hh_mem
  have hh_pos : 0 < ‖hh_mem.toLp h‖ := witness_const_one_norm_pos hh_mem
  have hsupp : μ Kᶜ = 0 := by simp [μ, K]
  obtain ⟨φ, hin, hout, hmain⟩ := exists_universal_annBasis_l2_approx_lt 1 1
  obtain ⟨hΦ_mem, hlt_fn⟩ := hmain isCompact_singleton hsupp
  obtain ⟨P, c, hP_pos, hlt⟩ :=
    hlt_fn continuousOn_const hh_mem hh_pos (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨hsupp, φ, hin, hout, hΦ_mem, P, c, hP_pos, hh_pos, hlt⟩

/-- Compiling counterexample at `h = 0` showing that the strict inequality
`‖h - ∑_{j=1}^P c_j φ_j‖_ℋ < ε ‖h‖_ℋ` in `\Cref{thm:UAT}` (`arXiv:2509.18404` (`2026-03-11`),
Section 2, L201-205) requires `h ≠ 0` in `ℋ = L²(K, μ)`. -/
theorem not_strict_annBasis_l2_approx_at_zero :
    let K : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
    have hh_mem : MemLp h 2 μ := memLp_dirac (by simp [h])
    μ Kᶜ = 0 ∧
    ∀ (P : ℕ) (φ : Fin P → ANN) (hin : ∀ j, (φ j).inDim = 1) (hout : ∀ j, (φ j).outDim = 1)
      (hΦ_mem : ∀ j, MemLp (annBasisRealize φ Real.sigmoid hin hout j) 2 μ)
      (c : Fin P → ℝ),
      ¬ (‖hh_mem.toLp h - linearComb (fun j ↦ (hΦ_mem j).toLp _) c‖ <
          (1 / 2 : ℝ) * ‖hh_mem.toLp h‖) := by
  intro K μ h hh_mem
  refine ⟨by simp [μ, K], fun P φ hin hout hΦ_mem c hlt ↦ ?_⟩
  have hzero : hh_mem.toLp h = 0 := by
    ext1
    filter_upwards [hh_mem.coeFn_toLp, Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 2 μ] with x hx1 hx2
    rw [hx1, hx2]
  rw [hzero, norm_zero, mul_zero] at hlt
  exact not_lt_of_ge (norm_nonneg _) hlt

end Witness

end FunctionEncoder

end Papers.arxiv_2509_18404
