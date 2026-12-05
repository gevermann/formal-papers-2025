module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina López Amado, Tassilo Schwarz, Yu
   Tian, Renaud Lambiotte, "Complex-Weighted Convolutional Networks: Provable Expressiveness via
   Complex Diffusion", arXiv:2511.13937 (v1), https://arxiv.org/abs/2511.13937. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13937.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# CWCN Diffusion Specialization and Edge-Weight MLP Universality

This module establishes the specialization of Complex-Weighted Convolutional Network (CWCN)
dynamics to continuous and discrete complex random walk diffusion (`main.tex:186`, Eqs. `(5)`–`(6)`)
and proves Proposition 1 (Section 4.2 / Appendix B, `main.tex:221-228`, `737-748`): any
Hermitian complex edge-weight matrix supported on a finite graph `H` with pairwise distinct
incident node-pair features can be arbitrarily well approximated by an edge-weight multilayer
perceptron (MLP) with any continuous non-polynomial activation (including `Real.tanh`), together
with a concrete 2-node counterexample showing that the literal `i > j` concatenation order in
`main.tex:212` breaks Hermitian symmetry.

## Main declarations

* `Papers.arxiv_2511_13937.ComplexWeightedGraph.cwcnDiffusionODE_spec_id`,
  `Papers.arxiv_2511_13937.ComplexWeightedGraph.cwcnLayerStep_spec_id`: specialization of
  continuous and discrete CWCN layers to `(σ, M₁, M₂) = (id, 1, 1)`.
* `Papers.arxiv_2511_13937.exists_contDiff_extend_of_finite`: smooth bump-function extension of
  any vector-valued map from a finite subset `S ⊆ EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2511_13937.exists_mlp_approx_hermitian_weights`,
  `Papers.arxiv_2511_13937.not_isPolynomialFun_tanh`,
  `Papers.arxiv_2511_13937.exists_tanh_mlp_approx_hermitian_weights`: universal approximation of
  Hermitian edge weights by MLPs with continuous non-polynomial activations and `Real.tanh`.
* `Papers.arxiv_2511_13937.exists_mlp_approx_hermitian_weights_raw`,
  `Papers.arxiv_2511_13937.counterexample_raw_phi_not_hermitian`: universal approximation and
  non-Hermitian counterexample for the literal Eq. (9) predictor `edgeWeightPredictorRaw`.

## Source correspondence

* Section 4.1 (`main.tex:181-190`, Eqs. `(5)`–`(6)`):
  `ComplexWeightedGraph.cwcnDiffusionODE_spec_id`, `ComplexWeightedGraph.cwcnLayerStep_spec_id`.
* Section 4.2 (`main.tex:201-228`, Eq. (9), Proposition 1) and Appendix B (`main.tex:736-748`):
  `exists_contDiff_extend_of_finite`, `exists_mlp_approx_hermitian_weights`,
  `exists_mlp_approx_hermitian_weights_raw`, `counterexample_raw_phi_not_hermitian`.
* Appendix C (`main.tex:778`, Table 2): `not_isPolynomialFun_tanh`,
  `exists_tanh_mlp_approx_hermitian_weights`.
-/

public section

namespace Papers.arxiv_2511_13937

open Complex Matrix SimpleGraph
open scoped ContDiff

/-! ### 1. CWCN Specialization to Complex Random Walks (`main.tex:186`) -/

namespace ComplexWeightedGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Setting `σ = id`, `M₁ = 1`, and `M₂ = I` in the continuous CWCN evolution recovers the
continuous-time complex random walk generator `-L_rw X`. -/
theorem cwcnDiffusionODE_spec_id (G : ComplexWeightedGraph V) {f : ℕ}
    (X : Matrix V (Fin f) ℂ) :
    G.cwcnDiffusionODE id 1 1 X = -G.rwLaplacian * X := by
  rw [cwcnDiffusionODE_def, id_eq, one_smul, Matrix.mul_one, Matrix.neg_mul]

/-- Setting `σ = id`, `M₁ = 1`, and `M₂ = I` in the discrete CWCN layer update recovers the
unit-timestep complex random walk step `P X`. -/
theorem cwcnLayerStep_spec_id (G : ComplexWeightedGraph V) {f : ℕ}
    (X : Matrix V (Fin f) ℂ) :
    G.cwcnLayerStep id 1 1 X = G.complexRandomWalkStep X := by
  rw [cwcnLayerStep_def, id_eq, one_smul, Matrix.mul_one, rwLaplacian_def,
    complexRandomWalkStep_def, Matrix.sub_mul, Matrix.one_mul, sub_sub_cancel]

end ComplexWeightedGraph

/-! ### 2. Smooth Bump-Function Extension on Finite Subsets (`main.tex:743-746`) -/

private noncomputable def sepRadius {E : Type*} [PseudoMetricSpace E]
    (T : Finset E) : ℝ :=
  if h : T.offDiag.Nonempty then
    (T.offDiag.inf' h fun p ↦ dist p.1 p.2) / 2
  else
    1

private lemma sepRadius_pos {E : Type*} [MetricSpace E] (T : Finset E) :
    0 < sepRadius T := by
  unfold sepRadius
  split_ifs with h
  · refine half_pos ((Finset.lt_inf'_iff h).mpr fun p hp ↦ ?_)
    exact dist_pos.mpr (Finset.mem_offDiag.mp hp).2.2
  · exact zero_lt_one

private lemma sepRadius_lt_dist {E : Type*} [MetricSpace E] {T : Finset E}
    {s s' : E} (hs : s ∈ T) (hs' : s' ∈ T) (hne : s' ≠ s) :
    sepRadius T < dist s' s := by
  have hmem : (s', s) ∈ T.offDiag := Finset.mem_offDiag.mpr ⟨hs', hs, hne⟩
  have hne_off : T.offDiag.Nonempty := ⟨(s', s), hmem⟩
  have hinf : (T.offDiag.inf' hne_off fun p ↦ dist p.1 p.2) ≤ dist s' s :=
    Finset.inf'_le (fun p : E × E ↦ dist p.1 p.2) hmem
  have hpos : 0 < sepRadius T := sepRadius_pos T
  have hrad : sepRadius T = (T.offDiag.inf' hne_off fun p ↦ dist p.1 p.2) / 2 := by
    simp [sepRadius, hne_off]
  linarith

private noncomputable def bumpAt {d : ℕ} (r : ℝ) (hr : 0 < r) (s : EuclideanSpace ℝ (Fin d)) :
    ContDiffBump s where
  rIn := r / 2
  rOut := r
  rIn_pos := half_pos hr
  rIn_lt_rOut := half_lt_self hr

private lemma bumpAt_self {d : ℕ} (r : ℝ) (hr : 0 < r) (s : EuclideanSpace ℝ (Fin d)) :
    bumpAt r hr s s = 1 :=
  (bumpAt r hr s).one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)

private lemma bumpAt_eq_zero_of_le_dist {d : ℕ} (r : ℝ) (hr : 0 < r)
    {s x : EuclideanSpace ℝ (Fin d)} (hx : r ≤ dist x s) :
    bumpAt r hr s x = 0 :=
  (bumpAt r hr s).zero_of_le_dist hx

/-- Any function `g : EuclideanSpace ℝ (Fin d) → (Fin ℓ → ℝ)` agrees on a finite set `S` with
some smooth (`ContDiff ℝ ∞`) map `F : EuclideanSpace ℝ (Fin d) → (Fin ℓ → ℝ)`. -/
theorem exists_contDiff_extend_of_finite {d ℓ : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin d))) (hS : S.Finite)
    (g : EuclideanSpace ℝ (Fin d) → (Fin ℓ → ℝ)) :
    ∃ F : EuclideanSpace ℝ (Fin d) → (Fin ℓ → ℝ),
      ContDiff ℝ ∞ F ∧ ∀ x ∈ S, F x = g x := by
  classical
  let T : Finset (EuclideanSpace ℝ (Fin d)) := hS.toFinset
  let r : ℝ := sepRadius T
  have hr : 0 < r := sepRadius_pos T
  let F : EuclideanSpace ℝ (Fin d) → (Fin ℓ → ℝ) :=
    fun x ↦ ∑ s ∈ T, bumpAt r hr s x • g s
  refine ⟨F, ?_, fun x hx ↦ ?_⟩
  · refine contDiff_pi.mpr fun j ↦ ?_
    have hcomp : (fun x ↦ F x j) = fun x ↦ ∑ s ∈ T, bumpAt r hr s x * g s j := by
      ext x
      simp [F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hcomp]
    refine ContDiff.sum fun s _ ↦ ?_
    exact (bumpAt r hr s).contDiff.mul contDiff_const
  · have hxT : x ∈ T := hS.mem_toFinset.mpr hx
    dsimp only [F]
    rw [Finset.sum_eq_single x]
    · rw [bumpAt_self r hr x, one_smul]
    · intro s hs hne
      have hdist : r ≤ dist x s := (sepRadius_lt_dist hs hxT hne.symm).le
      rw [bumpAt_eq_zero_of_le_dist r hr hdist, zero_smul]
    · intro hnot
      exact False.elim (hnot hxT)

/-! ### 3. Edge-Weight MLP Universality (`main.tex:221-228`, `737-748`) -/

private noncomputable def edgeFeatEuclid {n f : ℕ} (X : Matrix (Fin n) (Fin f) ℂ) (i j : Fin n) :
    EuclideanSpace ℝ (Fin (2 * (2 * f))) :=
  WithLp.toLp 2 (concatFeature (complexToRealFeature X i) (complexToRealFeature X j))

private def complexToRealPair (z : ℂ) : Fin 2 → ℝ :=
  ![z.re, z.im]

@[simp]
private lemma realPairToComplex_complexToRealPair (z : ℂ) :
    realPairToComplex (complexToRealPair z) = z := by
  apply Complex.ext
  · simp [complexToRealPair]
  · simp [complexToRealPair]

private lemma norm_realPairToComplex_sub (y₁ y₂ : Fin 2 → ℝ) :
    ‖realPairToComplex y₁ - realPairToComplex y₂‖ =
      ‖(WithLp.toLp 2 y₁ : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 y₂‖ := by
  have hsq1 : ‖realPairToComplex y₁ - realPairToComplex y₂‖ ^ 2 =
      (y₁ 0 - y₂ 0) ^ 2 + (y₁ 1 - y₂ 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  have hsq2 : ‖(WithLp.toLp 2 y₁ : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 y₂‖ ^ 2 =
      (y₁ 0 - y₂ 0) ^ 2 + (y₁ 1 - y₂ 1) ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (realPairToComplex y₁ - realPairToComplex y₂),
    norm_nonneg ((WithLp.toLp 2 y₁ : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 y₂)]

private lemma exists_mlp_approx_edge_values {n f : ℕ}
    (H : SimpleGraph (Fin n)) (X : Matrix (Fin n) (Fin f) ℂ)
    (hdiv : ∀ i₁ j₁ i₂ j₂ : Fin n, H.Adj i₁ j₁ → H.Adj i₂ j₂ → (i₁, j₁) ≠ (i₂, j₂) →
      concatFeature (complexToRealFeature X i₁) (complexToRealFeature X j₁) ≠
        concatFeature (complexToRealFeature X i₂) (complexToRealFeature X j₂))
    {act : ℝ → ℝ} (hact_cont : Continuous act)
    (hact_not_poly : ¬ NeuralNetwork.IsPolynomialFun act)
    (Z : Fin n → Fin n → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ_mlp : NeuralNetwork.ANN) (hin : Φ_mlp.inDim = 2 * (2 * f)) (hout : Φ_mlp.outDim = 2),
      ∀ i j : Fin n, H.Adj i j →
        ‖realPairToComplex
            (Φ_mlp.realizeAt act hin hout
              (concatFeature (complexToRealFeature X i) (complexToRealFeature X j))) -
          Z i j‖ < ε := by
  classical
  let edgePairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ H.Adj p.1 p.2
  have hinj : ∀ p₁ ∈ edgePairs, ∀ p₂ ∈ edgePairs,
      edgeFeatEuclid X p₁.1 p₁.2 = edgeFeatEuclid X p₂.1 p₂.2 → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    have hadj₁ : H.Adj p₁.1 p₁.2 := (Finset.mem_filter.mp hp₁).2
    have hadj₂ : H.Adj p₂.1 p₂.2 := (Finset.mem_filter.mp hp₂).2
    exact hdiv p₁.1 p₁.2 p₂.1 p₂.2 hadj₁ hadj₂ hne (congrArg WithLp.ofLp heq)
  let g : EuclideanSpace ℝ (Fin (2 * (2 * f))) → (Fin 2 → ℝ) := fun x ↦
    if h : ∃ p ∈ edgePairs, edgeFeatEuclid X p.1 p.2 = x then
      complexToRealPair (Z (Classical.choose h).1 (Classical.choose h).2)
    else
      0
  have hg_edge : ∀ i j : Fin n, H.Adj i j →
      g (edgeFeatEuclid X i j) = complexToRealPair (Z i j) := by
    intro i j hadj
    have hmem : (i, j) ∈ edgePairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
    have hex : ∃ p ∈ edgePairs, edgeFeatEuclid X p.1 p.2 = edgeFeatEuclid X i j :=
      ⟨(i, j), hmem, rfl⟩
    have hg_eq : g (edgeFeatEuclid X i j) =
        complexToRealPair (Z (Classical.choose hex).1 (Classical.choose hex).2) := by
      dsimp only [g]
      split_ifs
      rfl
    have hchoose_mem : Classical.choose hex ∈ edgePairs := (Classical.choose_spec hex).1
    have hchoose_eq : edgeFeatEuclid X (Classical.choose hex).1 (Classical.choose hex).2 =
        edgeFeatEuclid X i j := (Classical.choose_spec hex).2
    have hp_eq : Classical.choose hex = (i, j) := hinj _ hchoose_mem (i, j) hmem hchoose_eq
    rw [hg_eq, hp_eq]
  let S : Set (EuclideanSpace ℝ (Fin (2 * (2 * f)))) :=
    (edgePairs.image fun p ↦ edgeFeatEuclid X p.1 p.2 :
      Set (EuclideanSpace ℝ (Fin (2 * (2 * f)))))
  have hS : S.Finite := Finset.finite_toSet _
  obtain ⟨F, hF_smooth, hF_eq⟩ := exists_contDiff_extend_of_finite S hS g
  have hF_cont : Continuous F := hF_smooth.continuous
  obtain ⟨N, W₁, b₁, W₂, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayerMulti_approx_compact_of_not_polynomial
      hact_cont hact_not_poly (ℓ := 2) (K := S) (f := F) hS.isCompact
      (fun r ↦ ((continuous_apply r).comp hF_cont).continuousOn) hε
  refine ⟨NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂, rfl, rfl, fun i j hadj ↦ ?_⟩
  have hxS : edgeFeatEuclid X i j ∈ S := by
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, j), ?_, rfl⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
  have hFx : F (edgeFeatEuclid X i j) = complexToRealPair (Z i j) :=
    (hF_eq _ hxS).trans (hg_edge i j hadj)
  have hZ_eq : realPairToComplex (F (edgeFeatEuclid X i j)) = Z i j := by
    rw [hFx, realPairToComplex_complexToRealPair]
  rw [← hZ_eq]
  calc
    ‖realPairToComplex
        ((NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realizeAt act rfl rfl
          (concatFeature (complexToRealFeature X i) (complexToRealFeature X j))) -
      realPairToComplex (F (edgeFeatEuclid X i j))‖
    _ = ‖realPairToComplex
          ((NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize act
            (edgeFeatEuclid X i j).ofLp) -
        realPairToComplex (F (edgeFeatEuclid X i j))‖ := rfl
    _ = ‖(WithLp.toLp 2
          ((NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize act
            (edgeFeatEuclid X i j).ofLp) : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 (F (edgeFeatEuclid X i j))‖ := norm_realPairToComplex_sub _ _
    _ < ε := (happrox (edgeFeatEuclid X i j) hxS).1

/-- If `H` is a finite simple graph, incident edge feature concatenations `[x_i || x_j]` are
pairwise distinct across directed edges `(i, j)` of `H`, and `act : ℝ → ℝ` is continuous and
non-polynomial, then the Hermitian edge-weight predictor `edgeWeightPredictor` can uniformly
approximate any Hermitian complex weight matrix `W` supported on `H` within any `ε > 0`. -/
theorem exists_mlp_approx_hermitian_weights {n f : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (X : Matrix (Fin n) (Fin f) ℂ)
    (hdiv : ∀ i₁ j₁ i₂ j₂ : Fin n, H.Adj i₁ j₁ → H.Adj i₂ j₂ → (i₁, j₁) ≠ (i₂, j₂) →
      concatFeature (complexToRealFeature X i₁) (complexToRealFeature X j₁) ≠
        concatFeature (complexToRealFeature X i₂) (complexToRealFeature X j₂))
    {act : ℝ → ℝ} (hact_cont : Continuous act)
    (hact_not_poly : ¬ NeuralNetwork.IsPolynomialFun act)
    (W : Matrix (Fin n) (Fin n) ℂ) (hW_herm : W.IsHermitian)
    (hW_supp : ∀ i j : Fin n, ¬ H.Adj i j → W i j = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ_mlp : NeuralNetwork.ANN) (hin : Φ_mlp.inDim = 2 * (2 * f)) (hout : Φ_mlp.outDim = 2),
      ∀ i j : Fin n, ‖edgeWeightPredictor H Φ_mlp hin hout act X i j - W i j‖ < ε := by
  obtain ⟨Φ_mlp, hin, hout, happrox⟩ :=
    exists_mlp_approx_edge_values H X hdiv hact_cont hact_not_poly (fun i j ↦ W i j) hε
  refine ⟨Φ_mlp, hin, hout, fun i j ↦ ?_⟩
  rw [edgeWeightPredictor_def]
  by_cases hadj : H.Adj i j
  · simp only [hadj, ↓reduceIte]
    split_ifs with hij
    · exact happrox i j hadj
    · have hW_ij : W i j = starRingEnd ℂ (W j i) :=
        (congrFun (congrFun hW_herm i) j).symm
      rw [hW_ij, ← map_sub, Complex.norm_conj]
      exact happrox j i hadj.symm
  · simp [hadj, hW_supp i j hadj, hε]

/-- Hyperbolic tangent `Real.tanh` is not a polynomial function. -/
theorem not_isPolynomialFun_tanh : ¬ NeuralNetwork.IsPolynomialFun Real.tanh := by
  rintro ⟨p, hp⟩
  have htanh_bound : ∀ x : ℝ, |Real.tanh x| ≤ 1 := fun x ↦ by
    have hcosh_pos : 0 < Real.cosh x := Real.cosh_pos x
    have h1 : -Real.cosh x ≤ Real.sinh x := by
      have := Real.exp_pos x
      rw [Real.sinh_eq, Real.cosh_eq]
      linarith
    have h2 : Real.sinh x ≤ Real.cosh x := by
      have := Real.exp_pos (-x)
      rw [Real.sinh_eq, Real.cosh_eq]
      linarith
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos hcosh_pos, div_le_one hcosh_pos]
    exact abs_le.mpr ⟨h1, h2⟩
  have htanh_zero : Real.tanh 0 = 0 := by simp [Real.tanh_eq_sinh_div_cosh]
  have htanh_one_ne : Real.tanh 1 ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_ne_zero_iff]
    refine ⟨?_, (Real.cosh_pos 1).ne'⟩
    have hlt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.sinh_eq]
    linarith
  by_cases hdeg : p.natDegree = 0
  · have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have h01 : Real.tanh 0 = Real.tanh 1 := by
      rw [← hp 0, ← hp 1, hpC]
      simp
    exact htanh_one_ne (h01.symm.trans htanh_zero)
  · have hp_ne : p ≠ 0 := fun h0 ↦ by
      have : Real.tanh 1 = 0 := by rw [← hp 1, h0, Polynomial.eval_zero]
      exact htanh_one_ne this
    have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
    have hlc_pos : 0 < |p.leadingCoeff| := abs_pos.mpr hlc_ne
    set d : ℕ := p.natDegree
    have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hdeg
    set B : ℝ := ∑ k ∈ Finset.range d, |p.coeff k|
    have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    set x : ℝ := max 1 ((B + 2) / |p.leadingCoeff|)
    have hx_one : 1 ≤ x := le_max_left _ _
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_one
    have hx_ge : (B + 2) / |p.leadingCoeff| ≤ x := le_max_right _ _
    have hlin : B + 2 ≤ |p.leadingCoeff| * x := by
      rw [mul_comm]
      exact (div_le_iff₀ hlc_pos).mp hx_ge
    have htail : |∑ k ∈ Finset.range d, p.coeff k * x ^ k| ≤ B * x ^ (d - 1) := by
      calc
        |∑ k ∈ Finset.range d, p.coeff k * x ^ k|
        _ ≤ ∑ k ∈ Finset.range d, |p.coeff k * x ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range d, |p.coeff k| * x ^ (d - 1) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hx_pos.le k)]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact pow_le_pow_right₀ hx_one (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))
        _ = B * x ^ (d - 1) := (Finset.sum_mul _ _ _).symm
    have hsplit : p.eval x =
        p.leadingCoeff * x ^ d + ∑ k ∈ Finset.range d, p.coeff k * x ^ k := by
      rw [p.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
      rfl
    have hpow : x ^ d = x ^ (d - 1) * x := by
      conv_lhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ]
    have hpow_ge : 1 ≤ x ^ (d - 1) := one_le_pow₀ hx_one
    have hbig : 2 ≤ |p.eval x| := by
      have htri : |p.leadingCoeff * x ^ d| ≤
          |p.eval x| + |∑ k ∈ Finset.range d, p.coeff k * x ^ k| := by
        have heq : p.leadingCoeff * x ^ d =
            p.eval x - ∑ k ∈ Finset.range d, p.coeff k * x ^ k := by linarith
        rw [heq]
        exact abs_sub _ _
      have hlead : |p.leadingCoeff * x ^ d| = x ^ (d - 1) * (|p.leadingCoeff| * x) := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hx_pos.le d), hpow]
        ring
      have hprod : x ^ (d - 1) * (B + 2) ≤ x ^ (d - 1) * (|p.leadingCoeff| * x) :=
        mul_le_mul_of_nonneg_left hlin (pow_nonneg hx_pos.le _)
      have htwo : 2 ≤ x ^ (d - 1) * 2 := by nlinarith
      nlinarith
    have hle1 : |p.eval x| ≤ 1 := by simpa [hp x] using htanh_bound x
    linarith

private lemma continuous_tanh : Continuous Real.tanh := by
  have h : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'

/-- Specialization of `exists_mlp_approx_hermitian_weights` to the hyperbolic tangent activation
`act = Real.tanh`. -/
theorem exists_tanh_mlp_approx_hermitian_weights {n f : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (X : Matrix (Fin n) (Fin f) ℂ)
    (hdiv : ∀ i₁ j₁ i₂ j₂ : Fin n, H.Adj i₁ j₁ → H.Adj i₂ j₂ → (i₁, j₁) ≠ (i₂, j₂) →
      concatFeature (complexToRealFeature X i₁) (complexToRealFeature X j₁) ≠
        concatFeature (complexToRealFeature X i₂) (complexToRealFeature X j₂))
    (W : Matrix (Fin n) (Fin n) ℂ) (hW_herm : W.IsHermitian)
    (hW_supp : ∀ i j : Fin n, ¬ H.Adj i j → W i j = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ_mlp : NeuralNetwork.ANN) (hin : Φ_mlp.inDim = 2 * (2 * f)) (hout : Φ_mlp.outDim = 2),
      ∀ i j : Fin n, ‖edgeWeightPredictor H Φ_mlp hin hout Real.tanh X i j - W i j‖ < ε :=
  exists_mlp_approx_hermitian_weights H X hdiv continuous_tanh not_isPolynomialFun_tanh
    W hW_herm hW_supp hε

/-- Approximation theorem for the unsymmetrized predictor `edgeWeightPredictorRaw`: under the
same edge-feature diversity condition `hdiv`, an MLP with continuous non-polynomial activation
still approximates any Hermitian weight matrix `W` supported on `H` within any `ε > 0`. -/
theorem exists_mlp_approx_hermitian_weights_raw {n f : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (X : Matrix (Fin n) (Fin f) ℂ)
    (hdiv : ∀ i₁ j₁ i₂ j₂ : Fin n, H.Adj i₁ j₁ → H.Adj i₂ j₂ → (i₁, j₁) ≠ (i₂, j₂) →
      concatFeature (complexToRealFeature X i₁) (complexToRealFeature X j₁) ≠
        concatFeature (complexToRealFeature X i₂) (complexToRealFeature X j₂))
    {act : ℝ → ℝ} (hact_cont : Continuous act)
    (hact_not_poly : ¬ NeuralNetwork.IsPolynomialFun act)
    (W : Matrix (Fin n) (Fin n) ℂ) (hW_herm : W.IsHermitian)
    (hW_supp : ∀ i j : Fin n, ¬ H.Adj i j → W i j = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ_mlp : NeuralNetwork.ANN) (hin : Φ_mlp.inDim = 2 * (2 * f)) (hout : Φ_mlp.outDim = 2),
      ∀ i j : Fin n, ‖edgeWeightPredictorRaw H Φ_mlp hin hout act X i j - W i j‖ < ε := by
  let Z : Fin n → Fin n → ℂ := fun i j ↦ if i ≤ j then W i j else W j i
  obtain ⟨Φ_mlp, hin, hout, happrox⟩ :=
    exists_mlp_approx_edge_values H X hdiv hact_cont hact_not_poly Z hε
  refine ⟨Φ_mlp, hin, hout, fun i j ↦ ?_⟩
  rw [edgeWeightPredictorRaw_def]
  by_cases hadj : H.Adj i j
  · simp only [hadj, ↓reduceIte]
    split_ifs with hij
    · have hZ : Z i j = W i j := ite_eq_left_iff.mpr fun h ↦ absurd hij h
      simpa [hZ] using happrox i j hadj
    · have hZ : Z i j = W j i := ite_eq_right_iff.mpr fun h ↦ absurd h hij
      have hW_ij : W i j = starRingEnd ℂ (W j i) :=
        (congrFun (congrFun hW_herm i) j).symm
      have hstep := happrox i j hadj
      rw [hZ] at hstep
      rw [hW_ij, ← map_sub, Complex.norm_conj]
      exact hstep
  · simp [hadj, hW_supp i j hadj, hε]

/-- Concrete 2-node witness on `⊤ : SimpleGraph (Fin 2)` where the unsymmetrized predictor
`edgeWeightPredictorRaw` (using `[x_i || x_j]` in the `i > j` branch) fails `Matrix.IsHermitian`.
-/
theorem counterexample_raw_phi_not_hermitian :
    ∃ (X : Matrix (Fin 2) (Fin 1) ℂ)
      (Φ_mlp : NeuralNetwork.ANN) (hin : Φ_mlp.inDim = 2 * (2 * 1)) (hout : Φ_mlp.outDim = 2),
      ¬ (Matrix.of fun i j ↦
          edgeWeightPredictorRaw (⊤ : SimpleGraph (Fin 2))
            Φ_mlp hin hout id X i j).IsHermitian := by
  let X : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℂ) else 0
  let W₀ : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0
  let Φ_mlp : NeuralNetwork.ANN := NeuralNetwork.ANN.single ⟨W₀, 0⟩
  refine ⟨X, Φ_mlp, rfl, rfl, fun hherm ↦ ?_⟩
  have h01 := congrFun (congrFun hherm 0) 1
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply] at h01
  have hv01 :
      edgeWeightPredictorRaw (⊤ : SimpleGraph (Fin 2)) Φ_mlp rfl rfl id X 0 1 = 1 := by
    refine
      (edgeWeightPredictorRaw_def (⊤ : SimpleGraph (Fin 2)) Φ_mlp rfl rfl id X 0 1).trans ?_
    apply Complex.ext
    · change (W₀.mulVec
          (concatFeature (complexToRealFeature X 0) (complexToRealFeature X 1)) + 0) 0 = 1
      simp [W₀, X, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · change (W₀.mulVec
          (concatFeature (complexToRealFeature X 0) (complexToRealFeature X 1)) + 0) 1 = 0
      simp [W₀, X, Matrix.mulVec, dotProduct]
  have hv10 :
      edgeWeightPredictorRaw (⊤ : SimpleGraph (Fin 2)) Φ_mlp rfl rfl id X 1 0 = 0 := by
    refine
      (edgeWeightPredictorRaw_def (⊤ : SimpleGraph (Fin 2)) Φ_mlp rfl rfl id X 1 0).trans ?_
    apply Complex.ext
    · change ((W₀.mulVec
          (concatFeature (complexToRealFeature X 1) (complexToRealFeature X 0)) + 0) 0) = 0
      simp [W₀, X, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · change -((W₀.mulVec
          (concatFeature (complexToRealFeature X 1) (complexToRealFeature X 0)) + 0) 1) = 0
      simp [W₀, X, Matrix.mulVec, dotProduct]
  rw [hv01, hv10, star_zero] at h01
  exact zero_ne_one h01

/-- Non-degenerate joint-hypothesis witness on `Fin 3` (`H = ⊤`, `f = 1`, `act = Real.tanh`,
and non-real Hermitian `W` with `W_{01} = W_{12} = i`, `W_{20} = -1`) verifying that all
hypotheses of Proposition 1 hold simultaneously. -/
theorem witness_mlp_approx_hermitian_weights :
    let H : SimpleGraph (Fin 3) := ⊤
    let X : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of fun i _ ↦ (i.val : ℂ)
    let W : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j : Fin 3 ↦
      if i = 0 ∧ j = 1 then Complex.I
      else if i = 1 ∧ j = 0 then -Complex.I
      else if i = 1 ∧ j = 2 then Complex.I
      else if i = 2 ∧ j = 1 then -Complex.I
      else if i = 2 ∧ j = 0 then (-1 : ℂ)
      else if i = 0 ∧ j = 2 then (-1 : ℂ)
      else 0
    (∀ i₁ j₁ i₂ j₂ : Fin 3, H.Adj i₁ j₁ → H.Adj i₂ j₂ → (i₁, j₁) ≠ (i₂, j₂) →
      concatFeature (complexToRealFeature X i₁) (complexToRealFeature X j₁) ≠
        concatFeature (complexToRealFeature X i₂) (complexToRealFeature X j₂)) ∧
    W.IsHermitian ∧
    (∀ i j : Fin 3, ¬ H.Adj i j → W i j = 0) ∧
    ∃ (Φ_mlp : NeuralNetwork.ANN) (hin : Φ_mlp.inDim = 2 * (2 * 1)) (hout : Φ_mlp.outDim = 2),
      ∀ i j : Fin 3, ‖edgeWeightPredictor H Φ_mlp hin hout Real.tanh X i j - W i j‖ < 1 := by
  dsimp only
  let H : SimpleGraph (Fin 3) := ⊤
  let X : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of fun i _ ↦ (i.val : ℂ)
  let W : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j : Fin 3 ↦
    if i = 0 ∧ j = 1 then Complex.I
    else if i = 1 ∧ j = 0 then -Complex.I
    else if i = 1 ∧ j = 2 then Complex.I
    else if i = 2 ∧ j = 1 then -Complex.I
    else if i = 2 ∧ j = 0 then (-1 : ℂ)
    else if i = 0 ∧ j = 2 then (-1 : ℂ)
    else 0
  have hdiv : ∀ i₁ j₁ i₂ j₂ : Fin 3, H.Adj i₁ j₁ → H.Adj i₂ j₂ → (i₁, j₁) ≠ (i₂, j₂) →
      concatFeature (complexToRealFeature X i₁) (complexToRealFeature X j₁) ≠
        concatFeature (complexToRealFeature X i₂) (complexToRealFeature X j₂) := by
    intro i₁ j₁ i₂ j₂ _ _ hne heq
    have h0 : (i₁.val : ℝ) = (i₂.val : ℝ) := by
      simpa [X] using congrFun heq ⟨0, by decide⟩
    have h2 : (j₁.val : ℝ) = (j₂.val : ℝ) := by
      simpa [X] using congrFun heq ⟨2, by decide⟩
    exact hne (Prod.ext (Fin.ext (Nat.cast_injective h0)) (Fin.ext (Nat.cast_injective h2)))
  have hW_herm : W.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W]
  have hW_supp : ∀ i j : Fin 3, ¬ H.Adj i j → W i j = 0 := by
    intro i j hnot
    have hij : i = j := Classical.not_not.mp hnot
    subst hij
    fin_cases i <;> simp [W]
  exact ⟨hdiv, hW_herm, hW_supp,
    exists_tanh_mlp_approx_hermitian_weights H X hdiv W hW_herm hW_supp zero_lt_one⟩

end Papers.arxiv_2511_13937
