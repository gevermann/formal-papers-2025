module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentio Iverson, Gautam Kamath, Argyris
   Mouzakis, "Optimal Differentially Private Sampling of Unbounded Gaussians", arXiv:2503.01766
   (v1), https://arxiv.org/abs/2503.01766v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01766.ConcentrationFacts
public import Papers.arxiv_2503_01766.DivergenceAndPrivacy
public import Papers.arxiv_2503_01766.EstimatorDefs
public import Papers.arxiv_2503_01766.GaussianStability
public import Papers.arxiv_2503_01766.LinearAlgebra
public import Papers.arxiv_2503_01766.SphereProjections
public import Papers.arxiv_2503_01766.StableCov

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Covariance-Shift Sphere Reductions, Univariate Privacy, and Ellipsoid Density

This module formalizes the density-ratio Hockey-Stick bounds, SVD unit-sphere pushforward
reductions, univariate covariance privacy analysis (Section 4.3.1), and multivariate DPI,
transformed ellipsoid density, and log-density ratio sufficient condition (Section 4.3.2) of
*Optimal Differentially Private Sampling of Unbounded Gaussians* (`arXiv:2503.01766v1`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_01766.adjacentDatasets_covSlice`,
  `Papers.arxiv_2503_01766.adjacentDatasets_meanSlice`,
  `Papers.arxiv_2503_01766.SamplerCondition.score₁_lt`,
  `Papers.arxiv_2503_01766.hockeyStickDiv_le_of_withDensity_ratio`,
  `Papers.arxiv_2503_01766.hockeyStickDiv_le_measureReal_gt_of_withDensity`,
  `Papers.arxiv_2503_01766.firstCoordsLaw`,
  `Papers.arxiv_2503_01766.map_orthogonal_firstCoordsLaw`,
  `Papers.arxiv_2503_01766.exists_orthogonal_posDef_diagonal_of_posDef`,
  `Papers.arxiv_2503_01766.map_toEuclideanLin_uniformSphereMeasure_eq_map_firstCoords`,
  `Papers.arxiv_2503_01766.sphericalReleaseMeasure_eq_map_firstCoords`,
  `Papers.arxiv_2503_01766.hockeyStickDiv_affine_map_eq`,
  `Papers.arxiv_2503_01766.log_one_div_bounds_of_le_tenth`,
  `Papers.arxiv_2503_01766.betaMeasure_gt_le_of_mul_ge`.
- `Papers.arxiv_2503_01766.opNorm_fin_one_eq_frobNorm`,
  `Papers.arxiv_2503_01766.priv_anal_uni1_dpi`,
  `Papers.arxiv_2503_01766.priv_anal_uni1_suff_cond`,
  `Papers.arxiv_2503_01766.C₂_uni`, `Papers.arxiv_2503_01766.C₂_uni_def`,
  `Papers.arxiv_2503_01766.C₂_uni_pos`, `Papers.arxiv_2503_01766.one_le_C₂_uni`,
  `Papers.arxiv_2503_01766.priv_anal_uni1`.
- `Papers.arxiv_2503_01766.posDef_conj_of_posDef`,
  `Papers.arxiv_2503_01766.posDef_orthogonal_conj`,
  `Papers.arxiv_2503_01766.measurable_quadForm`,
  `Papers.arxiv_2503_01766.measurable_ortho_quadForm`,
  `Papers.arxiv_2503_01766.covSqrt_and_inv_of_conj`,
  `Papers.arxiv_2503_01766.priv_anal_multi1_dpi`,
  `Papers.arxiv_2503_01766.tDensityReal`, `Papers.arxiv_2503_01766.t_density`,
  `Papers.arxiv_2503_01766.priv_anal_multi1_suff_cond`.

## Source correspondence

- `sampling_algo.tex`: Lemma 4.9 (lines 322–332), Lemma 4.10
  (lines 361–364), Proposition 4.11 (lines 404–413), Lemma 4.12 (lines 468–478), Lemma 4.13
  (lines 510–517), Remark 4.14 (lines 549–553), and Lemma 4.15 (lines 557–563).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open InformationTheory Matrix MeasureTheory ProbabilityTheory Real Set Metric TauCeti.Probability
open scoped BigOperators ENNReal NNReal MatrixOrder RealInnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2503_01766

/-! ### 1. Density-Ratio Hockey-Stick Bound and SVD Sphere Reduction Helpers -/

section DensityRatioAndSphereReduction

/-- `covSlice` preserves dataset adjacency whenever the suffix slice is nonempty. -/
theorem adjacentDatasets_covSlice {α : Type*} {n₁ m : ℕ} (hm : 0 < m)
    {X X' : Fin (n₁ + m) → α} (hAdj : AdjacentDatasets X X') :
    AdjacentDatasets (covSlice X) (covSlice X') := by
  obtain ⟨i₀, hi₀⟩ := (adjacentDatasets_iff _ _).mp hAdj; rw [adjacentDatasets_iff]
  by_cases hlt : i₀.1 < n₁
  · exact ⟨⟨0, hm⟩, fun j _ ↦ hi₀ _ fun h ↦ by
      have hv : n₁ + j.1 = i₀.1 := congrArg Fin.val h; omega⟩
  · refine ⟨⟨i₀.1 - n₁, by omega⟩, fun j hj ↦ hi₀ _ fun h ↦ hj (Fin.ext ?_)⟩
    have hv : n₁ + j.1 = i₀.1 := congrArg Fin.val h
    exact (Nat.add_sub_cancel_left n₁ j.1).symm.trans (congrArg (· - n₁) hv)

/-- `meanSlice` preserves dataset adjacency whenever the prefix slice is nonempty. -/
theorem adjacentDatasets_meanSlice {α : Type*} {n₁ m : ℕ} (hn₁ : 0 < n₁)
    {X X' : Fin (n₁ + m) → α} (hAdj : AdjacentDatasets X X') :
    AdjacentDatasets (meanSlice X) (meanSlice X') := by
  obtain ⟨i₀, hi₀⟩ := (adjacentDatasets_iff _ _).mp hAdj; rw [adjacentDatasets_iff]
  by_cases hlt : i₀.1 < n₁
  · refine ⟨⟨i₀.1, hlt⟩, fun j hj ↦ hi₀ _ fun h ↦ hj (Fin.ext ?_)⟩
    have hv : j.1 = i₀.1 := congrArg Fin.val h; exact hv
  · exact ⟨⟨0, hn₁⟩, fun j _ ↦ hi₀ _ fun h ↦ by
      have hv : j.1 = i₀.1 := congrArg Fin.val h; omega⟩

/-- First projection of `SamplerCondition`: `StableCov` score is strictly below $k$. -/
theorem SamplerCondition.score₁_lt {n₁ n₂ d : ℕ} {lam0 : ℝ} {k : ℕ} {R : Finset (Fin n₁)}
    {X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)} (h : SamplerCondition lam0 k R X) :
    (stableCov (covSlice X) lam0 k).2 < k := h.1

/-- **Density-ratio upper bound for Hockey-Stick divergence**: if $P$ and $Q$ have densities $f_P$
and $f_Q$ with respect to $\mu$, $\gamma \ge 0$, and $f_P(x) \le \gamma f_Q(x)$ for all $x$ in a
measurable good set $G$, then $D_\gamma(P \Vert Q) \le P.\mathrm{real}(G^c)$. -/
theorem hockeyStickDiv_le_of_withDensity_ratio {E : Type*} [MeasurableSpace E]
    {μ P Q : Measure E} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {fP fQ : E → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hP : P = μ.withDensity (fun x ↦ ENNReal.ofReal (fP x)))
    (hQ : Q = μ.withDensity (fun x ↦ ENNReal.ofReal (fQ x)))
    {G : Set E} (hG : MeasurableSet G) (hratio : ∀ x ∈ G, fP x ≤ γ * fQ x) :
    hockeyStickDiv γ P Q ≤ P.real Gᶜ := by
  refine hockeyStickDiv_le_of_forall_le fun S hS ↦ ?_
  have hSG : P (S ∩ G) ≤ ENNReal.ofReal γ * Q S := by
    calc P (S ∩ G)
      _ = ∫⁻ x in S ∩ G, ENNReal.ofReal (fP x) ∂μ := by rw [hP, withDensity_apply _ (hS.inter hG)]
      _ ≤ ∫⁻ x in S ∩ G, ENNReal.ofReal γ * ENNReal.ofReal (fQ x) ∂μ :=
        setLIntegral_mono' (hS.inter hG) fun x hx ↦
          (ENNReal.ofReal_le_ofReal (hratio x hx.2)).trans_eq (ENNReal.ofReal_mul hγ)
      _ = ENNReal.ofReal γ * Q (S ∩ G) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hQ, withDensity_apply _ (hS.inter hG)]
      _ ≤ ENNReal.ofReal γ * Q S := mul_le_mul_right (measure_mono inter_subset_left) _
  have hSG_real : P.real (S ∩ G) ≤ γ * Q.real S := by
    simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q S)) hSG
  have hSGc_real : P.real (S ∩ Gᶜ) ≤ P.real Gᶜ := measureReal_mono inter_subset_right
  have hsplit : P.real S = P.real (S ∩ G) + P.real (S ∩ Gᶜ) := by
    conv_lhs => rw [← inter_union_compl S G]
    exact measureReal_union (disjoint_compl_right.mono inter_subset_right inter_subset_right)
      (hS.inter hG.compl)
  linarith

/-- Specialization of `hockeyStickDiv_le_of_withDensity_ratio` to the exact excess-ratio event
$\{x \mid \gamma f_Q(x) < f_P(x)\}$. -/
theorem hockeyStickDiv_le_measureReal_gt_of_withDensity {E : Type*} [MeasurableSpace E]
    {μ P Q : Measure E} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {fP fQ : E → ℝ} (hfP : Measurable fP) (hfQ : Measurable fQ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hP : P = μ.withDensity (fun x ↦ ENNReal.ofReal (fP x)))
    (hQ : Q = μ.withDensity (fun x ↦ ENNReal.ofReal (fQ x))) :
    hockeyStickDiv γ P Q ≤ P.real {x | γ * fQ x < fP x} := by
  have hG : MeasurableSet {x | fP x ≤ γ * fQ x} := measurableSet_le hfP (measurable_const.mul hfQ)
  rw [show {x | γ * fQ x < fP x} = ({x | fP x ≤ γ * fQ x})ᶜ from by ext x; simp [not_le]]
  exact hockeyStickDiv_le_of_withDensity_ratio hγ hP hQ hG fun _ hx ↦ hx

/-- Distribution of the first $k$ coordinates $z_{\le k} \in \mathbb{R}^k$ of a uniform random unit
vector $z \sim \mathcal{U}(\mathbb{S}^{n-1})$ (taking the zero measure if $n < k$). -/
def firstCoordsLaw (n k : ℕ) : Measure (EuclideanSpace ℝ (Fin k)) :=
  if hk : k ≤ n then
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map (fun z ↦ firstCoords hk z.1)
  else 0

/-- Definitional unfolding of `firstCoordsLaw`. -/
theorem firstCoordsLaw_def (n k : ℕ) :
    firstCoordsLaw n k =
      if hk : k ≤ n then
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map (fun z ↦ firstCoords hk z.1)
      else 0 := rfl

/-- Evaluation of `firstCoordsLaw n k` when $k \le n$. -/
@[simp, grind =]
theorem firstCoordsLaw_of_le {n k : ℕ} (hk : k ≤ n) :
    firstCoordsLaw n k =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map (fun z ↦ firstCoords hk z.1) :=
  dite_eq_left hk

/-- `firstCoordsLaw n k` is always a finite measure. -/
instance instIsFiniteMeasureFirstCoordsLaw (n k : ℕ) : IsFiniteMeasure (firstCoordsLaw n k) := by
  rw [firstCoordsLaw_def]; split_ifs with hk
  · exact Measure.isFiniteMeasure_map _ _
  · infer_instance

/-- When $0 < n$ and $k \le n$, `firstCoordsLaw n k` is a probability measure. -/
theorem isProbabilityMeasure_firstCoordsLaw {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    IsProbabilityMeasure (firstCoordsLaw n k) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  rw [firstCoordsLaw_of_le hk]; infer_instance

/-- Explicit Lebesgue `withDensity` representation of `firstCoordsLaw n k` for all $k < n$
(including $k = 0$). -/
theorem firstCoordsLaw_eq_withDensity {n k : ℕ} (hkn : k < n) :
    firstCoordsLaw n k =
      volume.withDensity fun t ↦ ENNReal.ofReal (unitSphereProjPDFReal n k t) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have _ : IsProbabilityMeasure (firstCoordsLaw n 0) :=
      isProbabilityMeasure_firstCoordsLaw hkn (Nat.zero_le n)
    have hvol : IsProbabilityMeasure (volume : Measure (EuclideanSpace ℝ (Fin 0))) := by
      constructor; rw [← (PiLp.volume_preserving_toLp (Fin 0)).map_eq, Measure.map_apply
        (by fun_prop : Measurable (WithLp.toLp 2 : (Fin 0 → ℝ) → EuclideanSpace ℝ (Fin 0)))
        MeasurableSet.univ, preimage_univ]
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) univ = 1; simp
    have hfun : (fun t : EuclideanSpace ℝ (Fin 0) ↦
        ENNReal.ofReal (unitSphereProjPDFReal n 0 t)) = 1 := funext fun t ↦ by
      rw [Subsingleton.elim t 0, unitSphereProjPDFReal_of_lt n 0 (by simp)]
      have hΓ : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      simp [hΓ]
    rw [hfun, withDensity_one]; ext s _
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hs : s = univ := eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim x y ▸ hx
      rw [hs, measure_univ, measure_univ]
  · rw [firstCoordsLaw_of_le hkn.le]
    exact map_firstCoords_uniformSphereMeasure_eq_withDensity hk0 hkn

/-- Tower property of `firstCoordsLaw`: projecting `firstCoordsLaw n d` to its first $m \le d$
coordinates yields `firstCoordsLaw n m`. -/
theorem map_firstCoords_firstCoordsLaw {n d m : ℕ} (hd : d ≤ n) (hm : m ≤ d) :
    (firstCoordsLaw n d).map (firstCoords hm) = firstCoordsLaw n m := by
  rw [firstCoordsLaw_of_le hd, firstCoordsLaw_of_le (hm.trans hd),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private lemma mul_transpose_eq_one_of_transpose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (h : Mᵀ * M = 1) : M * Mᵀ = 1 := by
  have hdet : IsUnit M.det := IsUnit.of_mul_eq_one_right Mᵀ.det (by rw [← det_mul, h, det_one])
  rw [← inv_eq_left_inv h, mul_nonsing_inv M hdet]

private lemma transpose_mul_eq_one_of_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (h : M * Mᵀ = 1) : Mᵀ * M = 1 := by
  simpa using mul_transpose_eq_one_of_transpose_mul (M := Mᵀ) (by simpa using h)

private def blockOrthogonalMatrix {d n₂ : ℕ}
    (U : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin n₂) (Fin n₂) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < d then if hj : j.1 < d then U.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if i = j then 1 else 0

private lemma blockOrthogonalMatrix_apply {d n₂ : ℕ}
    (U : Matrix.orthogonalGroup (Fin d) ℝ) (i j : Fin n₂) :
    blockOrthogonalMatrix U i j =
      if hi : i.1 < d then if hj : j.1 < d then U.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if i = j then 1 else 0 := rfl

/-- Block-diagonal embedding $\mathrm{diag}(U, I_{n_2 - d}) \in O(n_2)$ of an orthogonal matrix
$U \in O(d)$ when $d \le n_2$. -/
private def blockOrthogonal {d n₂ : ℕ} (hd : d ≤ n₂)
    (U : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix.orthogonalGroup (Fin n₂) ℝ := by
  let M : Matrix (Fin n₂) (Fin n₂) ℝ := blockOrthogonalMatrix U
  have hMtM : Mᵀ * M = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    by_cases hi : i.1 < d <;> by_cases hj : j.1 < d
    · have hsum : ∑ l : Fin n₂, M l i * M l j = ∑ m : Fin d, U.1 m ⟨i.1, hi⟩ * U.1 m ⟨j.1, hj⟩ := by
        trans ∑ l ∈ Finset.univ.map (Fin.castLEEmb hd), M l i * M l j
        · symm; refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
          have hnl : ¬ l.1 < d := fun hlt ↦
            hl (Finset.mem_map.mpr ⟨⟨l.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          have hli : l ≠ i := fun h ↦ hnl (h ▸ hi)
          rw [show M l i = blockOrthogonalMatrix U l i from rfl, blockOrthogonalMatrix_apply,
            dite_eq_right hnl, ite_eq_right hli, zero_mul]
        · rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun m _ ↦ by
            simp [M, blockOrthogonalMatrix_apply, hi, hj]
      have hU : U.1ᵀ * U.1 = 1 := U.2.1
      have hUij := congrFun (congrFun hU ⟨i.1, hi⟩) ⟨j.1, hj⟩
      simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply, Fin.mk.injEq] at hUij
      rw [hsum, hUij]; simp [Fin.ext_iff]
    · rw [ite_eq_right (fun h : i = j ↦ hj (h ▸ hi))]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hl : l.1 < d
      · simp [M, blockOrthogonalMatrix_apply, hl, hj]
      · rw [show M l i = blockOrthogonalMatrix U l i from rfl, blockOrthogonalMatrix_apply,
          dite_eq_right hl, ite_eq_right (fun h : l = i ↦ hl (h ▸ hi)), zero_mul]
    · rw [ite_eq_right (fun h : i = j ↦ hi (h ▸ hj))]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hl : l.1 < d
      · simp [M, blockOrthogonalMatrix_apply, hl, hi]
      · rw [show M l j = blockOrthogonalMatrix U l j from rfl, blockOrthogonalMatrix_apply,
          dite_eq_right hl, ite_eq_right (fun h : l = j ↦ hl (h ▸ hj)), mul_zero]
    · rw [Finset.sum_eq_single i]
      · rw [show M i i = blockOrthogonalMatrix U i i from rfl,
          show M i j = blockOrthogonalMatrix U i j from rfl,
          blockOrthogonalMatrix_apply, blockOrthogonalMatrix_apply,
          dite_eq_right hi, dite_eq_right hi, ite_eq_left rfl, one_mul]
      · intro l _ hli
        by_cases hl : l.1 < d
        · rw [show M l i = blockOrthogonalMatrix U l i from rfl, blockOrthogonalMatrix_apply,
            dite_eq_left hl, dite_eq_right hi, zero_mul]
        · rw [show M l i = blockOrthogonalMatrix U l i from rfl, blockOrthogonalMatrix_apply,
            dite_eq_right hl, ite_eq_right hli, zero_mul]
      · intro habs; exact (habs (Finset.mem_univ i)).elim
  exact ⟨M, ⟨hMtM, mul_transpose_eq_one_of_transpose_mul hMtM⟩⟩

private lemma blockOrthogonal_coe {d n₂ : ℕ} (hd : d ≤ n₂)
    (U : Matrix.orthogonalGroup (Fin d) ℝ) :
    (blockOrthogonal hd U).1 = blockOrthogonalMatrix U := rfl

private lemma firstCoords_blockOrthogonal {d n₂ : ℕ} (hd : d ≤ n₂)
    (U : Matrix.orthogonalGroup (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin n₂)) :
    firstCoords hd ((blockOrthogonal hd U).1.toEuclideanLin x) =
      U.1.toEuclideanLin (firstCoords hd x) := by
  ext k; simp only [firstCoords_apply, toLpLin_apply, mulVec, dotProduct, blockOrthogonal_coe]
  trans ∑ j ∈ Finset.univ.map (Fin.castLEEmb hd),
      blockOrthogonalMatrix U (k.castLE hd) j * x.ofLp j
  · symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hnj : ¬ j.1 < d := fun hlt ↦
      hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [blockOrthogonalMatrix_apply, k.2, hnj]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [blockOrthogonalMatrix_apply, k.2, m.2]

/-- **Orthogonal invariance of `firstCoordsLaw`**: for any orthogonal matrix $U \in O(d)$,
pushing `firstCoordsLaw n₂ d` forward by $U$ leaves it unchanged. -/
theorem map_orthogonal_firstCoordsLaw (n₂ d : ℕ) (U : Matrix.orthogonalGroup (Fin d) ℝ) :
    (firstCoordsLaw n₂ d).map U.1.toEuclideanLin = firstCoordsLaw n₂ d := by
  have hU_meas : Measurable (U.1.toEuclideanLin : EuclideanSpace ℝ (Fin d) → _) :=
    (LinearMap.toContinuousLinearMap U.1.toEuclideanLin).continuous.measurable
  by_cases hd : d ≤ n₂
  · rw [firstCoordsLaw_of_le hd, Measure.map_map hU_meas (by fun_prop)]
    have hcomp : (U.1.toEuclideanLin ∘ fun z : sphere (0 : EuclideanSpace ℝ (Fin n₂)) 1 ↦
        firstCoords hd z.1) =
        (fun z : sphere (0 : EuclideanSpace ℝ (Fin n₂)) 1 ↦ firstCoords hd z.1) ∘
          orthogonalSphereMap (blockOrthogonal hd U) :=
      funext fun z ↦ (firstCoords_blockOrthogonal hd U z.1).symm
    have horth : Measurable (orthogonalSphereMap (blockOrthogonal hd U)) :=
      (orthogonalLinearIsometryEquiv (blockOrthogonal hd U)).continuous.measurable.subtype_map _
    rw [hcomp, ← Measure.map_map (by fun_prop) horth,
      map_orthogonalSphereMap_uniformSphereMeasure]
  · simp [firstCoordsLaw_def, hd]

/-- Orthogonal spectral diagonalization of a positive-definite real matrix $S = U \Lambda U^\top$
with $U \in O(d)$ and $\Lambda = \mathrm{diag}(\lambda_1, \dots, \lambda_d) \succ 0$. -/
theorem exists_orthogonal_posDef_diagonal_of_posDef {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) :
    ∃ (U : Matrix.orthogonalGroup (Fin d) ℝ) (Λ : Matrix (Fin d) (Fin d) ℝ),
      Λ.PosDef ∧ (∃ eig : Fin d → ℝ, (∀ i, 0 < eig i) ∧ Λ = diagonal eig) ∧
        S = U.1 * Λ * U.1ᵀ := by
  have hSymm : S.IsSymm := isHermitian_iff_isSymm.mp hS.1
  obtain ⟨U, _, _, hspec⟩ := exists_orthogonal_conj_diagonal_of_isSymm hSymm
  let hH : S.IsHermitian := isHermitian_iff_isSymm.mpr hSymm
  exact ⟨U, diagonal hH.eigenvalues, posDef_diagonal_iff.mpr hS.eigenvalues_pos,
    ⟨hH.eigenvalues, hS.eigenvalues_pos, rfl⟩, hspec⟩

/-- Any two square factorizations $B_1 B_1^\top = S = B_2 B_2^\top$ of a positive-definite matrix
$S \succ 0$ induce the same pushforward of `firstCoordsLaw n₂ d`. -/
private lemma map_firstCoordsLaw_eq_of_mul_transpose_eq {n₂ d : ℕ}
    {S B₁ B₂ : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (hB₁ : B₁ * B₁ᵀ = S) (hB₂ : B₂ * B₂ᵀ = S) :
    (firstCoordsLaw n₂ d).map B₁.toEuclideanLin =
      (firstCoordsLaw n₂ d).map B₂.toEuclideanLin := by
  have hB₁_unit : IsUnit B₁.det := by
    rw [isUnit_iff_ne_zero]; intro h0
    have hdet := congrArg Matrix.det hB₁
    rw [det_mul, det_transpose, h0, zero_mul] at hdet; exact hS.det_pos.ne' hdet.symm
  let Qmat : Matrix (Fin d) (Fin d) ℝ := B₁⁻¹ * B₂
  have hQQt : Qmat * Qmatᵀ = 1 := by
    calc Qmat * Qmatᵀ
      _ = B₁⁻¹ * (B₂ * B₂ᵀ) * (B₁⁻¹)ᵀ := by simp [Qmat, transpose_mul, Matrix.mul_assoc]
      _ = B₁⁻¹ * (B₁ * B₁ᵀ) * (B₁ᵀ)⁻¹ := by rw [hB₂, ← hB₁, transpose_nonsing_inv B₁]
      _ = (B₁⁻¹ * B₁) * (B₁ᵀ * (B₁ᵀ)⁻¹) := by simp [Matrix.mul_assoc]
      _ = 1 := by
        rw [nonsing_inv_mul _ hB₁_unit,
          mul_nonsing_inv _ (by simpa [det_transpose] using hB₁_unit), mul_one]
  let Q : Matrix.orthogonalGroup (Fin d) ℝ :=
    ⟨Qmat, ⟨transpose_mul_eq_one_of_mul_transpose hQQt, hQQt⟩⟩
  have hB₂_eq : B₂ = B₁ * Q.1 := by
    dsimp [Q, Qmat]; rw [← Matrix.mul_assoc, mul_nonsing_inv _ hB₁_unit, Matrix.one_mul]
  have hB₁_meas : Measurable (B₁.toEuclideanLin : EuclideanSpace ℝ (Fin d) → _) :=
    (LinearMap.toContinuousLinearMap B₁.toEuclideanLin).continuous.measurable
  have hQ_meas : Measurable (Q.1.toEuclideanLin : EuclideanSpace ℝ (Fin d) → _) :=
    (LinearMap.toContinuousLinearMap Q.1.toEuclideanLin).continuous.measurable
  have hcomp : (B₂.toEuclideanLin : EuclideanSpace ℝ (Fin d) → _) =
      B₁.toEuclideanLin ∘ Q.1.toEuclideanLin := by
    funext x; ext i; change (B₂ *ᵥ x.ofLp) i = (B₁ *ᵥ (Q.1 *ᵥ x.ofLp)) i
    rw [mulVec_mulVec, ← hB₂_eq]
  rw [hcomp, ← Measure.map_map hB₁_meas hQ_meas, map_orthogonal_firstCoordsLaw]

/-- **SVD pushforward reduction for $W z$**: for $d \le n_2$, $(W W^\top) \succ 0$, and any
decomposition $W W^\top = U \Lambda U^\top$ with $U \in O(d)$ and $\Lambda \succeq 0$, the law of
$W z$ for $z \sim \mathcal{U}(\mathbb{S}^{n_2 - 1})$ equals the pushforward of
`firstCoordsLaw n₂ d` under $U \Lambda^{1/2}$. -/
theorem map_toEuclideanLin_uniformSphereMeasure_eq_map_firstCoords {n₂ d : ℕ} (hd : d ≤ n₂)
    {W : Matrix (Fin d) (Fin n₂) ℝ} (hW : (W * Wᵀ).PosDef)
    (U : Matrix.orthogonalGroup (Fin d) ℝ) {Λ : Matrix (Fin d) (Fin d) ℝ}
    (hΛ : Λ.PosSemidef) (hS : W * Wᵀ = U.1 * Λ * U.1ᵀ) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin n₂))).map
        (fun z : sphere (0 : EuclideanSpace ℝ (Fin n₂)) 1 ↦ W.toEuclideanLin z.1) =
      (firstCoordsLaw n₂ d).map (U.1 * Λ.covSqrt).toEuclideanLin := by
  obtain ⟨U₀, V₀, hsvd⟩ := exists_svd_rect W
  let σ : ℕ → ℝ := W.toEuclideanLin.singularValues
  let D₀ : Matrix (Fin d) (Fin d) ℝ := diagonal fun i : Fin d ↦ σ i
  let B₁ : Matrix (Fin d) (Fin d) ℝ := U₀.1 * D₀
  have hrect_mul : rectDiag d n₂ σ * (rectDiag d n₂ σ)ᵀ = D₀ * D₀ᵀ := by
    ext i k
    rw [show D₀ * D₀ᵀ = diagonal fun a : Fin d ↦ σ a * σ a by
      dsimp [D₀]; rw [diagonal_transpose, diagonal_mul_diagonal]]
    simp only [Matrix.mul_apply, rectDiag_apply, transpose_apply, diagonal_apply]
    rw [Finset.sum_eq_single (i.castLE hd)]
    · by_cases hik : i = k
      · subst hik; simp
      · have hne : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hik (Fin.ext h.symm)
        simp [hik, hne]
    · intro j _ hj; rw [ite_eq_right (fun h ↦ hj (Fin.ext h.symm)), zero_mul]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  have hV₀ : V₀.1ᵀ * V₀.1 = 1 := Unitary.star_mul_self_of_mem V₀.2
  have hB₁_sq : B₁ * B₁ᵀ = W * Wᵀ := by
    calc B₁ * B₁ᵀ
      _ = U₀.1 * (rectDiag d n₂ σ * (rectDiag d n₂ σ)ᵀ) * U₀.1ᵀ := by
        rw [hrect_mul]; simp [B₁, transpose_mul, Matrix.mul_assoc]
      _ = (U₀.1 * rectDiag d n₂ σ * V₀.1ᵀ) * (U₀.1 * rectDiag d n₂ σ * V₀.1ᵀ)ᵀ := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
        congr 2; rw [← Matrix.mul_assoc V₀.1ᵀ, hV₀, Matrix.one_mul]
      _ = W * Wᵀ := by rw [← hsvd]
  have hB₂_sq : (U.1 * Λ.covSqrt) * (U.1 * Λ.covSqrt)ᵀ = W * Wᵀ := by
    rw [transpose_mul, (isSymm_covSqrt Λ).eq, hS]
    calc U.1 * Λ.covSqrt * (Λ.covSqrt * U.1ᵀ)
      _ = U.1 * (Λ.covSqrt * Λ.covSqrt) * U.1ᵀ := by simp [Matrix.mul_assoc]
      _ = U.1 * Λ * U.1ᵀ := by rw [hΛ.covSqrt_mul_self]
  have hpush_B₁ : (uniformSphereMeasure (EuclideanSpace ℝ (Fin n₂))).map
      (fun z : sphere (0 : EuclideanSpace ℝ (Fin n₂)) 1 ↦ W.toEuclideanLin z.1) =
      (firstCoordsLaw n₂ d).map B₁.toEuclideanLin := by
    let Vstar : Matrix.orthogonalGroup (Fin n₂) ℝ := star V₀
    have hVstar : Measurable (orthogonalSphereMap Vstar) :=
      (orthogonalLinearIsometryEquiv Vstar).continuous.measurable.subtype_map _
    have hB₁_meas : Measurable (B₁.toEuclideanLin : EuclideanSpace ℝ (Fin d) → _) :=
      (LinearMap.toContinuousLinearMap B₁.toEuclideanLin).continuous.measurable
    have hpt : ∀ x : EuclideanSpace ℝ (Fin n₂),
        (U₀.1 * rectDiag d n₂ σ).toEuclideanLin x = B₁.toEuclideanLin (firstCoords hd x) := by
      intro x
      have hr : (rectDiag d n₂ σ).toEuclideanLin x = D₀.toEuclideanLin (firstCoords hd x) := by
        ext i; change (rectDiag d n₂ σ *ᵥ x.ofLp) i = (D₀ *ᵥ (firstCoords hd x).ofLp) i
        rw [show D₀ = diagonal fun a : Fin d ↦ σ a from rfl, mulVec_diagonal]
        simp only [mulVec, dotProduct, rectDiag_apply, firstCoords_apply]
        rw [Finset.sum_eq_single (i.castLE hd)]
        · simp
        · intro j _ hj; rw [ite_eq_right (fun h ↦ hj (Fin.ext h.symm)), zero_mul]
        · intro habs; exact (habs (Finset.mem_univ _)).elim
      ext i
      change ((U₀.1 * rectDiag d n₂ σ) *ᵥ x.ofLp) i = ((U₀.1 * D₀) *ᵥ (firstCoords hd x).ofLp) i
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ (U₀.1 *ᵥ v.ofLp) i) hr
    have hcomp : (fun z : sphere (0 : EuclideanSpace ℝ (Fin n₂)) 1 ↦ W.toEuclideanLin z.1) =
        (B₁.toEuclideanLin ∘ fun u : sphere (0 : EuclideanSpace ℝ (Fin n₂)) 1 ↦
          firstCoords hd u.1) ∘ orthogonalSphereMap Vstar := funext fun z ↦ by
      simp only [Function.comp_apply, coe_orthogonalSphereMap, ← hpt]
      ext i; change (W *ᵥ z.1.ofLp) i = ((U₀.1 * rectDiag d n₂ σ) *ᵥ (V₀.1ᵀ *ᵥ z.1.ofLp)) i
      rw [hsvd, mulVec_mulVec]
    rw [firstCoordsLaw_of_le hd, hcomp, ← Measure.map_map (hB₁_meas.comp (by fun_prop)) hVstar,
      map_orthogonalSphereMap_uniformSphereMeasure, Measure.map_map hB₁_meas (by fun_prop)]
  rw [hpush_B₁]
  exact map_firstCoordsLaw_eq_of_mul_transpose_eq hW hB₁_sq hB₂_sq

/-- **SVD pushforward reduction for `sphericalReleaseMeasure`**: for $d \le n_2$,
$(W W^\top) \succ 0$, and $W W^\top = U \Lambda U^\top$ with $U \in O(d)$ and $\Lambda \succeq 0$,
`sphericalReleaseMeasure n₁ n₂ d μ_hat W` equals the pushforward of `firstCoordsLaw n₂ d` under
$t \mapsto \widehat{\mu} + \sqrt{(1 - 1/n_1) n_2}\, U \Lambda^{1/2} t$. -/
theorem sphericalReleaseMeasure_eq_map_firstCoords {n₁ n₂ d : ℕ} (hd : d ≤ n₂)
    (μ_hat : EuclideanSpace ℝ (Fin d)) {W : Matrix (Fin d) (Fin n₂) ℝ} (hW : (W * Wᵀ).PosDef)
    (U : Matrix.orthogonalGroup (Fin d) ℝ) {Λ : Matrix (Fin d) (Fin d) ℝ}
    (hΛ : Λ.PosSemidef) (hS : W * Wᵀ = U.1 * Λ * U.1ᵀ) :
    sphericalReleaseMeasure n₁ n₂ d μ_hat W =
      (firstCoordsLaw n₂ d).map (fun t ↦
        μ_hat + Real.sqrt ((1 - 1 / (n₁ : ℝ)) * (n₂ : ℝ)) •
          (U.1 * Λ.covSqrt).toEuclideanLin t) := by
  let aff : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ μ_hat + Real.sqrt ((1 - 1 / (n₁ : ℝ)) * (n₂ : ℝ)) • y
  have haff : Measurable aff := by fun_prop
  have hW_m : Measurable
      (fun z : sphere (0 : EuclideanSpace ℝ (Fin n₂)) 1 ↦ W.toEuclideanLin z.1) :=
    ((LinearMap.toContinuousLinearMap W.toEuclideanLin).continuous.comp
      continuous_subtype_val).measurable
  have hUL_m : Measurable ((U.1 * Λ.covSqrt).toEuclideanLin : EuclideanSpace ℝ (Fin d) → _) :=
    (LinearMap.toContinuousLinearMap (U.1 * Λ.covSqrt).toEuclideanLin).continuous.measurable
  rw [sphericalReleaseMeasure_def, show (fun z : sphere (0 : EuclideanSpace ℝ (Fin n₂)) 1 ↦
      μ_hat + Real.sqrt ((1 - 1 / (n₁ : ℝ)) * (n₂ : ℝ)) • W.toEuclideanLin z.1) =
    aff ∘ (fun z ↦ W.toEuclideanLin z.1) from rfl, ← Measure.map_map haff hW_m,
    map_toEuclideanLin_uniformSphereMeasure_eq_map_firstCoords hd hW U hΛ hS,
    Measure.map_map haff hUL_m]; rfl

/-- Equality in the data-processing inequality for `hockeyStickDiv` under an invertible affine map
$x \mapsto \mu + c \cdot A x$ ($c \ne 0$, $B A = I_d$). -/
theorem hockeyStickDiv_affine_map_eq {d : ℕ} (γ : ℝ)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (μ : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : c ≠ 0)
    {A B : Matrix (Fin d) (Fin d) ℝ} (hBA : B * A = 1) :
    hockeyStickDiv γ
      (P.map fun x ↦ μ + c • A.toEuclideanLin x)
      (Q.map fun x ↦ μ + c • A.toEuclideanLin x) =
      hockeyStickDiv γ P Q := by
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ μ + c • A.toEuclideanLin x
  let g' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ c⁻¹ • B.toEuclideanLin (y - μ)
  have hA : Continuous (A.toEuclideanLin : EuclideanSpace ℝ (Fin d) → _) :=
    (LinearMap.toContinuousLinearMap A.toEuclideanLin).continuous
  have hB : Continuous (B.toEuclideanLin : EuclideanSpace ℝ (Fin d) → _) :=
    (LinearMap.toContinuousLinearMap B.toEuclideanLin).continuous
  refine hockeyStickDiv_map_eq_of_leftInverse γ P Q (by fun_prop : Continuous g).measurable
    (by fun_prop : Continuous g').measurable fun x ↦ ?_
  dsimp [g, g']
  rw [add_sub_cancel_left, LinearMap.map_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  ext i; change (B *ᵥ (A *ᵥ x.ofLp)) i = x i; rw [mulVec_mulVec, hBA, one_mulVec]

/-- Shared elementary log bounds for $0 < \delta \le 1/10$. -/
theorem log_one_div_bounds_of_le_tenth {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 10) :
    2 ≤ Real.log (1 / δ) ∧
      Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) ∧
      Real.log (4 / δ) ≤ 2 * Real.log (1 / δ) := by
  have h10 : 10 ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
  have hexp2 : Real.exp 2 ≤ 10 := by
    have he1 : Real.exp 1 < 2.8 := Real.exp_one_lt_d9.trans (by norm_num)
    rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [sq, ← Real.exp_add]; norm_num]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 2).trans (by norm_num)
  have hlog2 : 2 ≤ Real.log (1 / δ) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (hexp2.trans h10)
  have h2log : 2 * Real.log (1 / δ) = Real.log ((1 / δ) ^ 2) := by rw [Real.log_pow]; norm_num
  refine ⟨hlog2, ?_, ?_⟩
  · rw [h2log, Real.log_le_log_iff (by positivity) (by positivity)]
    have : 2 / δ = 2 * (1 / δ) := by ring
    nlinarith
  · rw [h2log, Real.log_le_log_iff (by positivity) (by positivity)]
    have : 4 / δ = 4 * (1 / δ) := by ring
    nlinarith

/-- Shared upper-tail bound for `betaMeasure (m / 2) ((n₂ - m) / 2)` via `beta_concentration_gt`. -/
theorem betaMeasure_gt_le_of_mul_ge {n₂ m : ℕ} (hm0 : 0 < m) (h2m : 2 * m ≤ n₂)
    {τ δ' : ℝ} (hδ' : 0 < δ') (hmean_le : (m : ℝ) / (n₂ : ℝ) ≤ τ / 2)
    (hquad : (m : ℝ) / 2 ≤ ((n₂ : ℝ) / 4) * (τ / 2))
    (hexp : Real.log (2 / δ') ≤ (1 / 4 : ℝ) * (((n₂ : ℝ) / 4) * (τ / 2))) :
    (betaMeasure ((m : ℝ) / 2) (((n₂ : ℝ) - (m : ℝ)) / 2)).real {x : ℝ | τ < x} ≤ δ' := by
  set α : ℝ := (m : ℝ) / 2; set β : ℝ := ((n₂ : ℝ) - (m : ℝ)) / 2
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2m' : 2 * (m : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast h2m
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hαβ : α ≤ β := by dsimp [α, β]; linarith
  have hβ_pos : 0 < β := hα_pos.trans_le hαβ
  have hβ_lb : (n₂ : ℝ) / 4 ≤ β := by dsimp [β]; linarith
  have hmean : ∫ y, y ∂betaMeasure α β = (m : ℝ) / (n₂ : ℝ) := by
    rw [integral_id_betaMeasure hα_pos hβ_pos]; dsimp [α, β]; field_simp [hn₂_pos.ne']; ring
  set u : ℝ := τ - (m : ℝ) / (n₂ : ℝ)
  have hτ_pos : 0 < τ := by
    have : (0 : ℝ) < (m : ℝ) / (n₂ : ℝ) := by positivity
    linarith
  have hu_ge : τ / 2 ≤ u := by dsimp [u]; linarith
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
  have hsub : {x : ℝ | τ < x} ⊆ {x : ℝ | u < |x - ∫ y, y ∂betaMeasure α β|} := fun x hx ↦ by
    simp only [mem_ofPred_eq, hmean] at hx ⊢
    exact lt_of_lt_of_le (by dsimp [u]; linarith) (le_abs_self _)
  have _ := isProbabilityMeasureBeta hα_pos hβ_pos
  have hconc := beta_concentration_gt hα_pos hαβ hu_pos.le
  have hβu_lb : ((n₂ : ℝ) / 4) * (τ / 2) ≤ β * u := mul_le_mul hβ_lb hu_ge (by positivity) hβ_pos.le
  have hmin_lb : ((n₂ : ℝ) / 4) * (τ / 2) ≤ min (β ^ 2 * u ^ 2 / α) (β * u) := by
    refine le_min ?_ hβu_lb
    have hge1 : 1 ≤ (β * u) / α := (one_le_div hα_pos).mpr (hquad.trans hβu_lb)
    rw [show β ^ 2 * u ^ 2 / α = ((β * u) / α) * (β * u) by ring]
    exact hβu_lb.trans (le_mul_of_one_le_left (mul_nonneg hβ_pos.le hu_pos.le) hge1)
  have hexp_le : -c_beta * min (β ^ 2 * u ^ 2 / α) (β * u) ≤ -Real.log (2 / δ') := by
    rw [c_beta_def]; linarith
  calc (betaMeasure α β).real {x : ℝ | τ < x}
    _ ≤ 2 * Real.exp (-c_beta * min (β ^ 2 * u ^ 2 / α) (β * u)) :=
      (measureReal_mono hsub).trans (hconc.1.trans hconc.2)
    _ ≤ 2 * Real.exp (-Real.log (2 / δ')) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two
    _ = δ' := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hδ'.ne']

end DensityRatioAndSphereReduction

/-! ### 2. Section 4.3.1: Univariate Covariance Privacy Analysis -/

section UnivariateCovPrivacy

/-- For a $1 \times m$ row matrix $W$, the spectral norm and Frobenius norm coincide. -/
@[simp]
theorem opNorm_fin_one_eq_frobNorm {m : ℕ} (W : Matrix (Fin 1) (Fin m) ℝ) :
    opNorm W = frobNorm W := by
  refine (sq_eq_sq₀ (opNorm_nonneg W) (frobNorm_nonneg W)).mp ?_
  rw [sq_frobNorm, ← frobNormSq_transpose, frobNormSq_eq_sum_sq_singularValues Wᵀ]
  have hsum : ∑ i : Fin (Fintype.card (Fin 1)), (Wᵀ.toEuclideanLin.singularValues i) ^ 2 =
      (Wᵀ.toEuclideanLin.singularValues 0) ^ 2 := by
    rw [Finset.sum_eq_single ⟨0, by simp⟩]
    · intro i _ hi
      have : Subsingleton (Fin (Fintype.card (Fin 1))) := by rw [Fintype.card_fin]; infer_instance
      exact absurd (Subsingleton.elim i ⟨0, by simp⟩) hi
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  rw [hsum, singularValues_transpose, ← opNorm_eq_singularValues_zero]

private lemma mul_transpose_fin_one_eq_smul_one {m : ℕ} (W : Matrix (Fin 1) (Fin m) ℝ) :
    W * Wᵀ = frobNormSq W • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, frobNormSq_eq_sum_sq, sq]

/-- **Lemma 4.9 (`sampling_algo.tex`, lines 322–332)**: univariate data-processing reduction and
norm-ratio stability of `sphericalReleaseMeasure` on adjacent datasets passing the `StableCov`
score check. -/
theorem priv_anal_uni1_dpi {n₁ n₂ k : ℕ} (hn₁ : 2 ≤ n₁) (hk : 1 ≤ k)
    {lam0 : ℝ} (hlam0 : 1 ≤ lam0) (hn₂ : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ))
    {X X' : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin 1)} (hAdj : AdjacentDatasets X X')
    (hscore₁ : (stableCov (covSlice X) lam0 k).2 < k)
    (hscore₁' : (stableCov (covSlice X') lam0 k).2 < k)
    (ε : ℝ) (μ' : EuclideanSpace ℝ (Fin 1)) :
    let W := (stableCov (covSlice X) lam0 k).1
    let W' := (stableCov (covSlice X') lam0 k).1
    let γ : ℝ := 8 * Real.exp 2 * lam0 / (n₂ : ℝ)
    0 < frobNorm W ∧ 0 < frobNorm W' ∧
      Real.sqrt (1 - γ) ≤ frobNorm W' / frobNorm W ∧
      frobNorm W' / frobNorm W ≤ (Real.sqrt (1 - γ))⁻¹ ∧
      hockeyStickDiv (Real.exp (ε / 2))
          (sphericalReleaseMeasure n₁ n₂ 1 μ' W)
          (sphericalReleaseMeasure n₁ n₂ 1 μ' W') =
        hockeyStickDiv (Real.exp (ε / 2)) (firstCoordsLaw n₂ 1)
          ((firstCoordsLaw n₂ 1).map fun t ↦ (frobNorm W' / frobNorm W) • t) := by
  intro W W' γ
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hn₂_ge16 : (16 : ℝ) ≤ (n₂ : ℝ) := by
    have h1 : (16 : ℝ) ≤ 16 * Real.exp 2 * lam0 := by
      nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [le_mul_of_one_le_right (by positivity : 0 ≤ 16 * Real.exp 2 * lam0) hk1]
  have hn₂_one : 1 ≤ n₂ := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (n₂ : ℝ))
  obtain ⟨hS_pd, hS'_pd, hloew1, hloew2, -, -⟩ :=
    stable_cov hk hlam0 hn₂ (adjacentDatasets_covSlice (by omega : 0 < 2 * n₂) hAdj)
      hscore₁ hscore₁'
  have hS_eq : stableCovEst W = frobNormSq W • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [stableCovEst_def, mul_transpose_fin_one_eq_smul_one]
  have hS'_eq : stableCovEst W' = frobNormSq W' • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [stableCovEst_def, mul_transpose_fin_one_eq_smul_one]
  have hfW_sq_pos : 0 < frobNormSq W := by
    have hd := hS_pd.diag_pos (i := 0); rw [hS_eq] at hd; simpa using hd
  have hfW'_sq_pos : 0 < frobNormSq W' := by
    have hd := hS'_pd.diag_pos (i := 0); rw [hS'_eq] at hd; simpa using hd
  have hfW_pos : 0 < frobNorm W := Real.sqrt_pos.mpr hfW_sq_pos
  have hfW'_pos : 0 < frobNorm W' := Real.sqrt_pos.mpr hfW'_sq_pos
  have hγ_half : γ ≤ 1 / 2 := by
    dsimp [γ]; rw [div_le_iff₀ (by positivity)]
    linarith [le_mul_of_one_le_right (by positivity : 0 ≤ 16 * Real.exp 2 * lam0) hk1]
  have hratio_lb : Real.sqrt (1 - γ) ≤ frobNorm W' / frobNorm W := by
    have hd := hloew1.diag_nonneg (i := 0); rw [hS_eq, hS'_eq] at hd; simp at hd
    have hdiv : 1 - γ ≤ (frobNorm W' / frobNorm W) ^ 2 := by
      rw [div_pow, sq_frobNorm, sq_frobNorm, le_div_iff₀ hfW_sq_pos]; linarith
    exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by positivity))
  have hratio_ub : frobNorm W' / frobNorm W ≤ (Real.sqrt (1 - γ))⁻¹ := by
    have hd := hloew2.diag_nonneg (i := 0); rw [hS_eq, hS'_eq] at hd; simp at hd
    have hdiv : (frobNorm W' / frobNorm W) ^ 2 ≤ (1 - γ)⁻¹ := by
      rw [div_pow, sq_frobNorm, sq_frobNorm, div_le_iff₀ hfW_sq_pos]; linarith
    have hsq := Real.sqrt_le_sqrt hdiv; rwa [Real.sqrt_sq (by positivity), Real.sqrt_inv] at hsq
  have hcovSqrt : ∀ (M : Matrix (Fin 1) (Fin 1) ℝ) (s : ℝ),
      0 ≤ s → M = (s ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) →
        M.covSqrt = s • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun M s hs hM ↦
    (((hM ▸ PosSemidef.one.smul (sq_nonneg s) : M.PosSemidef).eq_covSqrt_iff
      (PosSemidef.one.smul hs)).mpr (by rw [hM, smul_mul_smul_comm, mul_one, sq])).symm
  let U₁ : Matrix.orthogonalGroup (Fin 1) ℝ := 1
  have hrelW : sphericalReleaseMeasure n₁ n₂ 1 μ' W =
      (firstCoordsLaw n₂ 1).map (fun t ↦
        μ' + (Real.sqrt ((1 - 1 / (n₁ : ℝ)) * (n₂ : ℝ)) * frobNorm W) •
          (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin t) := by
    have h1 := sphericalReleaseMeasure_eq_map_firstCoords (n₁ := n₁) hn₂_one μ'
      (by simpa [stableCovEst_def] using hS_pd) U₁
      (by simpa [stableCovEst_def] using hS_pd.posSemidef) (by simp [U₁])
    rw [h1, show U₁.1 = 1 from rfl, Matrix.one_mul,
      hcovSqrt _ (frobNorm W) (frobNorm_nonneg W)
        (by rw [← stableCovEst_def, hS_eq, sq_frobNorm])]
    congr 1; funext t; simp only [map_smul, LinearMap.smul_apply, smul_smul]
  have hrelW' : sphericalReleaseMeasure n₁ n₂ 1 μ' W' =
      ((firstCoordsLaw n₂ 1).map (fun t ↦ (frobNorm W' / frobNorm W) • t)).map (fun t ↦
        μ' + (Real.sqrt ((1 - 1 / (n₁ : ℝ)) * (n₂ : ℝ)) * frobNorm W) •
          (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin t) := by
    have h1 := sphericalReleaseMeasure_eq_map_firstCoords (n₁ := n₁) hn₂_one μ'
      (by simpa [stableCovEst_def] using hS'_pd) U₁
      (by simpa [stableCovEst_def] using hS'_pd.posSemidef) (by simp [U₁])
    rw [h1, show U₁.1 = 1 from rfl, Matrix.one_mul,
      hcovSqrt _ (frobNorm W') (frobNorm_nonneg W')
        (by rw [← stableCovEst_def, hS'_eq, sq_frobNorm]),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext t; simp only [Function.comp_apply, map_smul, LinearMap.smul_apply, smul_smul]
    congr 2; field_simp [hfW_pos.ne']
  have hc_pos : 0 < Real.sqrt ((1 - 1 / (n₁ : ℝ)) * (n₂ : ℝ)) * frobNorm W := by
    have hn₁_2 : (2 : ℝ) ≤ (n₁ : ℝ) := Nat.ofNat_le_cast.mpr hn₁
    have : 0 < 1 - 1 / (n₁ : ℝ) := by rw [sub_pos, div_lt_one (by positivity)]; linarith
    positivity
  refine ⟨hfW_pos, hfW'_pos, hratio_lb, hratio_ub, ?_⟩
  rw [hrelW, hrelW']
  exact hockeyStickDiv_affine_map_eq (Real.exp (ε / 2)) (firstCoordsLaw n₂ 1)
    ((firstCoordsLaw n₂ 1).map fun t ↦ (frobNorm W' / frobNorm W) • t) μ' hc_pos.ne'
    (Matrix.mul_one 1)

private lemma map_smul_firstCoordsLaw_fin_one_eq_withDensity {n₂ : ℕ} (hn₂ : 1 < n₂)
    {r : ℝ} (hr : 0 < r) :
    (firstCoordsLaw n₂ 1).map (fun x : EuclideanSpace ℝ (Fin 1) ↦ r • x) =
      volume.withDensity fun t ↦ ENNReal.ofReal (r⁻¹ * unitSphereProjPDFReal n₂ 1 (r⁻¹ • t)) := by
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ r • x
  let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun y ↦ r⁻¹ • y
  let Jh : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  have hleft : Function.LeftInverse g h := fun y ↦ by
    dsimp [g, h]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hright : Function.RightInverse g h := fun x ↦ by
    dsimp [g, h]; rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hdet : ∀ y, |(Jh y).det| = r⁻¹ := fun _ ↦ by
    change |LinearMap.det (r⁻¹ • LinearMap.id :
      EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))| = r⁻¹
    rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace, Fintype.card_fin,
      pow_one, mul_one, abs_of_pos (inv_pos.mpr hr)]
  rw [firstCoordsLaw_eq_withDensity hn₂,
    map_withDensity_of_inverse_fderiv (by dsimp [g]; fun_prop) hleft hright
      (fun y ↦ (Jh y).hasFDerivAt)]
  refine withDensity_congr_ae (.of_forall fun t ↦ ?_); dsimp only [h]; rw [hdet t, mul_comm]

/-- **Lemma 4.10 (`sampling_algo.tex`, lines 361–364)**: univariate sufficient condition on
$\|t\|_2 \le \sqrt{\frac{2}{3} \cdot \frac{\varepsilon}{\varepsilon + 16 e^2 \lambda_0}}$ ensuring
that $t$ lies strictly inside the supports of both $z_1$ and $T = r z_1$, and that the log-density
ratio $\ln(f_{z_1}(t) / f_T(t))$ is bounded by $\varepsilon / 2$. -/
theorem priv_anal_uni1_suff_cond {n₂ : ℕ} (hn₂ : 3 ≤ n₂) {ε lam0 r : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hlam0 : 1 ≤ lam0)
    (hγ_le : 8 * Real.exp 2 * lam0 / (n₂ : ℝ) ≤ ε / 4)
    (hr_lb : Real.sqrt (1 - 8 * Real.exp 2 * lam0 / (n₂ : ℝ)) ≤ r)
    (hr_ub : r ≤ (Real.sqrt (1 - 8 * Real.exp 2 * lam0 / (n₂ : ℝ)))⁻¹)
    {t : EuclideanSpace ℝ (Fin 1)}
    (ht : ‖t‖ ≤ Real.sqrt ((2 / 3) * (ε / (ε + 16 * Real.exp 2 * lam0)))) :
    ‖t‖ < 1 ∧ ‖r⁻¹ • t‖ < 1 ∧
      0 < unitSphereProjPDFReal n₂ 1 t ∧
      0 < r⁻¹ * unitSphereProjPDFReal n₂ 1 (r⁻¹ • t) ∧
      Real.log (unitSphereProjPDFReal n₂ 1 t /
        (r⁻¹ * unitSphereProjPDFReal n₂ 1 (r⁻¹ • t))) ≤ ε / 2 ∧
      unitSphereProjPDFReal n₂ 1 t ≤
        Real.exp (ε / 2) * (r⁻¹ * unitSphereProjPDFReal n₂ 1 (r⁻¹ • t)) := by
  set γ : ℝ := 8 * Real.exp 2 * lam0 / (n₂ : ℝ)
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hγ_quarter : γ ≤ 1 / 4 := by linarith
  have h1γ_pos : 0 < 1 - γ := by linarith
  have hr_pos : 0 < r := (Real.sqrt_pos.mpr h1γ_pos).trans_le hr_lb
  have hr_sq_lb : 1 - γ ≤ r ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr_lb 2; rwa [Real.sq_sqrt h1γ_pos.le] at hsq
  set u : ℝ := ‖t‖ ^ 2
  have hden_pos : 0 < ε + 16 * Real.exp 2 * lam0 := by positivity
  have hu_le : u ≤ (2 / 3) * (ε / (ε + 16 * Real.exp 2 * lam0)) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg t) ht 2; rwa [Real.sq_sqrt (by positivity)] at hsq
  have hfrac_lt1 : ε / (ε + 16 * Real.exp 2 * lam0) < 1 := by
    rw [div_lt_one hden_pos]
    have : 0 < 16 * Real.exp 2 * lam0 := by positivity
    linarith
  have hu_lt_23 : u < 2 / 3 := lt_of_le_of_lt hu_le (by linarith)
  have ht_sq_lt1 : ‖t‖ ^ 2 < 1 := by change u < 1; linarith
  have ht_lt1 : ‖t‖ < 1 := by nlinarith [norm_nonneg t]
  have hrt_sq : ‖r⁻¹ • t‖ ^ 2 = u / r ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; dsimp [u]; ring
  have hrt_sq_le : ‖r⁻¹ • t‖ ^ 2 ≤ u / (1 - γ) :=
    hrt_sq ▸ div_le_div_of_nonneg_left (sq_nonneg _) h1γ_pos hr_sq_lb
  have hu_div_lt1 : u / (1 - γ) < 1 := by rw [div_lt_one h1γ_pos]; linarith
  have hrt_sq_lt1 : ‖r⁻¹ • t‖ ^ 2 < 1 := lt_of_le_of_lt hrt_sq_le hu_div_lt1
  have hrt_lt1 : ‖r⁻¹ • t‖ < 1 := by nlinarith [norm_nonneg (r⁻¹ • t)]
  have hn₂_gt1 : 1 < n₂ := by omega
  have hpdf_t_pos := unitSphereProjPDFReal_pos hn₂_gt1 ht_sq_lt1
  have hpdf_rt_pos : 0 < r⁻¹ * unitSphereProjPDFReal n₂ 1 (r⁻¹ • t) :=
    mul_pos (inv_pos.mpr hr_pos) (unitSphereProjPDFReal_pos hn₂_gt1 hrt_sq_lt1)
  have hlog_le : Real.log (unitSphereProjPDFReal n₂ 1 t /
      (r⁻¹ * unitSphereProjPDFReal n₂ 1 (r⁻¹ • t))) ≤ ε / 2 := by
    set Cnorm : ℝ := Real.Gamma ((n₂ : ℝ) / 2) /
      (Real.pi ^ ((1 : ℝ) / 2) * Real.Gamma (((n₂ : ℝ) - 1) / 2))
    have hCnorm_pos : 0 < Cnorm := by
      have : (1 : ℝ) < (n₂ : ℝ) := Nat.one_lt_cast.mpr hn₂_gt1
      have h1 := Real.Gamma_pos_of_pos (by positivity : 0 < (n₂ : ℝ) / 2)
      have h2 := Real.Gamma_pos_of_pos (by linarith : 0 < ((n₂ : ℝ) - 1) / 2)
      have h3 := Real.rpow_pos_of_pos Real.pi_pos ((1 : ℝ) / 2)
      dsimp [Cnorm]; positivity
    have h1u_pos : 0 < 1 - u := by linarith
    have h1rt_pos : 0 < 1 - ‖r⁻¹ • t‖ ^ 2 := by linarith
    have hratio_eq : unitSphereProjPDFReal n₂ 1 t / (r⁻¹ * unitSphereProjPDFReal n₂ 1 (r⁻¹ • t)) =
        r * ((1 - u) / (1 - ‖r⁻¹ • t‖ ^ 2)) ^ (((n₂ : ℝ) - 3) / 2) := by
      rw [unitSphereProjPDFReal_of_lt n₂ 1 ht_sq_lt1, unitSphereProjPDFReal_of_lt n₂ 1 hrt_sq_lt1]
      simp only [Nat.cast_one]
      rw [show ((n₂ : ℝ) - 1) / 2 - 1 = ((n₂ : ℝ) - 3) / 2 by ring,
        Real.div_rpow h1u_pos.le h1rt_pos.le]
      change (Cnorm * (1 - u) ^ (((n₂ : ℝ) - 3) / 2)) /
        (r⁻¹ * (Cnorm * (1 - ‖r⁻¹ • t‖ ^ 2) ^ (((n₂ : ℝ) - 3) / 2))) = _
      field_simp [hCnorm_pos.ne', hr_pos.ne',
        (Real.rpow_pos_of_pos h1rt_pos (((n₂ : ℝ) - 3) / 2)).ne']
    have hq_pos : 0 < (1 - u) / (1 - ‖r⁻¹ • t‖ ^ 2) := div_pos h1u_pos h1rt_pos
    have hterm1 : Real.log r ≤ ε / 4 := by
      have h1 := Real.log_le_log hr_pos hr_ub
      have h2 : Real.log ((Real.sqrt (1 - γ))⁻¹) = (1 / 2 : ℝ) * Real.log ((1 - γ)⁻¹) := by
        rw [← Real.sqrt_inv, Real.sqrt_eq_rpow, Real.log_rpow (inv_pos.mpr h1γ_pos)]
      have h3 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1γ_pos)
      have h4 : (1 / 2 : ℝ) * ((1 - γ)⁻¹ - 1) ≤ ε / 4 := by
        rw [show (1 - γ)⁻¹ - 1 = γ / (1 - γ) by field_simp [h1γ_pos.ne']; ring]
        linarith [div_le_div₀ (by linarith : 0 ≤ ε / 4) hγ_le
          (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 1 / 2 ≤ 1 - γ)]
      linarith
    have hterm2 : (((n₂ : ℝ) - 3) / 2) * Real.log ((1 - u) / (1 - ‖r⁻¹ • t‖ ^ 2)) ≤ ε / 4 := by
      have hn₂_3 : 0 ≤ ((n₂ : ℝ) - 3) / 2 := by
        have : (3 : ℝ) ≤ (n₂ : ℝ) := Nat.ofNat_le_cast.mpr hn₂; linarith
      have h1uγ_pos : 0 < 1 - u / (1 - γ) := sub_pos.mpr hu_div_lt1
      have hq_le : (1 - u) / (1 - ‖r⁻¹ • t‖ ^ 2) ≤ (1 - u) / (1 - u / (1 - γ)) :=
        div_le_div_of_nonneg_left h1u_pos.le h1uγ_pos (sub_le_sub_left hrt_sq_le 1)
      have hqγ_ge1 : 1 ≤ (1 - u) / (1 - u / (1 - γ)) := by
        rw [one_le_div h1uγ_pos]
        have : u ≤ u / (1 - γ) := (le_div_iff₀ h1γ_pos).mpr (by nlinarith [sq_nonneg ‖t‖, hγ_pos])
        linarith
      have hlog_ub : Real.log ((1 - u) / (1 - u / (1 - γ))) ≤ (γ * u) / (1 - γ - u) := by
        have hsub1 := Real.log_le_sub_one_of_pos (div_pos h1u_pos h1uγ_pos)
        rwa [show (1 - u) / (1 - u / (1 - γ)) - 1 = (γ * u) / (1 - γ - u) by
          field_simp [h1γ_pos.ne', h1uγ_pos.ne', (by linarith : 1 - γ - u ≠ 0)]; ring] at hsub1
      have h1 : (((n₂ : ℝ) - 3) / 2) * Real.log ((1 - u) / (1 - ‖r⁻¹ • t‖ ^ 2)) ≤
          ((n₂ : ℝ) / 2) * ((γ * u) / (1 - γ - u)) := calc
        _ ≤ (((n₂ : ℝ) - 3) / 2) * Real.log ((1 - u) / (1 - u / (1 - γ))) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hq_pos hq_le) hn₂_3
        _ ≤ ((n₂ : ℝ) / 2) * Real.log ((1 - u) / (1 - u / (1 - γ))) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hqγ_ge1)
        _ ≤ ((n₂ : ℝ) / 2) * ((γ * u) / (1 - γ - u)) :=
          mul_le_mul_of_nonneg_left hlog_ub (by positivity)
      have h2 : ((n₂ : ℝ) / 2) * ((γ * u) / (1 - γ - u)) ≤ ε / 4 := by
        have h1γu_pos : 0 < 1 - γ - u := by linarith
        rw [show ((n₂ : ℝ) / 2) * ((γ * u) / (1 - γ - u)) =
            (4 * Real.exp 2 * lam0 * u) / (1 - γ - u) by
          dsimp [γ]; field_simp [hn₂_pos.ne', h1γu_pos.ne']; ring, div_le_iff₀ h1γu_pos]
        have hu_mul : u * (ε + 16 * Real.exp 2 * lam0) ≤ (2 / 3) * ε := by
          have := mul_le_mul_of_nonneg_right hu_le hden_pos.le
          rwa [mul_assoc (2 / 3 : ℝ), div_mul_cancel₀ _ hden_pos.ne'] at this
        nlinarith only [hu_mul, hγ_quarter, hu_lt_23, h1γu_pos, hε0]
      exact h1.trans h2
    rw [hratio_eq, Real.log_mul hr_pos.ne' (Real.rpow_pos_of_pos hq_pos _).ne',
      Real.log_rpow hq_pos]
    linarith
  have hpdf_le := (div_le_iff₀ hpdf_rt_pos).mp
    ((Real.log_le_iff_le_exp (div_pos hpdf_t_pos hpdf_rt_pos)).mp hlog_le)
  exact ⟨ht_lt1, hrt_lt1, hpdf_t_pos, hpdf_rt_pos, hlog_le, hpdf_le⟩

/-- Explicit absolute sample-complexity constant $C_{2,\mathrm{uni}} = 96 (1 + 16 e^2)$ for
Proposition 4.11 (`priv_anal_uni1`). -/
def C₂_uni : ℝ := 96 * (1 + 16 * Real.exp 2)

/-- Unfolding identity for `C₂_uni`. -/
theorem C₂_uni_def : C₂_uni = 96 * (1 + 16 * Real.exp 2) := rfl

/-- Strict positivity of `C₂_uni`. -/
theorem C₂_uni_pos : 0 < C₂_uni := by rw [C₂_uni_def]; positivity

/-- `1 ≤ C₂_uni`. -/
theorem one_le_C₂_uni : 1 ≤ C₂_uni := by
  rw [C₂_uni_def]; nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Proposition 4.11 (`sampling_algo.tex`, lines 404–413)**: univariate covariance-perturbation
Hockey-Stick divergence bound $D_{e^{\varepsilon/2}}(\widehat{\mu}' + \sqrt{(1 - 1/n_1) n_2}\, W z
\,\Vert\, \widehat{\mu}' + \sqrt{(1 - 1/n_1) n_2}\, W' z) \le \delta$. -/
theorem priv_anal_uni1 {n₁ n₂ k : ℕ} (hn₁ : 2 ≤ n₁) (hk : 1 ≤ k)
    {ε δ lam0 : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10)
    (hlam0 : 1 ≤ lam0) (hn₂_cov : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ))
    (hn₂_priv : C₂_uni * (lam0 * Real.log (1 / δ) / ε) ≤ (n₂ : ℝ))
    {X X' : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin 1)} (hAdj : AdjacentDatasets X X')
    (hscore₁ : (stableCov (covSlice X) lam0 k).2 < k)
    (hscore₁' : (stableCov (covSlice X') lam0 k).2 < k)
    (μ' : EuclideanSpace ℝ (Fin 1)) :
    let W := (stableCov (covSlice X) lam0 k).1
    let W' := (stableCov (covSlice X') lam0 k).1
    hockeyStickDiv (Real.exp (ε / 2))
      (sphericalReleaseMeasure n₁ n₂ 1 μ' W)
      (sphericalReleaseMeasure n₁ n₂ 1 μ' W') ≤ δ := by
  intro W W'
  obtain ⟨hlog2, hlog_2δ, -⟩ := log_one_div_bounds_of_le_tenth hδ0 (by linarith)
  have hexp2_ge1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hn₂_mul : C₂_uni * (lam0 * Real.log (1 / δ)) ≤ (n₂ : ℝ) * ε :=
    (div_le_iff₀ hε0).mp (by simpa only [mul_div_assoc] using hn₂_priv)
  have h96_2 : 96 * (1 + 16 * Real.exp 2) * (lam0 * 2) ≤ (n₂ : ℝ) * ε := by
    rw [C₂_uni_def] at hn₂_mul
    nlinarith [mul_le_mul_of_nonneg_left hlog2 (by positivity : 0 ≤ lam0)]
  have hn₂_ge3 : 3 ≤ n₂ := by exact_mod_cast (by nlinarith : (3 : ℝ) ≤ (n₂ : ℝ))
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγ_le : 8 * Real.exp 2 * lam0 / (n₂ : ℝ) ≤ ε / 4 := by rw [div_le_iff₀ hn₂_pos]; nlinarith
  obtain ⟨hfW, hfW', hr_lb, hr_ub, hdpi⟩ :=
    priv_anal_uni1_dpi hn₁ hk hlam0 hn₂_cov hAdj hscore₁ hscore₁' ε μ'
  rw [hdpi]
  set r : ℝ := frobNorm W' / frobNorm W
  have hr_pos : 0 < r := div_pos hfW' hfW
  have _ : IsProbabilityMeasure (firstCoordsLaw n₂ 1) :=
    isProbabilityMeasure_firstCoordsLaw (by omega) (by omega)
  set τ : ℝ := (2 / 3) * (ε / (ε + 16 * Real.exp 2 * lam0))
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  let G : Set (EuclideanSpace ℝ (Fin 1)) := {t | ‖t‖ ≤ Real.sqrt τ}
  have hle_Gc : hockeyStickDiv (Real.exp (ε / 2)) (firstCoordsLaw n₂ 1)
      ((firstCoordsLaw n₂ 1).map fun t ↦ r • t) ≤ (firstCoordsLaw n₂ 1).real Gᶜ :=
    hockeyStickDiv_le_of_withDensity_ratio (Real.exp_nonneg _)
      (firstCoordsLaw_eq_withDensity (by omega))
      (map_smul_firstCoordsLaw_fin_one_eq_withDensity (by omega) hr_pos)
      (measurableSet_le continuous_norm.measurable measurable_const) fun t ht ↦
        (priv_anal_uni1_suff_cond hn₂_ge3 hε0 hε1 hlam0 hγ_le hr_lb hr_ub ht).2.2.2.2.2
  refine hle_Gc.trans ?_
  have hGc_eq : Gᶜ = (fun t : EuclideanSpace ℝ (Fin 1) ↦ ‖t‖ ^ 2) ⁻¹' Ioi τ := by
    ext t; simp only [G, mem_compl_iff, mem_ofPred_eq, mem_preimage, mem_Ioi, not_le]
    exact ⟨fun h ↦ by simpa [Real.sq_sqrt hτ_pos.le] using
        pow_lt_pow_left₀ h (Real.sqrt_nonneg τ) two_ne_zero,
      fun h ↦ lt_of_not_ge fun hle ↦ by
        have hsq := pow_le_pow_left₀ (norm_nonneg t) hle 2
        rw [Real.sq_sqrt hτ_pos.le] at hsq; linarith⟩
  have hbeta_law : (firstCoordsLaw n₂ 1).map (fun t : EuclideanSpace ℝ (Fin 1) ↦ ‖t‖ ^ 2) =
      betaMeasure ((1 : ℕ) / 2) (((n₂ : ℝ) - (1 : ℕ)) / 2) := by
    rw [firstCoordsLaw_of_le (by omega : 1 ≤ n₂), Measure.map_map (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def] using
      map_norm_sq_firstCoords_uniformSphereMeasure zero_lt_one (by omega : 1 < n₂)
  rw [show (firstCoordsLaw n₂ 1).real Gᶜ =
      (betaMeasure (((1 : ℕ) : ℝ) / 2) (((n₂ : ℝ) - ((1 : ℕ) : ℝ)) / 2)).real {x : ℝ | τ < x} by
    rw [hGc_eq, ← hbeta_law, Measure.real_def, Measure.real_def,
      show ({x : ℝ | τ < x} : Set ℝ) = Ioi τ from rfl,
      Measure.map_apply (by fun_prop : Measurable fun t : EuclideanSpace ℝ (Fin 1) ↦ ‖t‖ ^ 2)
        measurableSet_Ioi]]
  have hden_ub : ε + 16 * Real.exp 2 * lam0 ≤ (1 + 16 * Real.exp 2) * lam0 := by nlinarith
  have hτ_lb : (2 / 3) * (ε / ((1 + 16 * Real.exp 2) * lam0)) ≤ τ :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hε0.le (by positivity) hden_ub) (by norm_num)
  have hprod_lb : 8 * Real.log (1 / δ) ≤ ((n₂ : ℝ) / 4) * (τ / 2) := by
    have hpos : 0 < (1 + 16 * Real.exp 2) * lam0 := by positivity
    have h1 : 8 * Real.log (1 / δ) ≤
        ((n₂ : ℝ) / 4) * (((2 / 3) * (ε / ((1 + 16 * Real.exp 2) * lam0))) / 2) := by
      rw [show ((n₂ : ℝ) / 4) * (((2 / 3) * (ε / ((1 + 16 * Real.exp 2) * lam0))) / 2) =
          ((n₂ : ℝ) * ε) / (12 * ((1 + 16 * Real.exp 2) * lam0)) by field_simp [hpos.ne']; ring,
        le_div_iff₀ (by positivity)]
      rw [C₂_uni_def] at hn₂_mul; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  refine betaMeasure_gt_le_of_mul_ge zero_lt_one (by omega) hδ0 ?_ (by linarith) (by linarith)
  rw [Nat.cast_one, div_le_iff₀ hn₂_pos]; nlinarith

end UnivariateCovPrivacy

/-! ### 3. Section 4.3.2 (Part 1): Multivariate DPI, Ellipsoid Density, and Sufficient Condition -/

section MultivariateCovReductionAndDensity

/-- Congruence $B A B \succ 0$ for positive-definite $A$ and invertible symmetric $B$. -/
theorem posDef_conj_of_posDef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB_symm : B.IsSymm) {Binv : Matrix (Fin d) (Fin d) ℝ}
    (hBinv : B * Binv = 1) : (B * A * B).PosDef := by
  have hinj : Function.Injective B.vecMul := fun x y hxy ↦ by
    have h1 := congrArg (fun v ↦ v ᵥ* Binv) hxy
    simpa [vecMul_vecMul, hBinv, vecMul_one] using h1
  simpa [conjTranspose_eq_transpose_of_trivial, hB_symm.eq] using
    hA.mul_mul_conjTranspose_same hinj

/-- Orthogonal conjugation $U D U^\top \succ 0$ for positive-definite $D$ and $U \in O(d)$. -/
theorem posDef_orthogonal_conj {d : ℕ} (U : Matrix.orthogonalGroup (Fin d) ℝ)
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.PosDef) : (U.1 * D * U.1ᵀ).PosDef := by
  have hU_mul : U.1 * U.1ᵀ = 1 := Unitary.mul_star_self_of_mem U.2
  have hinj : Function.Injective U.1.vecMul := fun x y hxy ↦ by
    have h1 := congrArg (fun v ↦ v ᵥ* U.1ᵀ) hxy
    simpa [vecMul_vecMul, hU_mul, vecMul_one] using h1
  simpa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    hD.mul_mul_conjTranspose_same hinj

/-- Measurability of the quadratic form $s \mapsto s^\top M s$ on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_quadForm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Measurable fun s : EuclideanSpace ℝ (Fin d) ↦ s.ofLp ⬝ᵥ (M *ᵥ s.ofLp) := by
  let CM := LinearMap.toContinuousLinearMap M.toEuclideanLin
  have hfun : (fun s : EuclideanSpace ℝ (Fin d) ↦ s.ofLp ⬝ᵥ (M *ᵥ s.ofLp)) =
      fun s ↦ ⟪s, CM s⟫ := funext fun s ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  rw [hfun]
  exact (continuous_id.inner CM.continuous).measurable

/-- Measurability of the orthogonally rotated quadratic form $t \mapsto (U t)^\top M (U t)$. -/
theorem measurable_ortho_quadForm {d : ℕ} (U M : Matrix (Fin d) (Fin d) ℝ) :
    Measurable fun t : EuclideanSpace ℝ (Fin d) ↦
      (U.toEuclideanLin t).ofLp ⬝ᵥ (M *ᵥ (U.toEuclideanLin t).ofLp) :=
  (measurable_quadForm M).comp
    (LinearMap.toContinuousLinearMap U.toEuclideanLin).continuous.measurable

private lemma mul_diag_ortho_inv_eq_one {d : ℕ}
    (U₁ U₂ : Matrix.orthogonalGroup (Fin d) ℝ) {Λ₁ Λ₂ : Matrix (Fin d) (Fin d) ℝ}
    (hΛ₁ : Λ₁.PosDef) (hΛ₂ : Λ₂.PosDef) :
    (Λ₂.posDefInvSqrt * U₂.1ᵀ * U₁.1 * Λ₁.covSqrt) *
      (Λ₁.posDefInvSqrt * U₁.1ᵀ * U₂.1 * Λ₂.covSqrt) = 1 := by
  have hU₂ : U₂.1ᵀ * U₂.1 = 1 := Unitary.star_mul_self_of_mem U₂.2
  have hU₁' : U₁.1 * U₁.1ᵀ = 1 := Unitary.mul_star_self_of_mem U₁.2
  calc (Λ₂.posDefInvSqrt * U₂.1ᵀ * U₁.1 * Λ₁.covSqrt) *
        (Λ₁.posDefInvSqrt * U₁.1ᵀ * U₂.1 * Λ₂.covSqrt)
    _ = Λ₂.posDefInvSqrt * U₂.1ᵀ * U₁.1 * (Λ₁.covSqrt * Λ₁.posDefInvSqrt) *
          U₁.1ᵀ * U₂.1 * Λ₂.covSqrt := by simp only [Matrix.mul_assoc]
    _ = Λ₂.posDefInvSqrt * U₂.1ᵀ * (U₁.1 * U₁.1ᵀ) * U₂.1 * Λ₂.covSqrt := by
      rw [hΛ₁.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Λ₂.posDefInvSqrt * (U₂.1ᵀ * U₂.1) * Λ₂.covSqrt := by
      rw [hU₁', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hU₂, Matrix.mul_one, hΛ₂.posDefInvSqrt_mul_covSqrt]

/-- **Lemma 4.12 (`sampling_algo.tex`, lines 468–478)**: multivariate data-processing reduction of
the covariance-perturbation Hockey-Stick divergence to
$D_{e^{\varepsilon/2}}(z_{\le d} \,\Vert\, \Lambda^{-1/2} U^\top U' \Lambda'^{1/2} z_{\le d})$. -/
theorem priv_anal_multi1_dpi {n₁ n₂ d k : ℕ} (hn₁ : 2 ≤ n₁) (hk : 1 ≤ k)
    {lam0 : ℝ} (hlam0 : 1 ≤ lam0) (hn₂ : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂ : ℝ))
    (hdn : d ≤ n₂) {X X' : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)}
    (hAdj : AdjacentDatasets X X')
    (hscore₁ : (stableCov (covSlice X) lam0 k).2 < k)
    (hscore₁' : (stableCov (covSlice X') lam0 k).2 < k)
    (ε : ℝ) (μ' : EuclideanSpace ℝ (Fin d)) :
    let W := (stableCov (covSlice X) lam0 k).1
    let W' := (stableCov (covSlice X') lam0 k).1
    ∃ (U U' : Matrix.orthogonalGroup (Fin d) ℝ) (Λ Λ' : Matrix (Fin d) (Fin d) ℝ),
      Λ.PosDef ∧ Λ'.PosDef ∧
      (∃ eig : Fin d → ℝ, (∀ i, 0 < eig i) ∧ Λ = diagonal eig) ∧
      (∃ eig' : Fin d → ℝ, (∀ i, 0 < eig' i) ∧ Λ' = diagonal eig') ∧
      stableCovEst W = U.1 * Λ * U.1ᵀ ∧
      stableCovEst W' = U'.1 * Λ' * U'.1ᵀ ∧
      hockeyStickDiv (Real.exp (ε / 2))
          (sphericalReleaseMeasure n₁ n₂ d μ' W)
          (sphericalReleaseMeasure n₁ n₂ d μ' W') =
        hockeyStickDiv (Real.exp (ε / 2)) (firstCoordsLaw n₂ d)
          ((firstCoordsLaw n₂ d).map
            (Λ.posDefInvSqrt * U.1ᵀ * U'.1 * Λ'.covSqrt).toEuclideanLin) := by
  intro W W'
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := by
    have : 0 < 16 * Real.exp 2 * lam0 * (k : ℝ) := by positivity
    linarith
  have hn₂_nat : 0 < 2 * n₂ := by
    have : 0 < n₂ := by exact_mod_cast hn₂_pos
    omega
  obtain ⟨hS_pd, hS'_pd, -, -, -, -⟩ :=
    stable_cov hk hlam0 hn₂ (adjacentDatasets_covSlice hn₂_nat hAdj) hscore₁ hscore₁'
  obtain ⟨U, Λ, hΛ_pd, heig, hS_eq⟩ := exists_orthogonal_posDef_diagonal_of_posDef hS_pd
  obtain ⟨U', Λ', hΛ'_pd, heig', hS'_eq⟩ := exists_orthogonal_posDef_diagonal_of_posDef hS'_pd
  refine ⟨U, U', Λ, Λ', hΛ_pd, hΛ'_pd, heig, heig', hS_eq, hS'_eq, ?_⟩
  let A : Matrix (Fin d) (Fin d) ℝ := U.1 * Λ.covSqrt
  let B : Matrix (Fin d) (Fin d) ℝ := Λ.posDefInvSqrt * U.1ᵀ
  let T : Matrix (Fin d) (Fin d) ℝ := Λ.posDefInvSqrt * U.1ᵀ * U'.1 * Λ'.covSqrt
  have hUtU : U.1ᵀ * U.1 = 1 := Unitary.star_mul_self_of_mem U.2
  have hUUt : U.1 * U.1ᵀ = 1 := Unitary.mul_star_self_of_mem U.2
  have hBA : B * A = 1 := by
    calc (Λ.posDefInvSqrt * U.1ᵀ) * (U.1 * Λ.covSqrt)
      _ = Λ.posDefInvSqrt * (U.1ᵀ * U.1) * Λ.covSqrt := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUtU, Matrix.mul_one, hΛ_pd.posDefInvSqrt_mul_covSqrt]
  have hAT : A * T = U'.1 * Λ'.covSqrt := by
    calc (U.1 * Λ.covSqrt) * (Λ.posDefInvSqrt * U.1ᵀ * U'.1 * Λ'.covSqrt)
      _ = U.1 * (Λ.covSqrt * Λ.posDefInvSqrt) * U.1ᵀ * U'.1 * Λ'.covSqrt := by
        simp only [Matrix.mul_assoc]
      _ = (U.1 * U.1ᵀ) * U'.1 * Λ'.covSqrt := by
        rw [hΛ_pd.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]
      _ = U'.1 * Λ'.covSqrt := by rw [hUUt, Matrix.one_mul]
  have hc_pos : 0 < Real.sqrt ((1 - 1 / (n₁ : ℝ)) * (n₂ : ℝ)) := by
    have hn₁_2 : (2 : ℝ) ≤ (n₁ : ℝ) := Nat.ofNat_le_cast.mpr hn₁
    have : 0 < 1 - 1 / (n₁ : ℝ) := by rw [sub_pos, div_lt_one (by positivity)]; linarith
    positivity
  have hW_rel := sphericalReleaseMeasure_eq_map_firstCoords (n₁ := n₁) hdn μ'
    (by simpa [stableCovEst_def] using hS_pd) U hΛ_pd.posSemidef
    (by simpa [stableCovEst_def] using hS_eq)
  have hW'_rel := sphericalReleaseMeasure_eq_map_firstCoords (n₁ := n₁) hdn μ'
    (by simpa [stableCovEst_def] using hS'_pd) U' hΛ'_pd.posSemidef
    (by simpa [stableCovEst_def] using hS'_eq)
  have hT_meas : Measurable (T.toEuclideanLin : EuclideanSpace ℝ (Fin d) → _) :=
    (LinearMap.toContinuousLinearMap T.toEuclideanLin).continuous.measurable
  have hW'_eq : sphericalReleaseMeasure n₁ n₂ d μ' W' =
      ((firstCoordsLaw n₂ d).map T.toEuclideanLin).map fun t ↦
        μ' + Real.sqrt ((1 - 1 / (n₁ : ℝ)) * (n₂ : ℝ)) • A.toEuclideanLin t := by
    rw [hW'_rel, Measure.map_map
      (by fun_prop : Measurable fun t : EuclideanSpace ℝ (Fin d) ↦
        μ' + Real.sqrt ((1 - 1 / (n₁ : ℝ)) * (n₂ : ℝ)) • A.toEuclideanLin t) hT_meas]
    congr 1; funext t; simp only [Function.comp_apply]; congr 2; ext i
    change ((U'.1 * Λ'.covSqrt) *ᵥ t.ofLp) i = (A *ᵥ (T *ᵥ t.ofLp)) i
    rw [mulVec_mulVec, hAT]
  rw [hW_rel, hW'_eq]
  exact hockeyStickDiv_affine_map_eq (Real.exp (ε / 2)) (firstCoordsLaw n₂ d)
    ((firstCoordsLaw n₂ d).map T.toEuclideanLin) μ' hc_pos.ne' hBA

/-- Explicit density $f_T(t)$ of $T = \Lambda^{-1/2} U^\top U' \Lambda'^{1/2} z_{\le d}$ on
$\mathbb{R}^d$, written in terms of $s = U t$ and
$M = \widehat{\Sigma}^{1/2} \widehat{\Sigma}'^{-1} \widehat{\Sigma}^{1/2}$. -/
def tDensityReal (n₂ d : ℕ) (U S_hat S_hat' : Matrix (Fin d) (Fin d) ℝ)
    (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let M : Matrix (Fin d) (Fin d) ℝ := S_hat.covSqrt * S_hat'⁻¹ * S_hat.covSqrt
  let s : EuclideanSpace ℝ (Fin d) := U.toEuclideanLin t
  let q : ℝ := s.ofLp ⬝ᵥ (M *ᵥ s.ofLp)
  if q < 1 then
    Real.sqrt M.det *
      (Real.Gamma ((n₂ : ℝ) / 2) /
        (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (((n₂ : ℝ) - (d : ℝ)) / 2))) *
      (1 - q) ^ (((n₂ : ℝ) - (d : ℝ)) / 2 - 1)
  else 0

/-- Unfolding identity for `tDensityReal`. -/
theorem tDensityReal_def (n₂ d : ℕ) (U S_hat S_hat' : Matrix (Fin d) (Fin d) ℝ)
    (t : EuclideanSpace ℝ (Fin d)) :
    tDensityReal n₂ d U S_hat S_hat' t =
      let M : Matrix (Fin d) (Fin d) ℝ := S_hat.covSqrt * S_hat'⁻¹ * S_hat.covSqrt
      let s : EuclideanSpace ℝ (Fin d) := U.toEuclideanLin t
      let q : ℝ := s.ofLp ⬝ᵥ (M *ᵥ s.ofLp)
      if q < 1 then
        Real.sqrt M.det *
          (Real.Gamma ((n₂ : ℝ) / 2) /
            (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (((n₂ : ℝ) - (d : ℝ)) / 2))) *
          (1 - q) ^ (((n₂ : ℝ) - (d : ℝ)) / 2 - 1)
      else 0 := rfl

theorem tDensityReal_of_lt (n₂ d : ℕ) {U S_hat S_hat' : Matrix (Fin d) (Fin d) ℝ}
    {t : EuclideanSpace ℝ (Fin d)}
    (hq : (U.toEuclideanLin t).ofLp ⬝ᵥ
      ((S_hat.covSqrt * S_hat'⁻¹ * S_hat.covSqrt) *ᵥ (U.toEuclideanLin t).ofLp) < 1) :
    tDensityReal n₂ d U S_hat S_hat' t =
      Real.sqrt (S_hat.covSqrt * S_hat'⁻¹ * S_hat.covSqrt).det *
        (Real.Gamma ((n₂ : ℝ) / 2) /
          (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (((n₂ : ℝ) - (d : ℝ)) / 2))) *
        (1 - (U.toEuclideanLin t).ofLp ⬝ᵥ
          ((S_hat.covSqrt * S_hat'⁻¹ * S_hat.covSqrt) *ᵥ (U.toEuclideanLin t).ofLp)) ^
          (((n₂ : ℝ) - (d : ℝ)) / 2 - 1) := ite_eq_left hq

theorem tDensityReal_of_le (n₂ d : ℕ) {U S_hat S_hat' : Matrix (Fin d) (Fin d) ℝ}
    {t : EuclideanSpace ℝ (Fin d)}
    (hq : 1 ≤ (U.toEuclideanLin t).ofLp ⬝ᵥ
      ((S_hat.covSqrt * S_hat'⁻¹ * S_hat.covSqrt) *ᵥ (U.toEuclideanLin t).ofLp)) :
    tDensityReal n₂ d U S_hat S_hat' t = 0 := ite_eq_right (not_lt.mpr hq)

/-- `tDensityReal` is measurable in $t$. -/
@[fun_prop]
theorem measurable_tDensityReal (n₂ d : ℕ) (U S_hat S_hat' : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (tDensityReal n₂ d U S_hat S_hat') := by
  unfold tDensityReal
  have hq := measurable_ortho_quadForm U (S_hat.covSqrt * S_hat'⁻¹ * S_hat.covSqrt)
  exact Measurable.ite (measurableSet_lt hq measurable_const)
    (measurable_const.mul ((measurable_const.sub hq).pow_const _)) measurable_const

/-- Positive definiteness, matrix square root, and inverse of an orthogonal diagonalization
$S = U \Lambda U^\top$. -/
theorem covSqrt_and_inv_of_conj {d : ℕ} (U : Matrix.orthogonalGroup (Fin d) ℝ)
    {Λ : Matrix (Fin d) (Fin d) ℝ} (hΛ : Λ.PosDef) :
    let S := U.1 * Λ * U.1ᵀ
    S.PosDef ∧ S.covSqrt = U.1 * Λ.covSqrt * U.1ᵀ ∧ S⁻¹ = U.1 * Λ⁻¹ * U.1ᵀ := by
  intro S
  have hU_mul : U.1 * U.1ᵀ = 1 := Unitary.mul_star_self_of_mem U.2
  have hUt_mul : U.1ᵀ * U.1 = 1 := Unitary.star_mul_self_of_mem U.2
  have hS_pd : S.PosDef := posDef_orthogonal_conj U hΛ
  have hC_psd : (U.1 * Λ.covSqrt * U.1ᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hΛ.posDef_covSqrt.posSemidef.mul_mul_conjTranspose_same U.1
  have hC_sq : (U.1 * Λ.covSqrt * U.1ᵀ) * (U.1 * Λ.covSqrt * U.1ᵀ) = S := by
    calc (U.1 * Λ.covSqrt * U.1ᵀ) * (U.1 * Λ.covSqrt * U.1ᵀ)
      _ = U.1 * Λ.covSqrt * (U.1ᵀ * U.1) * Λ.covSqrt * U.1ᵀ := by simp only [Matrix.mul_assoc]
      _ = U.1 * (Λ.covSqrt * Λ.covSqrt) * U.1ᵀ := by
        rw [hUt_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = S := by rw [hΛ.posSemidef.covSqrt_mul_self]
  have hinv : S⁻¹ = U.1 * Λ⁻¹ * U.1ᵀ := by
    refine inv_eq_right_inv ?_
    calc S * (U.1 * Λ⁻¹ * U.1ᵀ)
      _ = U.1 * Λ * (U.1ᵀ * U.1) * Λ⁻¹ * U.1ᵀ := by simp only [S, Matrix.mul_assoc]
      _ = U.1 * (Λ * Λ⁻¹) * U.1ᵀ := by rw [hUt_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hΛ.det_pos.ne'), Matrix.mul_one, hU_mul]
  exact ⟨hS_pd, ((hS_pd.posSemidef.eq_covSqrt_iff hC_psd).mpr hC_sq).symm, hinv⟩

/-- **Lemma 4.13 (`sampling_algo.tex`, lines 510–517)**: exact Lebesgue density of the transformed
random variable $T = \Lambda^{-1/2} U^\top U' \Lambda'^{1/2} z_{\le d}$. -/
theorem t_density {n₂ d : ℕ} (hdn : d < n₂)
    {U U' : Matrix.orthogonalGroup (Fin d) ℝ} {Λ Λ' : Matrix (Fin d) (Fin d) ℝ}
    (hΛ : Λ.PosDef) (hΛ' : Λ'.PosDef) :
    let S_hat := U.1 * Λ * U.1ᵀ
    let S_hat' := U'.1 * Λ' * U'.1ᵀ
    let T_mat := Λ.posDefInvSqrt * U.1ᵀ * U'.1 * Λ'.covSqrt
    (firstCoordsLaw n₂ d).map T_mat.toEuclideanLin =
      volume.withDensity fun t ↦ ENNReal.ofReal (tDensityReal n₂ d U.1 S_hat S_hat' t) := by
  intro S_hat S_hat' T_mat
  obtain ⟨hS_pd, hS_sqrt, -⟩ := covSqrt_and_inv_of_conj U hΛ
  obtain ⟨hS'_pd, -, hS'_inv⟩ := covSqrt_and_inv_of_conj U' hΛ'
  let M : Matrix (Fin d) (Fin d) ℝ := S_hat.covSqrt * S_hat'⁻¹ * S_hat.covSqrt
  have hM_pd : M.PosDef :=
    posDef_conj_of_posDef hS'_pd.inv (isSymm_covSqrt S_hat) hS_pd.covSqrt_mul_posDefInvSqrt
  let H_mat : Matrix (Fin d) (Fin d) ℝ := Λ'.posDefInvSqrt * U'.1ᵀ * U.1 * Λ.covSqrt
  have hTH : T_mat * H_mat = 1 := mul_diag_ortho_inv_eq_one U' U hΛ' hΛ
  have hHT : H_mat * T_mat = 1 := mul_diag_ortho_inv_eq_one U U' hΛ hΛ'
  have hleft : Function.LeftInverse T_mat.toEuclideanLin H_mat.toEuclideanLin := fun y ↦ by
    ext i; change (T_mat *ᵥ (H_mat *ᵥ y.ofLp)) i = y i; rw [mulVec_mulVec, hTH, one_mulVec]
  have hright : Function.RightInverse T_mat.toEuclideanLin H_mat.toEuclideanLin := fun x ↦ by
    ext i; change (H_mat *ᵥ (T_mat *ᵥ x.ofLp)) i = x i; rw [mulVec_mulVec, hHT, one_mulVec]
  let JH := LinearMap.toContinuousLinearMap H_mat.toEuclideanLin
  have hUtU : U.1ᵀ * U.1 = 1 := Unitary.star_mul_self_of_mem U.2
  have hM_fac : U.1ᵀ * M * U.1 = H_matᵀ * H_mat := by
    have hHt : H_matᵀ = Λ.covSqrt * U.1ᵀ * U'.1 * Λ'.posDefInvSqrt := by
      dsimp [H_mat]; simp only [transpose_mul, transpose_transpose, (isSymm_covSqrt Λ).eq,
        hΛ'.isSymm_posDefInvSqrt.eq, Matrix.mul_assoc]
    calc U.1ᵀ * M * U.1
      _ = (U.1ᵀ * U.1) * Λ.covSqrt * U.1ᵀ * U'.1 * (Λ'.posDefInvSqrt * Λ'.posDefInvSqrt) *
            U'.1ᵀ * U.1 * Λ.covSqrt * (U.1ᵀ * U.1) := by
        dsimp [M]; rw [hS_sqrt, hS'_inv, ← hΛ'.posDefInvSqrt_mul_self]; simp only [Matrix.mul_assoc]
      _ = H_matᵀ * H_mat := by
        rw [hUtU, Matrix.one_mul, Matrix.mul_one, hHt]
        dsimp [H_mat]; simp only [Matrix.mul_assoc]
  have hH_det_sq : H_mat.det ^ 2 = M.det := by
    have hdet_U : (U.1ᵀ * M * U.1).det = M.det := by
      calc (U.1ᵀ * M * U.1).det
        _ = (U.1ᵀ * M).det * U.1.det := det_mul (U.1ᵀ * M) U.1
        _ = U.1ᵀ.det * M.det * U.1.det := by rw [det_mul U.1ᵀ M]
        _ = (U.1ᵀ.det * U.1.det) * M.det := by ring
        _ = (U.1ᵀ * U.1).det * M.det := by rw [← det_mul U.1ᵀ U.1]
        _ = M.det := by rw [hUtU, det_one, one_mul]
    rw [← hdet_U, hM_fac, det_mul H_matᵀ H_mat, det_transpose H_mat, sq]
  have hJH_det : |JH.det| = Real.sqrt M.det := by
    rw [show JH.det = H_mat.det from LinearMap.det_toLpLin 2 H_mat, ← Real.sqrt_sq_eq_abs,
      hH_det_sq]
  have hT_meas : Measurable (T_mat.toEuclideanLin : EuclideanSpace ℝ (Fin d) → _) :=
    (LinearMap.toContinuousLinearMap T_mat.toEuclideanLin).continuous.measurable
  rw [firstCoordsLaw_eq_withDensity hdn,
    map_withDensity_of_inverse_fderiv hT_meas hleft hright (fun y ↦ JH.hasFDerivAt)]
  refine withDensity_congr_ae (.of_forall fun t ↦ congrArg ENNReal.ofReal ?_)
  have hnorm_sq : ‖H_mat.toEuclideanLin t‖ ^ 2 =
      (U.1.toEuclideanLin t).ofLp ⬝ᵥ (M *ᵥ (U.1.toEuclideanLin t).ofLp) := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (H_mat *ᵥ t.ofLp) ⬝ᵥ (H_mat *ᵥ t.ofLp) = (U.1 *ᵥ t.ofLp) ⬝ᵥ (M *ᵥ (U.1 *ᵥ t.ofLp))
    calc (H_mat *ᵥ t.ofLp) ⬝ᵥ (H_mat *ᵥ t.ofLp)
      _ = (H_matᵀ *ᵥ (H_mat *ᵥ t.ofLp)) ⬝ᵥ t.ofLp := by
        rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = ((U.1ᵀ * M * U.1) *ᵥ t.ofLp) ⬝ᵥ t.ofLp := by rw [mulVec_mulVec, ← hM_fac]
      _ = (U.1ᵀ *ᵥ (M *ᵥ (U.1 *ᵥ t.ofLp))) ⬝ᵥ t.ofLp := by
        rw [← mulVec_mulVec, ← mulVec_mulVec]
      _ = (U.1 *ᵥ t.ofLp) ⬝ᵥ (M *ᵥ (U.1 *ᵥ t.ofLp)) := by
        rw [mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
  rw [hJH_det, unitSphereProjPDFReal_def, tDensityReal_def]
  change (if ‖H_mat.toEuclideanLin t‖ ^ 2 < 1 then _ else 0) * Real.sqrt M.det =
    if (U.1.toEuclideanLin t).ofLp ⬝ᵥ (M *ᵥ (U.1.toEuclideanLin t).ofLp) < 1 then _ else 0
  rw [hnorm_sq]; split_ifs <;> ring

/-- **Lemma 4.15 (`sampling_algo.tex`, lines 557–563)**: multivariate sufficient condition
ensuring $f_{z_{\le d}}(t) \le e^{\varepsilon/2} f_T(t)$ and
$\ln(f_{z_{\le d}}(t) / f_T(t)) \le \varepsilon / 2$ whenever
$s^\top M s \le \frac{1}{2}$ and $s^\top (M - I_d) s \le \frac{\varepsilon}{4 n_2}$, where
$s = U t$ and $M = \widehat{\Sigma}^{1/2} \widehat{\Sigma}'^{-1} \widehat{\Sigma}^{1/2}$. -/
theorem priv_anal_multi1_suff_cond {n₂ d : ℕ} (hdn : d + 2 < n₂)
    {U U' : Matrix.orthogonalGroup (Fin d) ℝ} {Λ Λ' : Matrix (Fin d) (Fin d) ℝ}
    (hΛ : Λ.PosDef) (hΛ' : Λ'.PosDef) {ε γ : ℝ} (hγ0 : 0 ≤ γ) (hγε : γ ≤ ε / 4)
    (hε1 : ε ≤ 1)
    (htr_inv : ((U.1 * Λ * U.1ᵀ).posDefInvSqrt * (U'.1 * Λ' * U'.1ᵀ) *
        (U.1 * Λ * U.1ᵀ).posDefInvSqrt - 1).traceNorm ≤ (1 + 2 * γ) * γ)
    {t : EuclideanSpace ℝ (Fin d)}
    (hsM_half : (U.1.toEuclideanLin t).ofLp ⬝ᵥ
        (((U.1 * Λ * U.1ᵀ).covSqrt * (U'.1 * Λ' * U'.1ᵀ)⁻¹ *
          (U.1 * Λ * U.1ᵀ).covSqrt) *ᵥ (U.1.toEuclideanLin t).ofLp) ≤ 1 / 2)
    (hsM_diff : (U.1.toEuclideanLin t).ofLp ⬝ᵥ
        ((((U.1 * Λ * U.1ᵀ).covSqrt * (U'.1 * Λ' * U'.1ᵀ)⁻¹ *
          (U.1 * Λ * U.1ᵀ).covSqrt) - 1) *ᵥ (U.1.toEuclideanLin t).ofLp) ≤
      ε / (4 * (n₂ : ℝ)))
    (ht_norm : ‖t‖ ^ 2 < 1) :
    0 < unitSphereProjPDFReal n₂ d t ∧
      0 < tDensityReal n₂ d U.1 (U.1 * Λ * U.1ᵀ) (U'.1 * Λ' * U'.1ᵀ) t ∧
      Real.log (unitSphereProjPDFReal n₂ d t /
        tDensityReal n₂ d U.1 (U.1 * Λ * U.1ᵀ) (U'.1 * Λ' * U'.1ᵀ) t) ≤ ε / 2 ∧
      unitSphereProjPDFReal n₂ d t ≤
        Real.exp (ε / 2) *
          tDensityReal n₂ d U.1 (U.1 * Λ * U.1ᵀ) (U'.1 * Λ' * U'.1ᵀ) t := by
  set S_hat := U.1 * Λ * U.1ᵀ; set S_hat' := U'.1 * Λ' * U'.1ᵀ
  set M := S_hat.covSqrt * S_hat'⁻¹ * S_hat.covSqrt
  set M' := S_hat.posDefInvSqrt * S_hat' * S_hat.posDefInvSqrt
  set s := U.1.toEuclideanLin t
  have hS_pd : S_hat.PosDef := (covSqrt_and_inv_of_conj U hΛ).1
  have hS'_pd : S_hat'.PosDef := (covSqrt_and_inv_of_conj U' hΛ').1
  have hM_pd : M.PosDef :=
    posDef_conj_of_posDef hS'_pd.inv (isSymm_covSqrt S_hat) hS_pd.covSqrt_mul_posDefInvSqrt
  have hM'_pd : M'.PosDef :=
    posDef_conj_of_posDef hS'_pd hS_pd.isSymm_posDefInvSqrt hS_pd.posDefInvSqrt_mul_covSqrt
  have hM_inv : M⁻¹ = M' := by
    refine inv_eq_right_inv ?_
    calc M * M'
      _ = S_hat.covSqrt * S_hat'⁻¹ * (S_hat.covSqrt * S_hat.posDefInvSqrt) *
            S_hat' * S_hat.posDefInvSqrt := by simp only [M, M', Matrix.mul_assoc]
      _ = S_hat.covSqrt * (S_hat'⁻¹ * S_hat') * S_hat.posDefInvSqrt := by
        rw [hS_pd.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS'_pd.det_pos.ne'), Matrix.mul_one,
          hS_pd.covSqrt_mul_posDefInvSqrt]
  have hs_norm_eq : ‖s‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [show ‖s‖ = ‖t‖ from norm_toEuclideanLin_unitary U t]
  have hq_lt1 : s.ofLp ⬝ᵥ (M *ᵥ s.ofLp) < 1 := by linarith
  have hpdf_pos := unitSphereProjPDFReal_pos (by omega : d < n₂) ht_norm
  set Cnorm : ℝ := Real.Gamma ((n₂ : ℝ) / 2) /
    (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (((n₂ : ℝ) - (d : ℝ)) / 2))
  have hC_pos : 0 < Cnorm := by
    have h1 := Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n₂) two_pos)
    have h2 := Real.Gamma_pos_of_pos
      (div_pos (sub_pos.mpr (Nat.cast_lt.mpr (by omega : d < n₂)) : (0 : ℝ) < (n₂ : ℝ) - d)
        two_pos)
    have h3 := Real.rpow_pos_of_pos Real.pi_pos ((d : ℝ) / 2)
    dsimp [Cnorm]; positivity
  have hq_nn : 0 ≤ s.ofLp ⬝ᵥ (M *ᵥ s.ofLp) := by
    simpa [star_trivial] using hM_pd.posSemidef.dotProduct_mulVec_nonneg s.ofLp
  have h1q_pos : 0 < 1 - s.ofLp ⬝ᵥ (M *ᵥ s.ofLp) := by linarith
  have ht_pos : 0 < tDensityReal n₂ d U.1 S_hat S_hat' t := by
    rw [tDensityReal_of_lt n₂ d hq_lt1]
    have := Real.sqrt_pos.mpr hM_pd.det_pos
    have := Real.rpow_pos_of_pos h1q_pos (((n₂ : ℝ) - (d : ℝ)) / 2 - 1); positivity
  have hratio_eq : unitSphereProjPDFReal n₂ d t / tDensityReal n₂ d U.1 S_hat S_hat' t =
      Real.sqrt M'.det *
        ((1 - ‖s‖ ^ 2) / (1 - s.ofLp ⬝ᵥ (M *ᵥ s.ofLp))) ^ (((n₂ : ℝ) - (d : ℝ) - 2) / 2) := by
    rw [unitSphereProjPDFReal_of_lt n₂ d ht_norm, tDensityReal_of_lt n₂ d hq_lt1, ← hs_norm_eq]
    rw [show S_hat.covSqrt * S_hat'⁻¹ * S_hat.covSqrt = M from rfl,
      show U.1.toEuclideanLin t = s from rfl,
      show ((n₂ : ℝ) - (d : ℝ)) / 2 - 1 = ((n₂ : ℝ) - (d : ℝ) - 2) / 2 by ring,
      Real.div_rpow (by linarith) h1q_pos.le]
    have hdet_inv : (Real.sqrt M.det)⁻¹ = Real.sqrt M'.det := by
      rw [← hM_inv, det_nonsing_inv, Ring.inverse_eq_inv', Real.sqrt_inv]
    have hpow_ne : (1 - s.ofLp ⬝ᵥ (M *ᵥ s.ofLp)) ^ (((n₂ : ℝ) - (d : ℝ) - 2) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos h1q_pos _).ne'
    have hdet_ne : Real.sqrt M.det ≠ 0 := (Real.sqrt_pos.mpr hM_pd.det_pos).ne'
    calc (Cnorm * (1 - ‖s‖ ^ 2) ^ (((n₂ : ℝ) - (d : ℝ) - 2) / 2)) /
          (Real.sqrt M.det * Cnorm *
            (1 - s.ofLp ⬝ᵥ (M *ᵥ s.ofLp)) ^ (((n₂ : ℝ) - (d : ℝ) - 2) / 2))
      _ = (Real.sqrt M.det)⁻¹ * ((1 - ‖s‖ ^ 2) ^ (((n₂ : ℝ) - (d : ℝ) - 2) / 2) /
            (1 - s.ofLp ⬝ᵥ (M *ᵥ s.ofLp)) ^ (((n₂ : ℝ) - (d : ℝ) - 2) / 2)) := by
          field_simp [hC_pos.ne', hdet_ne, hpow_ne]
      _ = _ := by rw [hdet_inv]
  have hfrac_pos : 0 < (1 - ‖s‖ ^ 2) / (1 - s.ofLp ⬝ᵥ (M *ᵥ s.ofLp)) :=
    div_pos (by linarith) h1q_pos
  have hlog_eq : Real.log (unitSphereProjPDFReal n₂ d t / tDensityReal n₂ d U.1 S_hat S_hat' t) =
      (1 / 2 : ℝ) * Real.log M'.det + ((n₂ : ℝ) - (d : ℝ) - 2) / 2 *
        Real.log ((1 - ‖s‖ ^ 2) / (1 - s.ofLp ⬝ᵥ (M *ᵥ s.ofLp))) := by
    rw [hratio_eq, Real.log_mul (Real.sqrt_pos.mpr hM'_pd.det_pos).ne'
        (Real.rpow_pos_of_pos hfrac_pos _).ne',
      Real.log_sqrt hM'_pd.det_pos.le, Real.log_rpow hfrac_pos]; ring
  have hlog_le : Real.log (unitSphereProjPDFReal n₂ d t /
      tDensityReal n₂ d U.1 S_hat S_hat' t) ≤ ε / 2 := by
    rw [hlog_eq]
    exact (priv_anal_multi1_suff_cond_log_ratio (by omega) hM'_pd hγ0 hγε hε1 htr_inv
      (by rwa [hs_norm_eq]) hsM_half hsM_diff).2.2
  have hle_exp := (div_le_iff₀ ht_pos).mp
    ((Real.log_le_iff_le_exp (div_pos hpdf_pos ht_pos)).mp hlog_le)
  exact ⟨hpdf_pos, ht_pos, hlog_le, hle_exp⟩

end MultivariateCovReductionAndDensity

end Papers.arxiv_2503_01766
end
