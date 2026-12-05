module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsukasa Yoshida, Kazuho Watanabe,
   "Empirical Bayes Estimation for Lasso-Type Regularizers: Analysis of Automatic Relevance
   Determination", arXiv:2501.11280v2, https://arxiv.org/abs/2501.11280v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2501_11280.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2501_11280.Regularizers

/-!
# Group Lasso Loss and Marginal Likelihood Reductions under Whitening

Complete formalization of Proposition 1 (`\label{prop: Z_GL Reduction of loss function}`) and
Proposition 2 (`\label{prop: Z_GL Reduction of Matrices}`), together with Appendix A and Appendix B
of Yoshida and Watanabe (`main.tex`, Section 3.1 and Appendices A–B).

## Main declarations

- `Papers.arxiv_2501_11280.IsWhitened.submatrix`: column restriction of a whitened matrix to a
  group `g` inherits whitening.
- `Papers.arxiv_2501_11280.subvec`: restriction `w_g : EuclideanSpace ℝ g` of
  `w : EuclideanSpace ℝ (Fin m)` to a group `g : Finset (Fin m)`.
- `Papers.arxiv_2501_11280.nonOverlappingGroupLassoReg`,
  `Papers.arxiv_2501_11280.nonOverlappingGroupLassoLoss`,
  `Papers.arxiv_2501_11280.nonOverlappingGroupLassoZ`: multi-group non-overlapping group-lasso
  regularizer $\sum_{g \in \mathfrak{G}} \lambda_g \|w_g\|_2$, loss $\tilde{L}(w)$, and joint
  marginal likelihood $Z(\{\lambda_g\}_{g \in \mathfrak{G}})$.
- `Papers.arxiv_2501_11280.nonOverlappingGroupLassoLoss_eq_sum` (Appendix A): under
  $\Phi^\top \Phi = n I_m$ and a partition $\mathfrak{G}$ of `Fin m`, $\tilde{L}(w)$ decomposes into
  a constant plus the sum of single-group losses.
- `Papers.arxiv_2501_11280.nonOverlappingGroupLassoZ_factorization`,
  `Papers.arxiv_2501_11280.eb_nonOverlappingGroupLasso_iff_singleGroup`,
  `Papers.arxiv_2501_11280.isEBDivergentMax_nonOverlappingGroupLasso_iff_singleGroup`,
  `Papers.arxiv_2501_11280.quasiconcaveOn_nonOverlappingGroupLasso_iff_singleGroup`,
  `Papers.arxiv_2501_11280.nonOverlappingGroupLasso_eb_iff_singleGroup_marginalLikelihoodGL`
  (Proposition 1): exact factorization of $Z(\{\lambda_g\})$ over $g \in \mathfrak{G}$ and
  reduction of empirical Bayes optimization in each $\lambda_g$ to a single-group group-lasso
  marginal likelihood.
- `Papers.arxiv_2501_11280.whitenedGLIntegral`,
  `Papers.arxiv_2501_11280.marginalLikelihoodGL_eq_const_mul_pow_mul_whitenedGLIntegral`
  (Proposition 2): under $\Phi^\top \Phi = n I_m$ ($n > 0$), $Z_{\mathrm{GL}}(\lambda)$ equals an
  explicit positive $\lambda$-independent constant times
  $\lambda^m \int \exp\bigl(-\frac{1}{2}\|\tilde{y} - w\|_2^2
    - \frac{\lambda}{\sqrt{n}}\|w\|_2\bigr)\,dw$.
- `Papers.arxiv_2501_11280.whitenedGLIntegral_eq_of_norm_eq`: radial rotational invariance
  showing `whitenedGLIntegral` depends on $\tilde{y}$ solely through $\|\tilde{y}\|_2$.

## Source correspondence (`main.tex`)

- Proposition 1 (`\label{prop: Z_GL Reduction of loss function}`, lines 254–268; Appendix A,
  `\label{sec: Proof of Prop. Z_GL Reduction of loss function}`, lines 534–562):
  `IsWhitened.submatrix`, `nonOverlappingGroupLassoLoss_eq_sum`,
  `nonOverlappingGroupLassoZ_factorization`, `eb_nonOverlappingGroupLasso_iff_singleGroup`,
  `isEBDivergentMax_nonOverlappingGroupLasso_iff_singleGroup`,
  `quasiconcaveOn_nonOverlappingGroupLasso_iff_singleGroup`,
  `nonOverlappingGroupLasso_eb_iff_singleGroup_marginalLikelihoodGL`.
- Proposition 2 (`\label{prop: Z_GL Reduction of Matrices}`, lines 304–317; Appendix B,
  `\label{sec: Proof of Prop. Z_GL Reduction of Matrices}`, lines 565–575):
  `whitenedGLIntegral`, `marginalLikelihoodGL_eq_const_mul_pow_mul_whitenedGLIntegral`,
  `whitenedGLIntegral_eq_of_norm_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2501_11280

/-! ### Algebraic consequences of the whitening condition `Φᵀ Φ = n I_m` -/

/-- Under `IsWhitened Phi`, `⟪Φ w, Φ v⟫ = n * ⟪w, v⟫` for all `w, v : EuclideanSpace ℝ (Fin m)`. -/
theorem IsWhitened.inner_toEuclideanLin {n m : ℕ} {Phi : Matrix (Fin n) (Fin m) ℝ}
    (hPhi : IsWhitened Phi) (w v : EuclideanSpace ℝ (Fin m)) :
    ⟪Matrix.toEuclideanLin Phi w, Matrix.toEuclideanLin Phi v⟫ = (n : ℝ) * ⟪w, v⟫ := by
  have h1 : ⟪Matrix.toEuclideanLin Phi w, Matrix.toEuclideanLin Phi v⟫ =
      ⟪Matrix.toEuclideanLin (Phiᵀ * Phi) w, v⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have hl : ∑ i : Fin n, (Matrix.toEuclideanLin Phi v).ofLp i *
        (Matrix.toEuclideanLin Phi w).ofLp i =
        ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin m, Phi i j * v.ofLp j * Phi i k * w.ofLp k := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hr : ∑ j : Fin m, v.ofLp j * (Matrix.toEuclideanLin (Phiᵀ * Phi) w).ofLp j =
        ∑ j : Fin m, ∑ k : Fin m, ∑ i : Fin n, Phi i j * v.ofLp j * Phi i k * w.ofLp k := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hl, hr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
  rw [h1, isWhitened_iff.mp hPhi]
  have hsmul :
      Matrix.toEuclideanLin ((n : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) w = (n : ℝ) • w := by
    ext j
    simp [Matrix.toEuclideanLin]
  rw [hsmul, inner_smul_left]
  simp

/-- Under `IsWhitened Phi`, `‖Φ w‖^2 = n * ‖w‖^2`. -/
theorem IsWhitened.norm_sq_toEuclideanLin {n m : ℕ} {Phi : Matrix (Fin n) (Fin m) ℝ}
    (hPhi : IsWhitened Phi) (w : EuclideanSpace ℝ (Fin m)) :
    ‖Matrix.toEuclideanLin Phi w‖ ^ 2 = (n : ℝ) * ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hPhi.inner_toEuclideanLin, real_inner_self_eq_norm_sq]

/-- Completing the square for `(1/2) * ‖y - Φ w‖^2` under `IsWhitened Phi` and `n > 0`. -/
theorem IsWhitened.half_norm_sub_sq_eq {n m : ℕ} {Phi : Matrix (Fin n) (Fin m) ℝ}
    (hPhi : IsWhitened Phi) (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin m)) :
    (1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin Phi w‖ ^ 2 =
      (n : ℝ) / 2 * ‖w - ((n : ℝ)⁻¹ • Matrix.toEuclideanLin Phiᵀ y)‖ ^ 2 +
        ((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖whitenedResponse Phi y‖ ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_adj : ⟪y, Matrix.toEuclideanLin Phi w⟫ = ⟪Matrix.toEuclideanLin Phiᵀ y, w⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h_white_norm : ‖whitenedResponse Phi y‖ ^ 2 =
      (n : ℝ)⁻¹ * ‖Matrix.toEuclideanLin Phiᵀ y‖ ^ 2 := by
    rw [whitenedResponse_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
  rw [norm_sub_sq_real, norm_sub_sq_real, hPhi.norm_sq_toEuclideanLin, h_adj, h_white_norm,
    inner_smul_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow,
    real_inner_comm]
  field_simp [hn_pos.ne']
  ring

/-- Restricting the columns of a whitened matrix `Phi` to a group `g : Finset (Fin m)` via an
indexing equivalence `e : Fin g.card ≃ g` produces a whitened `n × #g` matrix `Phi_g`. -/
theorem IsWhitened.submatrix {n m : ℕ} {Phi : Matrix (Fin n) (Fin m) ℝ}
    (hPhi : IsWhitened Phi) (g : Finset (Fin m)) (e : Fin g.card ≃ g) :
    IsWhitened (Phi.submatrix id (Subtype.val ∘ e)) := by
  rw [isWhitened_iff] at hPhi ⊢
  ext j₁ j₂
  have h_entry :
      ((Phi.submatrix id (Subtype.val ∘ e))ᵀ * (Phi.submatrix id (Subtype.val ∘ e))) j₁ j₂ =
        (Phiᵀ * Phi) (e j₁).1 (e j₂).1 := by
    simp [Matrix.mul_apply]
  rw [h_entry, hPhi]
  simp [Matrix.smul_apply, Matrix.one_apply]

/-! ### Proposition 1: Non-overlapping multi-group group lasso reduction -/

/-- Restriction `w_g` of `w : EuclideanSpace ℝ (Fin m)` to an index subset `g : Finset (Fin m)`. -/
def subvec {m : ℕ} (g : Finset (Fin m)) (w : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ g :=
  WithLp.toLp 2 fun i : g ↦ w.ofLp i.1

/-- Unfolding formula for `subvec`. -/
theorem subvec_def {m : ℕ} (g : Finset (Fin m)) (w : EuclideanSpace ℝ (Fin m)) :
    subvec g w = WithLp.toLp 2 fun i : g ↦ w.ofLp i.1 := by
  rw [subvec]

/-- Coordinatewise evaluation of `subvec`. -/
@[simp, grind =]
theorem subvec_apply {m : ℕ} (g : Finset (Fin m)) (w : EuclideanSpace ℝ (Fin m)) (i : g) :
    (subvec g w).ofLp i = w.ofLp i.1 := by
  rw [subvec_def]

@[simp, grind =]
theorem norm_sq_subvec {m : ℕ} (g : Finset (Fin m)) (w : EuclideanSpace ℝ (Fin m)) :
    ‖subvec g w‖ ^ 2 = ∑ i ∈ g, (w.ofLp i) ^ 2 := by
  rw [subvec_def, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Finset.sum_coe_sort g fun i ↦ (w.ofLp i) ^ 2

/-- Partition decomposition of squared Euclidean norms: if `G` is a `Finpartition` of `Fin m`,
`∑ g ∈ G.parts, ‖subvec g w‖^2 = ‖w‖^2`. -/
theorem sum_norm_sq_subvec_eq {m : ℕ} (G : Finpartition (Finset.univ : Finset (Fin m)))
    (w : EuclideanSpace ℝ (Fin m)) :
    (∑ g ∈ G.parts, ‖subvec g w‖ ^ 2) = ‖w‖ ^ 2 := by
  simp_rw [norm_sq_subvec]
  have hbi := Finset.sum_biUnion (s := G.parts) (t := id) (f := fun i : Fin m ↦ (w.ofLp i) ^ 2)
    G.supIndep.pairwiseDisjoint
  dsimp only [id] at hbi
  rw [← hbi, G.biUnion_parts, PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- Non-overlapping multi-group regularizer `∑ g ∈ G.parts, lam g * ‖w_g‖_2` (Proposition 1). -/
def nonOverlappingGroupLassoReg {m : ℕ} (G : Finpartition (Finset.univ : Finset (Fin m)))
    (lam : Finset (Fin m) → ℝ) (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ g ∈ G.parts, lam g * ‖subvec g w‖

/-- Unfolding formula for `nonOverlappingGroupLassoReg`. -/
theorem nonOverlappingGroupLassoReg_def {m : ℕ}
    (G : Finpartition (Finset.univ : Finset (Fin m))) (lam : Finset (Fin m) → ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    nonOverlappingGroupLassoReg G lam w = ∑ g ∈ G.parts, lam g * ‖subvec g w‖ := by
  rw [nonOverlappingGroupLassoReg]

/-- Multi-group loss `L̃(w) = (1/2) * ‖y - Φ w‖_2^2 + ∑ g ∈ G.parts, λ_g * ‖w_g‖_2`
(Proposition 1, Eq. (10)). -/
def nonOverlappingGroupLassoLoss {n m : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (Phi : Matrix (Fin n) (Fin m) ℝ) (G : Finpartition (Finset.univ : Finset (Fin m)))
    (lam : Finset (Fin m) → ℝ) (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin Phi w‖ ^ 2 + nonOverlappingGroupLassoReg G lam w

/-- Unfolding formula for `nonOverlappingGroupLassoLoss`. -/
theorem nonOverlappingGroupLassoLoss_def {n m : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (Phi : Matrix (Fin n) (Fin m) ℝ) (G : Finpartition (Finset.univ : Finset (Fin m)))
    (lam : Finset (Fin m) → ℝ) (w : EuclideanSpace ℝ (Fin m)) :
    nonOverlappingGroupLassoLoss y Phi G lam w =
      (1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin Phi w‖ ^ 2 +
        nonOverlappingGroupLassoReg G lam w := by
  rw [nonOverlappingGroupLassoLoss]

/-- Appendix A loss decomposition: under `IsWhitened Phi`, `n > 0`, and a partition `G` of
`Fin m`, `L̃(w)` decomposes into a `w`-independent constant plus a sum over `g ∈ G.parts` of
decoupled single-group losses `(n / 2) * ‖w_g - u_g‖_2^2 + λ_g * ‖w_g‖_2`, where
`u = (1 / n) • Φᵀ y`. -/
theorem nonOverlappingGroupLassoLoss_eq_sum {n m : ℕ} {Phi : Matrix (Fin n) (Fin m) ℝ}
    (hPhi : IsWhitened Phi) (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n))
    (G : Finpartition (Finset.univ : Finset (Fin m))) (lam : Finset (Fin m) → ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    let u := (n : ℝ)⁻¹ • Matrix.toEuclideanLin Phiᵀ y
    nonOverlappingGroupLassoLoss y Phi G lam w =
      (∑ g ∈ G.parts, ((n : ℝ) / 2 * ‖subvec g w - subvec g u‖ ^ 2 + lam g * ‖subvec g w‖)) +
        ((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖whitenedResponse Phi y‖ ^ 2) := by
  intro u
  have hsub : ∀ g : Finset (Fin m), subvec g w - subvec g u = subvec g (w - u) := fun g ↦ by
    ext i
    simp [subvec_def]
  simp_rw [hsub]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_norm_sq_subvec_eq G (w - u),
    nonOverlappingGroupLassoLoss_def, nonOverlappingGroupLassoReg_def,
    hPhi.half_norm_sub_sq_eq hn y w]
  ring

/-- Single-group factor marginal likelihood `Z_g(λ_g)` associated with group `g : Finset (Fin m)`
of cardinality `m_g = #g` under whitening. -/
def groupFactorMarginalLikelihood {n m : ℕ} (Phi : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (g : Finset (Fin m)) (lam_g : ℝ) : ℝ :=
  (priorNormConst (groupLassoReg (m := g.card)) lam_g)⁻¹ *
    ∫ wg : EuclideanSpace ℝ g,
      Real.exp (-((n : ℝ) / 2 *
        ‖wg - subvec g ((n : ℝ)⁻¹ • Matrix.toEuclideanLin Phiᵀ y)‖ ^ 2 + lam_g * ‖wg‖))

/-- Unfolding formula for `groupFactorMarginalLikelihood`. -/
theorem groupFactorMarginalLikelihood_def {n m : ℕ} (Phi : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (g : Finset (Fin m)) (lam_g : ℝ) :
    groupFactorMarginalLikelihood Phi y g lam_g =
      (priorNormConst (groupLassoReg (m := g.card)) lam_g)⁻¹ *
        ∫ wg : EuclideanSpace ℝ g,
          Real.exp (-((n : ℝ) / 2 *
            ‖wg - subvec g ((n : ℝ)⁻¹ • Matrix.toEuclideanLin Phiᵀ y)‖ ^ 2 + lam_g * ‖wg‖)) := by
  rw [groupFactorMarginalLikelihood]

/-- Joint marginal likelihood `Z({λ_g}_{g ∈ G.parts})` for the non-overlapping multi-group
group-lasso model (Appendix A, lines 555–560). -/
def nonOverlappingGroupLassoZ {n m : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (Phi : Matrix (Fin n) (Fin m) ℝ) (G : Finpartition (Finset.univ : Finset (Fin m)))
    (lam : Finset (Fin m) → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(n : ℝ) / 2) *
    (∏ g ∈ G.parts, (priorNormConst (groupLassoReg (m := g.card)) (lam g))⁻¹) *
    ∫ w : EuclideanSpace ℝ (Fin m), Real.exp (-nonOverlappingGroupLassoLoss y Phi G lam w)

/-- Unfolding formula for `nonOverlappingGroupLassoZ`. -/
theorem nonOverlappingGroupLassoZ_def {n m : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (Phi : Matrix (Fin n) (Fin m) ℝ) (G : Finpartition (Finset.univ : Finset (Fin m)))
    (lam : Finset (Fin m) → ℝ) :
    nonOverlappingGroupLassoZ y Phi G lam =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        (∏ g ∈ G.parts, (priorNormConst (groupLassoReg (m := g.card)) (lam g))⁻¹) *
        ∫ w : EuclideanSpace ℝ (Fin m),
          Real.exp (-nonOverlappingGroupLassoLoss y Phi G lam w) := by
  rw [nonOverlappingGroupLassoZ]

private lemma integral_finset_partition_prod {m : ℕ}
    (s : Finset (Fin m)) (P : Finset (Finset (Fin m)))
    (hdisj : (P : Set (Finset (Fin m))).PairwiseDisjoint id)
    (hsup : P.biUnion id = s)
    (F : ∀ g : Finset (Fin m), (g → ℝ) → ℝ) :
    (∫ x : (↥s → ℝ), ∏ g ∈ P, F g (fun i : g ↦
      if hi : i.1 ∈ s then x ⟨i.1, hi⟩ else 0)) =
      ∏ g ∈ P, ∫ xg : (↥g → ℝ), F g xg := by
  classical
  induction P using Finset.induction_on generalizing s with
  | empty =>
    have hs : s = ∅ := by simpa using hsup.symm
    subst hs
    have hvol : (volume : Measure (↥(∅ : Finset (Fin m)) → ℝ)) univ = 1 :=
      Measure.pi_empty_univ (fun _ : (∅ : Finset (Fin m)) ↦ (volume : Measure ℝ))
    simp [MeasureTheory.integral_const, Measure.real, hvol]
  | @insert a Q ha ih =>
    have hdisj_Q : (Q : Set (Finset (Fin m))).PairwiseDisjoint id :=
      hdisj.subset (Finset.subset_insert a Q)
    set s' := Q.biUnion id
    have hdisj_as' : Disjoint a s' := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj (Finset.mem_insert_self a Q) (Finset.mem_insert_of_mem hb)
        (fun h ↦ ha (h ▸ hb))
    have hunion : a ∪ s' = s := by
      simpa [s', Finset.biUnion_insert] using hsup
    subst hunion
    let e := MeasurableEquiv.piFinsetUnion (fun _ : Fin m ↦ ℝ) hdisj_as'
    have hmp1 := MeasureTheory.volume_preserving_piFinsetUnion (fun _ : Fin m ↦ ℝ) hdisj_as'
    rw [← hmp1.integral_comp e.measurableEmbedding]
    have he_coe : ∀ p : (↥a → ℝ) × (↥s' → ℝ), (e p : ↥(a ∪ s') → ℝ) =
        Equiv.piFinsetUnion (fun _ : Fin m ↦ ℝ) hdisj_as' p := fun _ ↦ rfl
    have heq : (fun p : (↥a → ℝ) × (↥s' → ℝ) ↦
        ∏ g ∈ insert a Q, F g (fun i : g ↦
          if hi : i.1 ∈ a ∪ s' then (e p) ⟨i.1, hi⟩ else 0)) =
        fun p : (↥a → ℝ) × (↥s' → ℝ) ↦
          F a p.1 * ∏ g ∈ Q, F g (fun i : g ↦
            if hi : i.1 ∈ s' then p.2 ⟨i.1, hi⟩ else 0) := by
      ext ⟨xa, xs'⟩
      rw [Finset.prod_insert ha]
      congr 1
      · congr 1
        ext ⟨i, hi⟩
        have hmem : i ∈ a ∪ s' := Finset.mem_union_left s' hi
        simp only [hmem, ↓reduceDIte]
        rw [he_coe, Equiv.piFinsetUnion_left (fun _ : Fin m ↦ ℝ) hdisj_as' hi hmem]
      · refine Finset.prod_congr rfl fun g hg ↦ ?_
        have hgs' : g ⊆ s' := Finset.subset_biUnion_of_mem id hg
        congr 1
        ext ⟨i, hi⟩
        have his' : i ∈ s' := hgs' hi
        have hmem : i ∈ a ∪ s' := Finset.mem_union_right a his'
        simp only [hmem, his', ↓reduceDIte]
        rw [he_coe, Equiv.piFinsetUnion_right (fun _ : Fin m ↦ ℝ) hdisj_as' his' hmem]
    rw [heq, Measure.volume_eq_prod, MeasureTheory.integral_prod_mul (F a)
      (fun xs' : ↥s' → ℝ ↦ ∏ g ∈ Q, F g (fun i : g ↦ if hi : i.1 ∈ s' then xs' ⟨i.1, hi⟩ else 0)),
      Finset.prod_insert ha, ih s' hdisj_Q rfl]

/-- **Proposition 1 (`\label{prop: Z_GL Reduction of loss function}`) — Factorization**: under
`IsWhitened Phi`, `n > 0`, and a partition `G` of `Fin m`, the multi-group marginal likelihood
factorizes into a positive `λ`-independent constant times the product of single-group marginal
likelihoods `groupFactorMarginalLikelihood Phi y g (lam g)`. -/
theorem nonOverlappingGroupLassoZ_factorization {n m : ℕ} {Phi : Matrix (Fin n) (Fin m) ℝ}
    (hPhi : IsWhitened Phi) (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n))
    (G : Finpartition (Finset.univ : Finset (Fin m))) (lam : Finset (Fin m) → ℝ) :
    nonOverlappingGroupLassoZ y Phi G lam =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        Real.exp (-((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖whitenedResponse Phi y‖ ^ 2)) *
        ∏ g ∈ G.parts, groupFactorMarginalLikelihood Phi y g (lam g) := by
  set u := (n : ℝ)⁻¹ • Matrix.toEuclideanLin Phiᵀ y
  set C0 := (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖whitenedResponse Phi y‖ ^ 2
  rw [nonOverlappingGroupLassoZ_def]
  have hloss : (fun w : EuclideanSpace ℝ (Fin m) ↦
      Real.exp (-nonOverlappingGroupLassoLoss y Phi G lam w)) =
      fun w : EuclideanSpace ℝ (Fin m) ↦
        Real.exp (-C0) * ∏ g ∈ G.parts,
          Real.exp (-((n : ℝ) / 2 * ‖subvec g w - subvec g u‖ ^ 2 + lam g * ‖subvec g w‖)) := by
    ext w
    have hl := nonOverlappingGroupLassoLoss_eq_sum hPhi hn y G lam w
    dsimp only at hl
    rw [hl, neg_add, add_comm, Real.exp_add, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [hloss, MeasureTheory.integral_const_mul]
  have hmp_m := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm
  rw [← hmp_m.integral_comp (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding]
  let F : ∀ g : Finset (Fin m), (↥g → ℝ) → ℝ := fun g xg ↦
    Real.exp (-((n : ℝ) / 2 * ‖WithLp.toLp 2 xg - subvec g u‖ ^ 2 +
      lam g * ‖WithLp.toLp 2 xg‖))
  have hprod_eq : (fun x : Fin m → ℝ ↦
      ∏ g ∈ G.parts,
        Real.exp (-((n : ℝ) / 2 *
          ‖subvec g ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.symm x) - subvec g u‖ ^ 2 +
          lam g * ‖subvec g ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.symm x)‖))) =
      fun x : Fin m → ℝ ↦ ∏ g ∈ G.parts, F g (fun i : g ↦ x i.1) := by
    ext x
    refine Finset.prod_congr rfl fun g _ ↦ ?_
    simp [F, subvec_def]
  rw [hprod_eq]
  let U : Finset (Fin m) := Finset.univ
  have h_univ := integral_finset_partition_prod U G.parts
    G.supIndep.pairwiseDisjoint G.biUnion_parts F
  let equivU : ↥U ≃ Fin m :=
    { toFun := Subtype.val
      invFun := fun j ↦ ⟨j, Finset.mem_univ j⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eU : (↥U → ℝ) ≃ᵐ (Fin m → ℝ) :=
    MeasurableEquiv.arrowCongr' equivU (MeasurableEquiv.refl ℝ)
  have hmp_univ : MeasurePreserving eU volume volume :=
    MeasureTheory.volume_preserving_arrowCongr'
      equivU (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  have h_arrow : (∫ x : Fin m → ℝ, ∏ g ∈ G.parts, F g (fun i : g ↦ x i.1)) =
      ∫ x : (↥U → ℝ),
        ∏ g ∈ G.parts, F g (fun i : g ↦
          if hi : i.1 ∈ U then x ⟨i.1, hi⟩ else 0) := by
    rw [← hmp_univ.integral_comp eU.measurableEmbedding]
    congr 1
    ext x
    refine Finset.prod_congr rfl fun g _ ↦ ?_
    congr 1
    ext ⟨i, _⟩
    have hiU : i ∈ U := Finset.mem_univ i
    simp only [hiU, ↓reduceDIte]
    rfl
  rw [h_arrow, h_univ]
  have h_each : ∀ g ∈ G.parts, (∫ xg : (↥g → ℝ), F g xg) =
      ∫ wg : EuclideanSpace ℝ g,
        Real.exp (-((n : ℝ) / 2 * ‖wg - subvec g u‖ ^ 2 + lam g * ‖wg‖)) := by
    intro g _
    have hmp_g := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp g).symm
    rw [← hmp_g.integral_comp (MeasurableEquiv.toLp 2 (g → ℝ)).measurableEmbedding]
    rfl
  rw [Finset.prod_congr rfl h_each]
  simp_rw [groupFactorMarginalLikelihood_def]
  rw [Finset.prod_mul_distrib]
  ring

/-- Identification of each single-group factor `groupFactorMarginalLikelihood Phi y g` with an
ordinary single-group `marginalLikelihoodGL` in dimension `m_g = #g` with whitened design
`Phi_g` (`IsWhitened Phi_g`, `y_g = Phi_g u_g`, Appendix A, lines 538–561). -/
theorem groupFactorMarginalLikelihood_eq_const_mul_singleGroup {n m : ℕ}
    (Phi : Matrix (Fin n) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (g : Finset (Fin m)) (e : Fin g.card ≃ g)
    {Phi_g : Matrix (Fin n) (Fin g.card) ℝ} (hPhi_g : IsWhitened Phi_g)
    (lam_g : ℝ) :
    let u_g : EuclideanSpace ℝ (Fin g.card) :=
      WithLp.toLp 2 fun j : Fin g.card ↦
        ((n : ℝ)⁻¹ • Matrix.toEuclideanLin Phiᵀ y).ofLp (e j).1
    let y_g : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Phi_g u_g
    groupFactorMarginalLikelihood Phi y g lam_g =
      (2 * Real.pi) ^ ((n : ℝ) / 2) * marginalLikelihoodGL y_g Phi_g lam_g := by
  intro u_g y_g
  rw [marginalLikelihoodGL_def, marginalLikelihood_eq_div_mul_integral_exp_neg_mapLoss,
    groupFactorMarginalLikelihood_def]
  have h_rpow : (2 * Real.pi) ^ ((n : ℝ) / 2) * ((2 * Real.pi) ^ (-(n : ℝ) / 2) /
      priorNormConst (groupLassoReg (m := g.card)) lam_g) =
      (priorNormConst (groupLassoReg (m := g.card)) lam_g)⁻¹ := by
    rw [mul_div_assoc', ← Real.rpow_add (by positivity),
      show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_div]
  rw [← mul_assoc, h_rpow]
  congr 1
  let L : EuclideanSpace ℝ (Fin g.card) ≃ₗᵢ[ℝ] EuclideanSpace ℝ g :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  rw [← L.measurePreserving.integral_comp L.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  have hnorm_L : ‖L w‖ = ‖w‖ := L.norm_map w
  have hsub_L : ‖L w - subvec g ((n : ℝ)⁻¹ • Matrix.toEuclideanLin Phiᵀ y)‖ = ‖w - u_g‖ := by
    have heq : subvec g ((n : ℝ)⁻¹ • Matrix.toEuclideanLin Phiᵀ y) = L u_g := by
      ext i
      simp [L, u_g, subvec_def, LinearIsometryEquiv.piLpCongrLeft]
    rw [heq, ← map_sub, L.norm_map]
  have hy_sub : (1 / 2 : ℝ) * ‖y_g - Matrix.toEuclideanLin Phi_g w‖ ^ 2 =
      (n : ℝ) / 2 * ‖w - u_g‖ ^ 2 := by
    have hlin : y_g - Matrix.toEuclideanLin Phi_g w = -(Matrix.toEuclideanLin Phi_g (w - u_g)) := by
      dsimp only [y_g]
      rw [map_sub]
      abel
    rw [hlin, norm_neg, hPhi_g.norm_sq_toEuclideanLin]
    ring
  dsimp only
  rw [mapLoss_def, groupLassoReg_def, hy_sub, hnorm_L, hsub_L]

private lemma nonOverlappingGroupLassoZ_update_eq_const_mul {n m : ℕ}
    {Phi : Matrix (Fin n) (Fin m) ℝ} (hPhi : IsWhitened Phi) (hn : 0 < n)
    (y : EuclideanSpace ℝ (Fin n)) (G : Finpartition (Finset.univ : Finset (Fin m)))
    {g_k : Finset (Fin m)} (hgk : g_k ∈ G.parts)
    (lam : Finset (Fin m) → ℝ) (hlam_pos : ∀ g ∈ G.parts, g ≠ g_k → 0 < lam g) :
    ∃ K > 0, ∀ t : ℝ,
      nonOverlappingGroupLassoZ y Phi G (by classical exact Function.update lam g_k t) =
        K * groupFactorMarginalLikelihood Phi y g_k t := by
  classical
  have hfactor_pos : ∀ g ∈ G.parts.erase g_k,
      0 < groupFactorMarginalLikelihood Phi y g (lam g) := by
    intro g hg
    have hg_mem : g ∈ G.parts := Finset.mem_of_mem_erase hg
    have hg_ne : g ≠ g_k := Finset.ne_of_mem_erase hg
    have hlg : 0 < lam g := hlam_pos g hg_mem hg_ne
    rw [groupFactorMarginalLikelihood_def]
    have hC : 0 < priorNormConst (groupLassoReg (m := g.card)) (lam g) :=
      (isHomogeneousReg_groupLassoReg g.card).priorNormConst_pos hlg
    refine mul_pos (inv_pos.mpr hC) ?_
    have hint_g : Integrable (fun wg : EuclideanSpace ℝ g ↦
        Real.exp (-((n : ℝ) / 2 *
          ‖wg - subvec g ((n : ℝ)⁻¹ • Matrix.toEuclideanLin Phiᵀ y)‖ ^ 2 + lam g * ‖wg‖)))
        volume := by
      let e := g.equivFin.symm
      let L : EuclideanSpace ℝ (Fin g.card) ≃ₗᵢ[ℝ] EuclideanSpace ℝ g :=
        LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
      rw [← L.measurePreserving.integrable_comp_emb
        L.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
      refine ((isHomogeneousReg_groupLassoReg g.card).integrable_exp_neg_mul hlg).mono' ?_
        (Eventually.of_forall fun w ↦ ?_)
      · have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin g.card) ↦
            Real.exp (-((n : ℝ) / 2 *
              ‖L w - subvec g ((n : ℝ)⁻¹ • Matrix.toEuclideanLin Phiᵀ y)‖ ^ 2 +
              lam g * ‖L w‖))) := by fun_prop
        exact hcont.aestronglyMeasurable
      · dsimp only [Function.comp_apply]
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, L.norm_map, groupLassoReg_def]
        have hnonneg : 0 ≤ (n : ℝ) / 2 *
            ‖L w - subvec g ((n : ℝ)⁻¹ • Matrix.toEuclideanLin Phiᵀ y)‖ ^ 2 := by positivity
        linarith
    exact (MeasureTheory.integral_pos_iff_support_of_nonneg
      (fun _ ↦ (Real.exp_pos _).le) hint_g).mpr (by
        have hsupp : Function.support (fun wg : EuclideanSpace ℝ g ↦
            Real.exp (-((n : ℝ) / 2 *
              ‖wg - subvec g ((n : ℝ)⁻¹ • Matrix.toEuclideanLin Phiᵀ y)‖ ^ 2 + lam g * ‖wg‖))) =
            univ := Set.eq_univ_of_forall fun _ ↦ (Real.exp_pos _).ne'
        rw [hsupp]
        exact isOpen_univ.measure_pos volume univ_nonempty)
  set K : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) *
    Real.exp (-((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖whitenedResponse Phi y‖ ^ 2)) *
    ∏ g ∈ G.parts.erase g_k, groupFactorMarginalLikelihood Phi y g (lam g)
  have hK_pos : 0 < K := by
    refine mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)) ?_
    exact Finset.prod_pos hfactor_pos
  refine ⟨K, hK_pos, fun t ↦ ?_⟩
  rw [nonOverlappingGroupLassoZ_factorization hPhi hn y G, ← Finset.mul_prod_erase _ _ hgk,
    Function.update_self]
  have hrest : ∏ g ∈ G.parts.erase g_k,
      groupFactorMarginalLikelihood Phi y g (Function.update lam g_k t g) =
      ∏ g ∈ G.parts.erase g_k, groupFactorMarginalLikelihood Phi y g (lam g) := by
    refine Finset.prod_congr rfl fun g hg ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hg)]
  rw [hrest]
  dsimp only [K]
  ring

private lemma isEBUniqueMaximizer_const_mul_iff {f : ℝ → ℝ} {K lamStar : ℝ} (hK : 0 < K) :
    IsEBUniqueMaximizer (fun t ↦ K * f t) lamStar ↔ IsEBUniqueMaximizer f lamStar := by
  simp only [isEBUniqueMaximizer_iff]
  exact ⟨fun ⟨hp, hl, he⟩ ↦ ⟨hp, fun t ht ↦ (mul_le_mul_iff_right₀ hK).mp (hl t ht),
      fun t ht hg ↦ he t ht ((mul_le_mul_iff_right₀ hK).mpr hg)⟩,
    fun ⟨hp, hl, he⟩ ↦ ⟨hp, fun t ht ↦ (mul_le_mul_iff_right₀ hK).mpr (hl t ht),
      fun t ht hg ↦ he t ht ((mul_le_mul_iff_right₀ hK).mp hg)⟩⟩

private lemma isEBDivergentMax_const_mul_iff {f : ℝ → ℝ} {K : ℝ} (hK : 0 < K) :
    IsEBDivergentMax (fun t ↦ K * f t) ↔ IsEBDivergentMax f := by
  simp only [isEBDivergentMax_iff]
  exact ⟨fun ⟨L, hl, hlt⟩ ↦ ⟨L / K, (hl.div_const K).congr fun t ↦ mul_div_cancel_left₀ _ hK.ne',
      fun t ht ↦ (lt_div_iff₀' hK).mpr (hlt t ht)⟩,
    fun ⟨L, hl, hlt⟩ ↦ ⟨K * L, hl.const_mul K, fun t ht ↦ mul_lt_mul_of_pos_left (hlt t ht) hK⟩⟩

private lemma quasiconcaveOn_const_mul_iff {f : ℝ → ℝ} {K : ℝ} (hK : 0 < K) :
    QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (fun t ↦ K * f t) ↔ QuasiconcaveOn ℝ (Ioi (0 : ℝ)) f := by
  simp only [quasiconcaveOn_iff_min_le]
  refine and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦
    forall₅_congr fun _ _ _ _ _ ↦ ?_
  rw [← mul_min_of_nonneg _ _ hK.le, mul_le_mul_iff_right₀ hK]

/-- **Proposition 1 (`\label{prop: Z_GL Reduction of loss function}`) — Unique maximizer**:
when all other group parameters `lam g'` (`g' ≠ g_k`, `lam g' > 0`) are fixed, `lamStar > 0`
maximizes `t ↦ nonOverlappingGroupLassoZ y Phi G (Function.update lam g_k t)` on `(0, ∞)` iff
`lamStar` maximizes the single-group objective `groupFactorMarginalLikelihood Phi y g_k`. -/
theorem eb_nonOverlappingGroupLasso_iff_singleGroup {n m : ℕ}
    {Phi : Matrix (Fin n) (Fin m) ℝ} (hPhi : IsWhitened Phi) (hn : 0 < n)
    (y : EuclideanSpace ℝ (Fin n)) (G : Finpartition (Finset.univ : Finset (Fin m)))
    {g_k : Finset (Fin m)} (hgk : g_k ∈ G.parts)
    (lam : Finset (Fin m) → ℝ) (hlam_pos : ∀ g ∈ G.parts, g ≠ g_k → 0 < lam g)
    {lamStar : ℝ} :
    IsEBUniqueMaximizer
      (fun t ↦ nonOverlappingGroupLassoZ y Phi G (by classical exact Function.update lam g_k t))
      lamStar ↔
    IsEBUniqueMaximizer (groupFactorMarginalLikelihood Phi y g_k) lamStar := by
  classical
  obtain ⟨K, hK_pos, hZ_eq⟩ :=
    nonOverlappingGroupLassoZ_update_eq_const_mul hPhi hn y G hgk lam hlam_pos
  rw [show (fun t ↦ nonOverlappingGroupLassoZ y Phi G (Function.update lam g_k t)) =
      fun t ↦ K * groupFactorMarginalLikelihood Phi y g_k t from funext hZ_eq]
  exact isEBUniqueMaximizer_const_mul_iff hK_pos

/-- **Proposition 1 — Divergent maximizer equivalence**: when all other group parameters
`lam g'` (`g' ≠ g_k`, `lam g' > 0`) are fixed, the multi-group marginal likelihood diverges to its
supremum as `t → +∞` (`IsEBDivergentMax`) iff the single-group factor `g_k` does. -/
theorem isEBDivergentMax_nonOverlappingGroupLasso_iff_singleGroup {n m : ℕ}
    {Phi : Matrix (Fin n) (Fin m) ℝ} (hPhi : IsWhitened Phi) (hn : 0 < n)
    (y : EuclideanSpace ℝ (Fin n)) (G : Finpartition (Finset.univ : Finset (Fin m)))
    {g_k : Finset (Fin m)} (hgk : g_k ∈ G.parts)
    (lam : Finset (Fin m) → ℝ) (hlam_pos : ∀ g ∈ G.parts, g ≠ g_k → 0 < lam g) :
    IsEBDivergentMax
      (fun t ↦ nonOverlappingGroupLassoZ y Phi G (by classical exact Function.update lam g_k t)) ↔
    IsEBDivergentMax (groupFactorMarginalLikelihood Phi y g_k) := by
  classical
  obtain ⟨K, hK_pos, hZ_eq⟩ :=
    nonOverlappingGroupLassoZ_update_eq_const_mul hPhi hn y G hgk lam hlam_pos
  rw [show (fun t ↦ nonOverlappingGroupLassoZ y Phi G (Function.update lam g_k t)) =
      fun t ↦ K * groupFactorMarginalLikelihood Phi y g_k t from funext hZ_eq]
  exact isEBDivergentMax_const_mul_iff hK_pos

/-- **Proposition 1 — Quasiconcavity equivalence**: when all other group parameters `lam g'`
(`g' ≠ g_k`, `lam g' > 0`) are fixed, the multi-group marginal likelihood is quasiconcave in
`lam_{g_k}` on `(0, ∞)` iff the single-group factor `g_k` is quasiconcave on `(0, ∞)`. -/
theorem quasiconcaveOn_nonOverlappingGroupLasso_iff_singleGroup {n m : ℕ}
    {Phi : Matrix (Fin n) (Fin m) ℝ} (hPhi : IsWhitened Phi) (hn : 0 < n)
    (y : EuclideanSpace ℝ (Fin n)) (G : Finpartition (Finset.univ : Finset (Fin m)))
    {g_k : Finset (Fin m)} (hgk : g_k ∈ G.parts)
    (lam : Finset (Fin m) → ℝ) (hlam_pos : ∀ g ∈ G.parts, g ≠ g_k → 0 < lam g) :
    QuasiconcaveOn ℝ (Ioi (0 : ℝ))
      (fun t ↦ nonOverlappingGroupLassoZ y Phi G (by classical exact Function.update lam g_k t)) ↔
    QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (groupFactorMarginalLikelihood Phi y g_k) := by
  classical
  obtain ⟨K, hK_pos, hZ_eq⟩ :=
    nonOverlappingGroupLassoZ_update_eq_const_mul hPhi hn y G hgk lam hlam_pos
  rw [show (fun t ↦ nonOverlappingGroupLassoZ y Phi G (Function.update lam g_k t)) =
      fun t ↦ K * groupFactorMarginalLikelihood Phi y g_k t from funext hZ_eq]
  exact quasiconcaveOn_const_mul_iff hK_pos

/-- **Proposition 1 — Reduction directly to single-group `marginalLikelihoodGL`**: choosing the
canonical column restriction `Phi_g := Phi.submatrix id (Subtype.val ∘ e)` for any indexing
`e : Fin g_k.card ≃ g_k`, optimization of `nonOverlappingGroupLassoZ` in `λ_{g_k}` reduces
directly to `marginalLikelihoodGL y_g Phi_g`, where `Phi_g` automatically satisfies
`IsWhitened`. -/
theorem nonOverlappingGroupLasso_eb_iff_singleGroup_marginalLikelihoodGL {n m : ℕ}
    {Phi : Matrix (Fin n) (Fin m) ℝ} (hPhi : IsWhitened Phi) (hn : 0 < n)
    (y : EuclideanSpace ℝ (Fin n)) (G : Finpartition (Finset.univ : Finset (Fin m)))
    {g_k : Finset (Fin m)} (hgk : g_k ∈ G.parts) (e : Fin g_k.card ≃ g_k)
    (lam : Finset (Fin m) → ℝ) (hlam_pos : ∀ g ∈ G.parts, g ≠ g_k → 0 < lam g) :
    let Phi_g : Matrix (Fin n) (Fin g_k.card) ℝ := Phi.submatrix id (Subtype.val ∘ e)
    let u_g : EuclideanSpace ℝ (Fin g_k.card) :=
      WithLp.toLp 2 fun j : Fin g_k.card ↦
        ((n : ℝ)⁻¹ • Matrix.toEuclideanLin Phiᵀ y).ofLp (e j).1
    let y_g : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Phi_g u_g
    let Z_upd : ℝ → ℝ := fun t ↦
      nonOverlappingGroupLassoZ y Phi G (by classical exact Function.update lam g_k t)
    IsWhitened Phi_g ∧
      (∀ lamStar : ℝ, IsEBUniqueMaximizer Z_upd lamStar ↔
        IsEBUniqueMaximizer (marginalLikelihoodGL y_g Phi_g) lamStar) ∧
      (IsEBDivergentMax Z_upd ↔ IsEBDivergentMax (marginalLikelihoodGL y_g Phi_g)) ∧
      (QuasiconcaveOn ℝ (Ioi (0 : ℝ)) Z_upd ↔
        QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (marginalLikelihoodGL y_g Phi_g)) := by
  intro Phi_g u_g y_g Z_upd
  have hPhi_g : IsWhitened Phi_g := hPhi.submatrix g_k e
  have hK : (0 : ℝ) < (2 * Real.pi) ^ ((n : ℝ) / 2) := by positivity
  have hfg : groupFactorMarginalLikelihood Phi y g_k =
      fun t ↦ (2 * Real.pi) ^ ((n : ℝ) / 2) * marginalLikelihoodGL y_g Phi_g t :=
    funext fun t ↦ groupFactorMarginalLikelihood_eq_const_mul_singleGroup Phi y g_k e hPhi_g t
  refine ⟨hPhi_g, fun lamStar ↦ ?_, ?_, ?_⟩
  · rw [eb_nonOverlappingGroupLasso_iff_singleGroup hPhi hn y G hgk lam hlam_pos, hfg]
    exact isEBUniqueMaximizer_const_mul_iff hK
  · rw [isEBDivergentMax_nonOverlappingGroupLasso_iff_singleGroup hPhi hn y G hgk lam hlam_pos, hfg]
    exact isEBDivergentMax_const_mul_iff hK
  · rw [quasiconcaveOn_nonOverlappingGroupLasso_iff_singleGroup hPhi hn y G hgk lam hlam_pos, hfg]
    exact quasiconcaveOn_const_mul_iff hK

/-! ### Proposition 2: Whitened Matrix Reduction for Group Lasso -/

/-- Canonical whitened integral
`∫ w : EuclideanSpace ℝ (Fin m), exp (-(1/2) * ‖ỹ - w‖_2^2 - (λ / √n) * ‖w‖_2)`
appearing on the right-hand side of Proposition 2 (`\label{eq: Z_GL Reduction of Matrices}`). -/
def whitenedGLIntegral {m : ℕ} (yTilde : EuclideanSpace ℝ (Fin m)) (n : ℕ) (lam : ℝ) : ℝ :=
  ∫ w : EuclideanSpace ℝ (Fin m),
    Real.exp (-(1 / 2 : ℝ) * ‖yTilde - w‖ ^ 2 - (lam / Real.sqrt (n : ℝ)) * ‖w‖)

/-- Unfolding formula for `whitenedGLIntegral`. -/
theorem whitenedGLIntegral_def {m : ℕ} (yTilde : EuclideanSpace ℝ (Fin m)) (n : ℕ) (lam : ℝ) :
    whitenedGLIntegral yTilde n lam =
      ∫ w : EuclideanSpace ℝ (Fin m),
        Real.exp (-(1 / 2 : ℝ) * ‖yTilde - w‖ ^ 2 - (lam / Real.sqrt (n : ℝ)) * ‖w‖) := by
  rw [whitenedGLIntegral]

/-- **Proposition 2 (`\label{prop: Z_GL Reduction of Matrices}`, Appendix B)**: under the whitening
condition `Φᵀ Φ = n I_m` (`n > 0`) and `λ > 0`, the group-lasso marginal likelihood `Z_GL(λ)` is an
explicit positive `λ`-independent constant times
`λ ^ m * whitenedGLIntegral (whitenedResponse Phi y) n lam`. -/
theorem marginalLikelihoodGL_eq_const_mul_pow_mul_whitenedGLIntegral {n m : ℕ}
    {Phi : Matrix (Fin n) (Fin m) ℝ} (hPhi : IsWhitened Phi) (hn : 0 < n)
    (y : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) :
    let C_prop2 := (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      Real.exp (-((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖whitenedResponse Phi y‖ ^ 2)) *
      (Real.sqrt (n : ℝ)) ^ (-(m : ℝ)) / priorNormConst (groupLassoReg (m := m)) 1
    0 < C_prop2 ∧
      marginalLikelihoodGL y Phi lam =
        C_prop2 * (lam ^ m * whitenedGLIntegral (whitenedResponse Phi y) n lam) := by
  intro C_prop2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hC1_pos : 0 < priorNormConst (groupLassoReg (m := m)) 1 :=
    (isHomogeneousReg_groupLassoReg m).priorNormConst_one_pos
  have hC_pos : 0 < C_prop2 := by
    dsimp only [C_prop2]
    positivity
  refine ⟨hC_pos, ?_⟩
  rw [marginalLikelihoodGL_def, marginalLikelihood_eq_div_mul_integral_exp_neg_mapLoss,
    priorNormConst_eq_rpow_mul (isHomogeneousReg_groupLassoReg m) hlam]
  have hvol := Measure.integral_comp_inv_smul_of_nonneg
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
    (fun w : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-mapLoss y Phi groupLassoReg lam w))
    hsqn_pos.le
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hvol
  have h_integrand : ∀ u : EuclideanSpace ℝ (Fin m),
      Real.exp (-mapLoss y Phi groupLassoReg lam ((Real.sqrt (n : ℝ))⁻¹ • u)) =
        Real.exp (-((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖whitenedResponse Phi y‖ ^ 2)) *
          Real.exp (-(1 / 2 : ℝ) * ‖whitenedResponse Phi y - u‖ ^ 2 -
            (lam / Real.sqrt (n : ℝ)) * ‖u‖) := fun u ↦ by
    rw [mapLoss_def, groupLassoReg_def,
      hPhi.half_norm_sub_sq_eq hn y ((Real.sqrt (n : ℝ))⁻¹ • u)]
    have hdiff : (n : ℝ) / 2 *
        ‖(Real.sqrt (n : ℝ))⁻¹ • u - (n : ℝ)⁻¹ • Matrix.toEuclideanLin Phiᵀ y‖ ^ 2 =
        (1 / 2 : ℝ) * ‖whitenedResponse Phi y - u‖ ^ 2 := by
      have hinv_sq : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
      have hvec : (Real.sqrt (n : ℝ))⁻¹ • u - (n : ℝ)⁻¹ • Matrix.toEuclideanLin Phiᵀ y =
          (Real.sqrt (n : ℝ))⁻¹ • (u - whitenedResponse Phi y) := by
        rw [smul_sub, whitenedResponse_def, smul_smul, hinv_sq]
      rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqn_pos.le), mul_pow, inv_pow,
        Real.sq_sqrt hn_pos.le, norm_sub_rev]
      field_simp [hn_pos.ne']
    have hreg : lam * ‖(Real.sqrt (n : ℝ))⁻¹ • u‖ = (lam / Real.sqrt (n : ℝ)) * ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqn_pos.le)]
      ring
    rw [hdiff, hreg, ← Real.exp_add]
    congr 1
    ring
  simp_rw [h_integrand] at hvol
  rw [MeasureTheory.integral_const_mul, ← whitenedGLIntegral_def] at hvol
  have h_int_eq : (∫ w : EuclideanSpace ℝ (Fin m), Real.exp (-mapLoss y Phi groupLassoReg lam w)) =
      (Real.sqrt (n : ℝ)) ^ (-(m : ℝ)) *
        Real.exp (-((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖whitenedResponse Phi y‖ ^ 2)) *
        whitenedGLIntegral (whitenedResponse Phi y) n lam := by
    have hpow : ((Real.sqrt (n : ℝ)) ^ m)⁻¹ = (Real.sqrt (n : ℝ)) ^ (-(m : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hsqn_pos.le]
    have hne : (Real.sqrt (n : ℝ)) ^ m ≠ 0 := pow_ne_zero m hsqn_pos.ne'
    calc
      (∫ w : EuclideanSpace ℝ (Fin m), Real.exp (-mapLoss y Phi groupLassoReg lam w))
          = ((Real.sqrt (n : ℝ)) ^ m)⁻¹ * ((Real.sqrt (n : ℝ)) ^ m *
              ∫ w : EuclideanSpace ℝ (Fin m), Real.exp (-mapLoss y Phi groupLassoReg lam w)) := by
        field_simp [hne]
      _ = (Real.sqrt (n : ℝ)) ^ (-(m : ℝ)) *
            Real.exp (-((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖whitenedResponse Phi y‖ ^ 2)) *
            whitenedGLIntegral (whitenedResponse Phi y) n lam := by
        rw [← hvol, hpow, mul_assoc]
  rw [h_int_eq]
  have hlam_pow : (lam ^ (-(m : ℝ) / 1))⁻¹ = lam ^ m := by
    rw [div_one, Real.rpow_neg hlam.le, inv_inv, Real.rpow_natCast]
  have hC1_ne : priorNormConst (groupLassoReg (m := m)) 1 ≠ 0 := hC1_pos.ne'
  have hlam_rpow_ne : lam ^ (-(m : ℝ) / 1) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  dsimp only [C_prop2]
  calc
    (2 * Real.pi) ^ (-(n : ℝ) / 2) /
        (lam ^ (-(m : ℝ) / 1) * priorNormConst (groupLassoReg (m := m)) 1) *
        ((Real.sqrt (n : ℝ)) ^ (-(m : ℝ)) *
          Real.exp (-((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖whitenedResponse Phi y‖ ^ 2)) *
          whitenedGLIntegral (whitenedResponse Phi y) n lam)
        = ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
            Real.exp (-((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖whitenedResponse Phi y‖ ^ 2)) *
            (Real.sqrt (n : ℝ)) ^ (-(m : ℝ)) / priorNormConst (groupLassoReg (m := m)) 1) *
            ((lam ^ (-(m : ℝ) / 1))⁻¹ * whitenedGLIntegral (whitenedResponse Phi y) n lam) := by
      field_simp [hC1_ne, hlam_rpow_ne]
    _ = _ := by rw [hlam_pow]

/-- Explicit Householder linear isometric equivalence mapping one vector of equal norm to another
in any real inner product space, with zero finite-dimensional or orthogonal-projection overhead. -/
theorem exists_linearIsometryEquiv_map_eq_of_norm_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hnorm : ‖u‖ = ‖v‖) :
    ∃ Q : E ≃ₗᵢ[ℝ] E, Q u = v := by
  rcases eq_or_ne u 0 with rfl | hu
  · have hv : v = 0 := norm_eq_zero.mp (by simpa using hnorm.symm)
    subst hv
    exact ⟨LinearIsometryEquiv.refl ℝ E, map_zero _⟩
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hv_pos : 0 < ‖v‖ := hnorm ▸ hu_pos
    set u0 := ‖u‖⁻¹ • u
    set v0 := ‖v‖⁻¹ • v
    have hu0 : ‖u0‖ = 1 := by simp [u0, norm_smul, inv_mul_cancel₀ hu_pos.ne']
    have hv0 : ‖v0‖ = 1 := by simp [v0, norm_smul, inv_mul_cancel₀ hv_pos.ne']
    by_cases heq : u0 = v0
    · refine ⟨LinearIsometryEquiv.refl ℝ E, ?_⟩
      calc
        u = ‖u‖ • u0 := (smul_inv_smul₀ hu_pos.ne' u).symm
        _ = ‖v‖ • v0 := by rw [hnorm, heq]
        _ = v := smul_inv_smul₀ hv_pos.ne' v
    · set d := u0 - v0
      have hd_ne : d ≠ 0 := sub_ne_zero.mpr heq
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
      set e := ‖d‖⁻¹ • d
      have he_norm : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hd_pos.ne']
      have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
      -- Householder reflection `H x = x - (2 * ⟪e, x⟫) • e` for unit vector `e`
      have h_house : ∀ (w : E), ‖w‖ = 1 →
          ∃ R : E ≃ₗᵢ[ℝ] E, ∀ x : E, R x = x - (2 * ⟪w, x⟫) • w := fun w hw ↦ by
        have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
        let f : E →ₗ[ℝ] E :=
          { toFun := fun x ↦ x - (2 * ⟪w, x⟫) • w
            map_add' := fun x y ↦ by
              rw [inner_add_right, mul_add, add_smul]
              abel
            map_smul' := fun c x ↦ by
              rw [inner_smul_right, smul_sub, smul_smul, RingHom.id_apply]
              congr 1
              have hsc : 2 * (c * ⟪w, x⟫) = c * (2 * ⟪w, x⟫) := by ring
              rw [hsc] }
        have hf_invol : ∀ x : E, f (f x) = x := fun x ↦ by
          change (x - (2 * ⟪w, x⟫) • w) - (2 * ⟪w, x - (2 * ⟪w, x⟫) • w⟫) • w = x
          rw [inner_sub_right, inner_smul_right, hww, mul_one]
          have hscalar : 2 * (⟪w, x⟫ - 2 * ⟪w, x⟫) = -(2 * ⟪w, x⟫) := by ring
          rw [hscalar, neg_smul, sub_neg_eq_add, sub_add_cancel]
        have hf_norm : ∀ x : E, ‖f x‖ = ‖x‖ := fun x ↦ by
          have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
            change ⟪x - (2 * ⟪w, x⟫) • w, x - (2 * ⟪w, x⟫) • w⟫ = ⟪x, x⟫
            rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
              inner_smul_right, inner_smul_left, inner_smul_right, real_inner_comm x w, hww]
            simp only [conj_trivial]
            ring
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
        exact ⟨{ LinearEquiv.ofInvolutive f hf_invol with norm_map' := hf_norm }, fun _ ↦ rfl⟩
      obtain ⟨Q, hQ_apply⟩ := h_house e he_norm
      have hQu0 : Q u0 = v0 := by
        rw [hQ_apply]
        have hde : d = ‖d‖ • e := (smul_inv_smul₀ hd_pos.ne' d).symm
        have hd_sq : ‖d‖ ^ 2 = 2 * ⟪d, u0⟫ := by
          rw [← real_inner_self_eq_norm_sq]
          change ⟪u0 - v0, u0 - v0⟫ = 2 * ⟪u0 - v0, u0⟫
          rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_left,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu0, hv0,
            real_inner_comm u0 v0]
          ring
        have heu0 : 2 * ⟪e, u0⟫ = ‖d‖ := by
          change 2 * ⟪‖d‖⁻¹ • d, u0⟫ = ‖d‖
          rw [inner_smul_left]
          simp only [conj_trivial]
          have : 2 * (‖d‖⁻¹ * ⟪d, u0⟫) = ‖d‖⁻¹ * (2 * ⟪d, u0⟫) := by ring
          rw [this, ← hd_sq, sq, inv_mul_cancel_left₀ hd_pos.ne']
        rw [heu0, ← hde]
        dsimp only [d]
        abel
      refine ⟨Q, ?_⟩
      calc
        Q u = Q (‖u‖ • u0) := by rw [smul_inv_smul₀ hu_pos.ne' u]
        _ = ‖v‖ • v0 := by rw [map_smul, hQu0, hnorm]
        _ = v := smul_inv_smul₀ hv_pos.ne' v

/-- Rotational invariance of `whitenedGLIntegral`: it depends on `ỹ` only through `‖ỹ‖_2`
(supporting the final claim of Theorem 1). -/
theorem whitenedGLIntegral_eq_of_norm_eq {m : ℕ} {y₁ y₂ : EuclideanSpace ℝ (Fin m)}
    (hnorm : ‖y₁‖ = ‖y₂‖) (n : ℕ) (lam : ℝ) :
    whitenedGLIntegral y₁ n lam = whitenedGLIntegral y₂ n lam := by
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_map_eq_of_norm_eq hnorm
  rw [whitenedGLIntegral_def, whitenedGLIntegral_def]
  symm
  rw [← Q.measurePreserving.integral_comp Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  have hsub : y₂ - Q w = Q (y₁ - w) := by rw [← hQ, map_sub]
  rw [hsub, Q.norm_map, Q.norm_map]

end Papers.arxiv_2501_11280

end
