module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Filip Bělík, Yanlai Chen, Akil Narayan, "Greedy Rational
Approximation for Frequency-Domain Model Reduction of Parametric LTI Systems",
arXiv:2512.23814 (v1), https://arxiv.org/abs/2512.23814. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2512_23814/README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Papers.arxiv_2512_23814.ErrorEstimator
public import Papers.arxiv_2512_23814.LtiFrequencyDomain

/-!
# Successive Constraint Method (SCM), Natural-Norm SCM (NNSCM), and Real POD Reduction

Variational Rayleigh-quotient bounds, standard Successive Constraint Method (SCM) upper/lower
stability-factor surrogates, Natural-Norm SCM (NNSCM) linearization and multi-anchor lower bounds,
Algorithm 1 greedy enrichment invariants, frequency-subdomain partitioning, real-valued POD
dimension bound $r \le 2 r_0$, and a coupled `Fin 2` non-vacuous witness for Filip Bělík, Yanlai
Chen, and Akil Narayan, *Greedy Rational Approximation for Frequency-Domain Model Reduction of
Parametric LTI Systems* (`arXiv:2512.23814v1`, Sections 3.2, 3.5, 4.1.2, 4.1.3, and Appendix A).

## Main declarations

* **Section 3.2 preprint motivation hypothesis**:
  `SectorialHInftyDecayHypothesis`, `sectorialHInftyDecayHypothesis_iff`.
* **Standard SCM (`SCM`)**:
  `SCM.rayleigh_ge_eigenvalues₀_last`, `SCM.rayleigh_le_eigenvalues₀_zero`,
  `SCM.rayleighCoeff`, `SCM.scmObjective`,
  `SCM.norm_affineParametricMatrix_sq_div_eq_scmObjective`,
  `SCM.minSingularValue_sq_eq_sInf_scmObjective`, `SCM.rayleighCoeff_mem_Icc_eigenvalues₀`,
  `SCM.sigmaMinSqUB`, `SCM.minSingularValue_sq_le_sigmaMinSqUB`,
  `SCM.scmFeasibleSet`, `SCM.rayleighCoeff_mem_scmFeasibleSet`,
  `SCM.sigmaMinSqLB`, `SCM.sigmaMinSqLB_le_minSingularValue_sq`,
  `SCM.sigmaMinLB`, `SCM.sigmaMinLB_le_minSingularValue`,
  `SCM.sigmaMinSqUB_anti`, `SCM.sigmaMinSqLB_mono`,
  `SCM.scmRelativeGap`, `SCM.scmRelativeGap_eq_zero_of_attained`,
  `SCM.coupled_fin2_scm_nnscm_witness`.
* **Natural-Norm SCM (`NNSCM`) and Algorithm 1**:
  `NNSCM.nnscmRayleigh`, `NNSCM.nnscmBeta`, `NNSCM.nnscmBeta_self_eq_one`,
  `NNSCM.nnscmBeta_mul_minSingularValue_le`, `NNSCM.nnscmAffineCoeff`, `NNSCM.nnscmObjective`,
  `NNSCM.nnscmRayleigh_eq_nnscmObjective`, `NNSCM.abs_nnscmAffineCoeff_le`,
  `NNSCM.nnscmBetaUB`, `NNSCM.nnscmBeta_le_nnscmBetaUB`,
  `NNSCM.nnscmFeasibleSet`, `NNSCM.nnscmBetaLB`, `NNSCM.nnscmBetaLB_le_nnscmBeta`,
  `NNSCM.nnscmBetaLB_mono`, `NNSCM.nnscmRelativeGap`,
  `NNSCM.nnscmSigmaMinLB`, `NNSCM.nnscmSigmaMinLB_le_minSingularValue`,
  `NNSCM.norm_romError_le_surrogateErrorEstimator_of_nnscm`,
  `NNSCM.GreedyState`, `NNSCM.IsValidGreedyState`,
  `NNSCM.innerEnrichStep`, `NNSCM.outerEnrichStep`,
  `NNSCM.IsValidGreedyState.innerEnrichStep`, `NNSCM.IsValidGreedyState.outerEnrichStep`,
  `NNSCM.IsValidGreedyState.nnscmSigmaMinLB_le_minSingularValue`.
* **Frequency-subdomain partitioning and real POD dimension bound**:
  `NNSCM.freqSubdomain`, `NNSCM.iUnion_freqSubdomain_eq`,
  `NNSCM.subdomainSigmaMinLB`, `NNSCM.subdomainSigmaMinLB_le_minSingularValue`,
  `RBM.realImagConcat`, `RBM.rank_realImagConcat_le`,
  `RBM.re_mulVec_mem_range_realImagConcat`, `RBM.im_mulVec_mem_range_realImagConcat`,
  `RBM.galerkinProj_real_eq_complex_map`.

## Source correspondence

Corresponds to `contents.tex` and `appendix.tex`
(`arXiv:2512.23814v1`):
* Section 3.2 (`\label{ssec:theory}`, lines 221–225):
  `SectorialHInftyDecayHypothesis`, `sectorialHInftyDecayHypothesis_iff`.
* Section 3.5.1 (`\label{sssec:standard-scm}`,
  lines 302–358): `SCM.rayleighCoeff`, `SCM.scmObjective`,
  `SCM.minSingularValue_sq_eq_sInf_scmObjective`, `SCM.sigmaMinSqUB`,
  `SCM.minSingularValue_sq_le_sigmaMinSqUB`, `SCM.sigmaMinSqLB`, `SCM.sigmaMinLB`,
  `SCM.sigmaMinLB_le_minSingularValue`, `SCM.scmRelativeGap`.
* Section 3.5.2 (`\label{sssec:nnscm}`,
  lines 360–436) and Appendix A (`\label{alg:nnscm}`, lines 4–41):
  `NNSCM.nnscmBeta`, `NNSCM.nnscmBeta_self_eq_one`, `NNSCM.nnscmBeta_mul_minSingularValue_le`,
  `NNSCM.nnscmRayleigh_eq_nnscmObjective`, `NNSCM.abs_nnscmAffineCoeff_le`,
  `NNSCM.nnscmBetaUB`, `NNSCM.nnscmBetaLB`, `NNSCM.nnscmSigmaMinLB`,
  `NNSCM.nnscmSigmaMinLB_le_minSingularValue`, `NNSCM.GreedyState`,
  `NNSCM.IsValidGreedyState.outerEnrichStep`.
* Section 4.1.2 (`\label{sssec:results-nnscm}`, lines 456–461)
  and Section 4.1.3 (lines 464–476): `NNSCM.freqSubdomain`, `NNSCM.iUnion_freqSubdomain_eq`,
  `NNSCM.subdomainSigmaMinLB_le_minSingularValue`, `RBM.realImagConcat`,
  `RBM.rank_realImagConcat_le`, `RBM.galerkinProj_real_eq_complex_map`.

## Formalization Notes

* In `\eqref{eq:nnscm-beta}` and `\eqref{eq:nnscm-beta-affine}` (`contents.tex` lines 368, 385),
  the infimum domain is printed as `\bs v \in \C \setminus \{\bs 0\}` (missing the state-space
  exponent $n$ in $\C^n \setminus \{\bs 0\}$), and the denominators of
  `\eqref{eq:nnscm-beta-affine}` and line 391 omit the conjugate-transpose star on the first
  factor $\bs M(\obs P)^*$. `NNSCM.nnscmRayleigh` and `NNSCM.nnscmAffineCoeff` use
  `v ∈ EuclideanSpace ℂ ι` (`v ≠ 0`) and `‖(M pBar).toEuclideanLin v‖ ^ 2`.
-/

public section
noncomputable section
open Set
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

namespace Papers.arxiv_2512_23814

private lemma toEuclideanLin_conjTranspose_mul_apply {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (M₀ M₁ : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) :
    ((M₀ᴴ * M₁).toEuclideanLin v) = M₀ᴴ.toEuclideanLin (M₁.toEuclideanLin v) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec v.ofLp M₀ᴴ M₁).symm

private lemma re_inner_hermitianPart_conjTranspose_mul {κ ι : Type*} [Fintype κ]
    [Fintype ι] [DecidableEq ι] (M₀ M₁ : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) :
    (⟪v, (hermitianPart (M₀ᴴ * M₁)).toEuclideanLin v⟫_ℂ).re =
      (⟪M₀.toEuclideanLin v, M₁.toEuclideanLin v⟫_ℂ).re := by
  classical
  have h1 := ((M₀ᴴ * M₁).re_inner_hermitianPart v).trans (by rw [← hermitianPart_def])
  change (⟪v, (M₀ᴴ * M₁).toEuclideanLin v⟫_ℂ).re =
    (⟪v, (hermitianPart (M₀ᴴ * M₁)).toEuclideanLin v⟫_ℂ).re at h1
  rw [← h1, toEuclideanLin_conjTranspose_mul_apply,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-! ### 1. Unrefereed Preprint Sectorial $\mathcal{H}_\infty$ Decay Hypothesis (Section 3.2) -/

/-- The unrefereed 2026 preprint estimate cited as theoretical motivation in Section 3.2
(`\label{eq:sectorial-estimate}`, Chen, Gugercin, Li, and Narayan, 2026 preprint): for a
single-input single-output strictly dissipative LTI system $(A, B, C)$ whose state matrix $A$ is
sectorial with cone slope $m > 0$, the best rank-$r$ reduced transfer function achieves
exponential $\mathcal{H}_\infty$ decay $\le K \exp(-r / m)$. -/
def SectorialHInftyDecayHypothesis : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) (B : Matrix ι (Fin 1) ℂ) (C : Matrix (Fin 1) ι ℂ)
    {m ω : ℝ}, 0 < m → IsSectorialMatrix A m ω →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℕ, ∃ (Φ : Matrix ι (Fin r) ℂ),
      Φᴴ * Φ = 1 ∧
      LTI.hInftyNorm (fun ξ : ℝ ↦
        Matrix.pencilTransfer 1 A B C (Complex.I * (ξ : ℂ)) -
          Matrix.pencilTransfer 1 (galerkinProjA Φ A)
            (galerkinProjB Φ B) (galerkinProjC Φ C) (Complex.I * (ξ : ℂ))) ≤
        K * Real.exp (-(r : ℝ) / m)

@[simp, grind =] theorem sectorialHInftyDecayHypothesis_iff :
    SectorialHInftyDecayHypothesis ↔
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
        (A : Matrix ι ι ℂ) (B : Matrix ι (Fin 1) ℂ) (C : Matrix (Fin 1) ι ℂ)
        {m ω : ℝ}, 0 < m → IsSectorialMatrix A m ω →
        ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℕ, ∃ (Φ : Matrix ι (Fin r) ℂ),
          Φᴴ * Φ = 1 ∧
          LTI.hInftyNorm (fun ξ : ℝ ↦
            Matrix.pencilTransfer 1 A B C (Complex.I * (ξ : ℂ)) -
              Matrix.pencilTransfer 1 (galerkinProjA Φ A)
                (galerkinProjB Φ B) (galerkinProjC Φ C) (Complex.I * (ξ : ℂ))) ≤
            K * Real.exp (-(r : ℝ) / m) := by rfl

/-! ### 2. Standard Successive Constraint Method (Section 3.5.1) -/

namespace SCM

section HermitianRayleigh
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
private lemma re_inner_hermitian_eq_sum_eigenvalues₀ {G : Matrix ι ι ℂ} (hG : G.IsHermitian)
    (v : EuclideanSpace ℂ ι) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    let b := hG.eigenvectorBasis.reindex e.symm
    (⟪v, G.toEuclideanLin v⟫_ℂ).re = ∑ k : Fin (Fintype.card ι),
      hG.eigenvalues₀ k * ‖⟪b k, v⟫_ℂ‖ ^ 2 := by
  classical
  intro e b
  have heig (k : Fin (Fintype.card ι)) :
      G.toEuclideanLin (b k) = (hG.eigenvalues₀ k : ℂ) • b k := by
    have he : hG.eigenvalues (e k) = hG.eigenvalues₀ k := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm, ← he]
    apply WithLp.ofLp_injective 2; ext j
    simpa [Complex.real_smul] using congrFun (hG.mulVec_eigenvectorBasis (e k)) j
  have hv_repr : ∑ k, ⟪b k, v⟫_ℂ • b k = v := by
    simpa [OrthonormalBasis.repr_apply_apply] using b.sum_repr v
  have hGv : G.toEuclideanLin v =
      ∑ k, (⟪b k, v⟫_ℂ * (hG.eigenvalues₀ k : ℂ)) • b k := by
    conv_lhs => rw [← hv_repr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, heig k, smul_smul]
  have hinner : ⟪v, G.toEuclideanLin v⟫_ℂ =
      ∑ k, (hG.eigenvalues₀ k : ℂ) * (‖⟪b k, v⟫_ℂ‖ ^ 2 : ℂ) := by
    rw [hGv, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right]
    have hself : ⟪v, b k⟫_ℂ = starRingEnd ℂ ⟪b k, v⟫_ℂ := (inner_conj_symm v (b k)).symm
    rw [hself]
    have hnorm : starRingEnd ℂ ⟪b k, v⟫_ℂ * ⟪b k, v⟫_ℂ = (‖⟪b k, v⟫_ℂ‖ ^ 2 : ℂ) := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    calc
      ⟪b k, v⟫_ℂ * (hG.eigenvalues₀ k : ℂ) * starRingEnd ℂ ⟪b k, v⟫_ℂ =
          (hG.eigenvalues₀ k : ℂ) * (starRingEnd ℂ ⟪b k, v⟫_ℂ * ⟪b k, v⟫_ℂ) := by ring
      _ = (hG.eigenvalues₀ k : ℂ) * (‖⟪b k, v⟫_ℂ‖ ^ 2 : ℂ) := by rw [hnorm]
  rw [hinner, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

omit [Nonempty ι] in
private lemma norm_sq_eq_sum_eigenbasis {G : Matrix ι ι ℂ} (hG : G.IsHermitian)
    (v : EuclideanSpace ℂ ι) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    let b := hG.eigenvectorBasis.reindex e.symm
    ‖v‖ ^ 2 = ∑ k : Fin (Fintype.card ι), ‖⟪b k, v⟫_ℂ‖ ^ 2 := by
  intro e b
  have hparseval := b.repr.norm_map v
  rw [← hparseval, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [OrthonormalBasis.repr_apply_apply]

/-- Minimum-eigenvalue lower bound on the Rayleigh quotient of a Hermitian matrix `G`. -/
theorem rayleigh_ge_eigenvalues₀_last {G : Matrix ι ι ℂ} (hG : G.IsHermitian)
    {v : EuclideanSpace ℂ ι} (hv : v ≠ 0) :
    hG.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      (⟪v, G.toEuclideanLin v⟫_ℂ).re / ‖v‖ ^ 2 := by
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  rw [le_div_iff₀ hv_pos, re_inner_hermitian_eq_sum_eigenvalues₀ hG v,
    norm_sq_eq_sum_eigenbasis hG v, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk_le : k ≤ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    Nat.le_sub_one_of_lt k.isLt
  exact mul_le_mul_of_nonneg_right (hG.eigenvalues₀_antitone hk_le) (sq_nonneg _)

/-- Maximum-eigenvalue upper bound on the Rayleigh quotient of a Hermitian matrix `G`. -/
theorem rayleigh_le_eigenvalues₀_zero {G : Matrix ι ι ℂ} (hG : G.IsHermitian)
    {v : EuclideanSpace ℂ ι} (hv : v ≠ 0) :
    (⟪v, G.toEuclideanLin v⟫_ℂ).re / ‖v‖ ^ 2 ≤
      hG.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  rw [div_le_iff₀ hv_pos, re_inner_hermitian_eq_sum_eigenvalues₀ hG v,
    norm_sq_eq_sum_eigenbasis hG v, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (hG.eigenvalues₀_antitone (Nat.zero_le _)) (sq_nonneg _)

end HermitianRayleigh

section StandardSCM
variable {P ι σ : Type*} [Fintype ι] [DecidableEq ι]

/-- Parameter-independent Rayleigh quotient
$R_{j,m}(v) = \frac{v^* (M_j^* M_m)^{\mathrm{H}} v}{v^* v}$ of the Hermitian part of $M_j^* M_m$.
-/
def rayleighCoeff (M_aff : σ → Matrix ι ι ℂ) (j m : σ) (v : EuclideanSpace ℂ ι) : ℝ :=
  (⟪v, (hermitianPart ((M_aff j)ᴴ * M_aff m)).toEuclideanLin v⟫_ℂ).re / ‖v‖ ^ 2

theorem rayleighCoeff_def (M_aff : σ → Matrix ι ι ℂ) (j m : σ) (v : EuclideanSpace ℂ ι) :
    rayleighCoeff M_aff j m v =
      (⟪v, (hermitianPart ((M_aff j)ᴴ * M_aff m)).toEuclideanLin v⟫_ℂ).re / ‖v‖ ^ 2 := by rfl

/-- Symmetry of `rayleighCoeff` in `(j, m)`. -/
theorem rayleighCoeff_symm (M_aff : σ → Matrix ι ι ℂ) (j m : σ) (v : EuclideanSpace ℂ ι) :
    rayleighCoeff M_aff j m v = rayleighCoeff M_aff m j v := by
  rw [rayleighCoeff_def, rayleighCoeff_def]
  have hconj : ((M_aff j)ᴴ * M_aff m)ᴴ = (M_aff m)ᴴ * M_aff j := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [← hconj, hermitianPart_conjTranspose]

/-- Box bounds on `rayleighCoeff M_aff j m v` from the extremal eigenvalues of
$(M_j^* M_m)^{\mathrm{H}}$ (`contents.tex` line 334). -/
theorem rayleighCoeff_mem_Icc_eigenvalues₀ [Nonempty ι] (M_aff : σ → Matrix ι ι ℂ) (j m : σ)
    {v : EuclideanSpace ℂ ι} (hv : v ≠ 0) :
    let hG := isHermitian_hermitianPart ((M_aff j)ᴴ * M_aff m)
    rayleighCoeff M_aff j m v ∈
      Set.Icc (hG.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
        (hG.eigenvalues₀ ⟨0, Fintype.card_pos⟩) :=
  ⟨rayleigh_ge_eigenvalues₀_last _ hv, rayleigh_le_eigenvalues₀_zero _ hv⟩

/-- Standard SCM upper-triangular quadratic objective (`\eqref{eq:stability-variational-affine}`):
$\mathcal{J}(P, y) = \sum_{j} \sum_{m \ge j} (2 - \delta_{j,m}) \theta_j(P) \theta_m(P) y_{j,m}$. -/
def scmObjective [Fintype σ] [LinearOrder σ] (θ : σ → P → ℝ) (p : P) (y : σ → σ → ℝ) : ℝ :=
  ∑ j : σ, ∑ m ∈ Finset.univ.filter (fun m ↦ j ≤ m),
    (if j = m then (1 : ℝ) else 2) * θ j p * θ m p * y j m

theorem scmObjective_def [Fintype σ] [LinearOrder σ] (θ : σ → P → ℝ) (p : P) (y : σ → σ → ℝ) :
    scmObjective θ p y =
      ∑ j : σ, ∑ m ∈ Finset.univ.filter (fun m ↦ j ≤ m),
        (if j = m then (1 : ℝ) else 2) * θ j p * θ m p * y j m := by rfl

private lemma norm_affineParametricMatrix_sq_eq_double_sum [Fintype σ]
    (θ : σ → P → ℝ) (M_aff : σ → Matrix ι ι ℂ) (p : P) (v : EuclideanSpace ℂ ι) :
    ‖(LTI.affineParametricMatrix θ M_aff p).toEuclideanLin v‖ ^ 2 =
      ∑ j : σ, ∑ m : σ, θ j p * θ m p *
        (⟪v, (hermitianPart ((M_aff j)ᴴ * M_aff m)).toEuclideanLin v⟫_ℂ).re := by
  have hsum_mat : LTI.affineParametricMatrix θ M_aff p = ∑ j : σ, (θ j p : ℂ) • M_aff j := by
    ext a b; simp [LTI.affineParametricMatrix_apply, Matrix.sum_apply]
  have hact : (LTI.affineParametricMatrix θ M_aff p).toEuclideanLin v =
      ∑ j : σ, (θ j p : ℂ) • (M_aff j).toEuclideanLin v := by
    rw [hsum_mat, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply]
  have hnorm_c : ((‖(LTI.affineParametricMatrix θ M_aff p).toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) =
      ⟪(LTI.affineParametricMatrix θ M_aff p).toEuclideanLin v,
        (LTI.affineParametricMatrix θ M_aff p).toEuclideanLin v⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hsum_c : ((‖(LTI.affineParametricMatrix θ M_aff p).toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) =
      ∑ j : σ, ∑ m : σ, ((θ j p * θ m p : ℝ) : ℂ) *
        ⟪(M_aff j).toEuclideanLin v, (M_aff m).toEuclideanLin v⟫_ℂ := by
    rw [hnorm_c, hact, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hre := congrArg Complex.re hsum_c
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Complex.re_ofReal_mul, re_inner_hermitianPart_conjTranspose_mul]

/-- **Affine expansion of Rayleigh quotient (`\eqref{eq:stability-variational-affine}`)**:
for every `v ≠ 0`, `‖M(p) v‖₂² / ‖v‖₂² = J(p, R(v))`. -/
theorem norm_affineParametricMatrix_sq_div_eq_scmObjective [Fintype σ] [LinearOrder σ]
    (θ : σ → P → ℝ) (M_aff : σ → Matrix ι ι ℂ) (p : P) {v : EuclideanSpace ℂ ι} (_hv : v ≠ 0) :
    ‖(LTI.affineParametricMatrix θ M_aff p).toEuclideanLin v‖ ^ 2 / ‖v‖ ^ 2 =
      scmObjective θ p (fun j m ↦ rayleighCoeff M_aff j m v) := by
  rw [norm_affineParametricMatrix_sq_eq_double_sum, scmObjective_def]
  let f : σ → σ → ℝ := fun j m ↦ θ j p * θ m p * rayleighCoeff M_aff j m v
  have hsymm (j m : σ) : f j m = f m j := by
    dsimp only [f]; rw [rayleighCoeff_symm, mul_comm (θ j p) (θ m p)]
  have hsplit : ∑ j : σ, ∑ m : σ, f j m =
      (∑ j : σ, ∑ m ∈ Finset.univ.filter (fun m ↦ j ≤ m), f j m) +
      (∑ j : σ, ∑ m ∈ Finset.univ.filter (fun m ↦ ¬ j ≤ m), f j m) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun m ↦ j ≤ m) (f j)).symm
  have hswap : (∑ j : σ, ∑ m ∈ Finset.univ.filter (fun m ↦ ¬ j ≤ m), f j m) =
      ∑ j : σ, ∑ m ∈ Finset.univ.filter (fun m ↦ j < m), f j m := by
    calc
      ∑ j : σ, ∑ m ∈ Finset.univ.filter (fun m ↦ ¬ j ≤ m), f j m
        = ∑ j : σ, ∑ m ∈ Finset.univ.filter (fun m ↦ m < j), f m j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            refine Finset.sum_congr ?_ fun m _ ↦ hsymm j m
            ext m; simp [not_le]
      _ = ∑ j : σ, ∑ m ∈ Finset.univ.filter (fun m ↦ j < m), f j m := by
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
  have hdiag : ∀ j : σ,
      (∑ m ∈ Finset.univ.filter (fun m ↦ j ≤ m), f j m) +
        (∑ m ∈ Finset.univ.filter (fun m ↦ j < m), f j m) =
      ∑ m ∈ Finset.univ.filter (fun m ↦ j ≤ m),
        (if j = m then (1 : ℝ) else 2) * f j m := by
    intro j
    have hsub : Finset.univ.filter (fun m ↦ j < m) ⊆
        Finset.univ.filter (fun m ↦ j ≤ m) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      exact le_of_lt hm
    have hsdiff_eq : (Finset.univ.filter (fun m ↦ j ≤ m)) \
        (Finset.univ.filter (fun m ↦ j < m)) = {j} := by
      ext m; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun h ↦ le_antisymm (not_lt.mp h.2) h.1, fun h ↦ h ▸ ⟨le_rfl, lt_irrefl m⟩⟩
    have hlhs : (∑ m ∈ Finset.univ.filter (fun m ↦ j ≤ m), f j m) +
        (∑ m ∈ Finset.univ.filter (fun m ↦ j < m), f j m) =
        f j j + 2 * ∑ m ∈ Finset.univ.filter (fun m ↦ j < m), f j m := by
      rw [← Finset.sum_sdiff hsub, hsdiff_eq, Finset.sum_singleton]; ring
    have hrhs : ∑ m ∈ Finset.univ.filter (fun m ↦ j ≤ m),
        (if j = m then (1 : ℝ) else 2) * f j m =
        f j j + 2 * ∑ m ∈ Finset.univ.filter (fun m ↦ j < m), f j m := by
      rw [← Finset.sum_sdiff hsub, hsdiff_eq, Finset.sum_singleton]
      simp only [↓reduceIte, one_mul]
      rw [add_right_inj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hne : j ≠ m := ne_of_lt (Finset.mem_filter.mp hm).2
      simp [hne]
    rw [hlhs, hrhs]
  have hpair : ∑ j : σ, ∑ m : σ, f j m =
      ∑ j : σ, ∑ m ∈ Finset.univ.filter (fun m ↦ j ≤ m),
        (if j = m then (1 : ℝ) else 2) * θ j p * θ m p * rayleighCoeff M_aff j m v := by
    rw [hsplit, hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hdiag j]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [f]; ring
  rw [← hpair, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [f]; rw [rayleighCoeff_def, mul_div_assoc]

/-- **Variational affine formula (`\eqref{eq:stability-variational-affine}`)**:
$\sigma_{\min}(M(p))^2 = \inf_{v \neq 0} \mathcal{J}(p, R(v))$. -/
theorem minSingularValue_sq_eq_sInf_scmObjective [Fintype σ] [LinearOrder σ] [Nonempty ι]
    (θ : σ → P → ℝ) (M_aff : σ → Matrix ι ι ℂ) (p : P) :
    (minSingularValue (LTI.affineParametricMatrix θ M_aff p)) ^ 2 =
      sInf ((fun v : EuclideanSpace ℂ ι ↦
        scmObjective θ p (fun j m ↦ rayleighCoeff M_aff j m v)) ''
        {v : EuclideanSpace ℂ ι | v ≠ 0}) := by
  rw [minSingularValue_sq_eq_sInf_norm_sq]
  congr 1; ext r; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact exists_congr fun v ↦ and_congr_right fun hv ↦ by
    rw [norm_affineParametricMatrix_sq_div_eq_scmObjective θ M_aff p hv]

/-- Standard SCM upper bound `\eqref{eq:stability-ub}`:
$\sigma_{\min}^{\mathrm{UB}}(P, \mathcal{C}_k)^2 = \inf_{P_\ell \in \mathcal{C}_k}
\mathcal{J}(P, y(v(P_\ell)))$. -/
def sigmaMinSqUB [Fintype σ] [LinearOrder σ] (θ : σ → P → ℝ) (M_aff : σ → Matrix ι ι ℂ)
    (C : Set P) (v_sample : P → EuclideanSpace ℂ ι) (p : P) : ℝ :=
  sInf ((fun p_l : P ↦
    scmObjective θ p (fun j m ↦ rayleighCoeff M_aff j m (v_sample p_l))) '' C)

theorem sigmaMinSqUB_def [Fintype σ] [LinearOrder σ] (θ : σ → P → ℝ) (M_aff : σ → Matrix ι ι ℂ)
    (C : Set P) (v_sample : P → EuclideanSpace ℂ ι) (p : P) :
    sigmaMinSqUB θ M_aff C v_sample p =
      sInf ((fun p_l : P ↦
        scmObjective θ p (fun j m ↦ rayleighCoeff M_aff j m (v_sample p_l))) '' C) := by rfl

/-- **Standard SCM upper-bound guarantee (`\eqref{eq:stability-ub}`)**:
for any nonempty sample set `C` of nonzero vectors `v_sample p_l ≠ 0`,
$\sigma_{\min}(M(p))^2 \le \sigma_{\min}^{\mathrm{UB}}(p, \mathcal{C}_k)^2$. -/
theorem minSingularValue_sq_le_sigmaMinSqUB [Fintype σ] [LinearOrder σ] [Nonempty ι]
    (θ : σ → P → ℝ) (M_aff : σ → Matrix ι ι ℂ) {C : Set P} (hC : C.Nonempty)
    {v_sample : P → EuclideanSpace ℂ ι} (hv : ∀ p_l ∈ C, v_sample p_l ≠ 0) (p : P) :
    (minSingularValue (LTI.affineParametricMatrix θ M_aff p)) ^ 2 ≤
      sigmaMinSqUB θ M_aff C v_sample p := by
  rw [sigmaMinSqUB_def]
  refine le_csInf (hC.image _) ?_
  rintro _ ⟨p_l, hp_l, rfl⟩
  dsimp only
  rw [← norm_affineParametricMatrix_sq_div_eq_scmObjective θ M_aff p (hv p_l hp_l)]
  have hleast := isLeast_rayleighQuotient_conjTranspose_mul_self
    (LTI.affineParametricMatrix θ M_aff p)
  have hnorm_eq : (⟪v_sample p_l,
      ((LTI.affineParametricMatrix θ M_aff p)ᴴ *
        LTI.affineParametricMatrix θ M_aff p).toEuclideanLin (v_sample p_l)⟫_ℂ).re =
      ‖(LTI.affineParametricMatrix θ M_aff p).toEuclideanLin (v_sample p_l)‖ ^ 2 := by
    rw [toEuclideanLin_conjTranspose_mul_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [← hnorm_eq]
  exact hleast.2 ⟨v_sample p_l, hv p_l hp_l, rfl⟩

/-- Enrichment antitonicity of `sigmaMinSqUB`: enlarging `C₁ ⊆ C₂` tightens the upper bound. -/
theorem sigmaMinSqUB_anti [Fintype σ] [LinearOrder σ] (θ : σ → P → ℝ) (M_aff : σ → Matrix ι ι ℂ)
    {C₁ C₂ : Set P} (hC₁ : C₁.Nonempty) (hsub : C₁ ⊆ C₂)
    {v_sample : P → EuclideanSpace ℂ ι} (p : P)
    (hbdd : BddBelow ((fun p_l : P ↦
      scmObjective θ p (fun j m ↦ rayleighCoeff M_aff j m (v_sample p_l))) '' C₂)) :
    sigmaMinSqUB θ M_aff C₂ v_sample p ≤ sigmaMinSqUB θ M_aff C₁ v_sample p :=
  csInf_le_csInf hbdd (hC₁.image _) (Set.image_mono hsub)

/-- Relaxed LP feasible set `\eqref{eq:stability-lb}` for standard SCM: symmetric coordinates
$y_{j,m}$ inside the Hermitian eigenvalue box bounds satisfying
$\mathcal{J}(P_\ell, y) \ge \sigma_{\min}(M(P_\ell))^2$ for all $P_\ell \in \mathcal{N}(P)$. -/
def scmFeasibleSet [Fintype σ] [LinearOrder σ] [Nonempty ι] (θ : σ → P → ℝ)
    (M_aff : σ → Matrix ι ι ℂ) (N_set : Set P) : Set (σ → σ → ℝ) :=
  { y : σ → σ → ℝ |
    (∀ j m : σ, j ≤ m →
      let hG := isHermitian_hermitianPart ((M_aff j)ᴴ * M_aff m)
      y j m ∈ Set.Icc
        (hG.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
        (hG.eigenvalues₀ ⟨0, Fintype.card_pos⟩)) ∧
    (∀ p_l ∈ N_set,
      (minSingularValue (LTI.affineParametricMatrix θ M_aff p_l)) ^ 2 ≤ scmObjective θ p_l y) }

/-- Every nonzero vector `v` induces a feasible Rayleigh vector
`fun j m ↦ rayleighCoeff M_aff j m v` in `scmFeasibleSet`. -/
theorem rayleighCoeff_mem_scmFeasibleSet [Fintype σ] [LinearOrder σ] [Nonempty ι]
    (θ : σ → P → ℝ) (M_aff : σ → Matrix ι ι ℂ) (N_set : Set P)
    {v : EuclideanSpace ℂ ι} (hv : v ≠ 0) :
    (fun j m ↦ rayleighCoeff M_aff j m v) ∈ scmFeasibleSet θ M_aff N_set := by
  refine ⟨fun j m _ ↦ rayleighCoeff_mem_Icc_eigenvalues₀ M_aff j m hv, fun p_l _ ↦ ?_⟩
  rw [← norm_affineParametricMatrix_sq_div_eq_scmObjective θ M_aff p_l hv]
  have hleast := isLeast_rayleighQuotient_conjTranspose_mul_self
    (LTI.affineParametricMatrix θ M_aff p_l)
  have hnorm_eq : (⟪v,
      ((LTI.affineParametricMatrix θ M_aff p_l)ᴴ *
        LTI.affineParametricMatrix θ M_aff p_l).toEuclideanLin v⟫_ℂ).re =
      ‖(LTI.affineParametricMatrix θ M_aff p_l).toEuclideanLin v‖ ^ 2 := by
    rw [toEuclideanLin_conjTranspose_mul_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [← hnorm_eq]
  exact hleast.2 ⟨v, hv, rfl⟩

/-- Relaxed LP lower bound `\eqref{eq:stability-lb}`:
$\widetilde{\sigma}_{\min}^{\mathrm{LB}}(P, \mathcal{C}_k)^2 =
\inf \{ \mathcal{J}(P, y) \mid y \in Y_{\mathrm{SCM}} \}$. -/
def sigmaMinSqLB [Fintype σ] [LinearOrder σ] [Nonempty ι] (θ : σ → P → ℝ)
    (M_aff : σ → Matrix ι ι ℂ) (N_set : Set P) (p : P) : ℝ :=
  sInf ((fun y ↦ scmObjective θ p y) '' scmFeasibleSet θ M_aff N_set)

/-- Nonnegative lower-bound surrogate `\eqref{eq:stability-lb}`:
$\sigma_{\min}^{\mathrm{LB}}(P, \mathcal{C}_k) =
\sqrt{\max(0, \widetilde{\sigma}_{\min}^{\mathrm{LB}}(P, \mathcal{C}_k)^2)}$. -/
def sigmaMinLB [Fintype σ] [LinearOrder σ] [Nonempty ι] (θ : σ → P → ℝ)
    (M_aff : σ → Matrix ι ι ℂ) (N_set : Set P) (p : P) : ℝ :=
  Real.sqrt (max 0 (sigmaMinSqLB θ M_aff N_set p))

private lemma bddBelow_image_scmObjective [Fintype σ] [LinearOrder σ] [Nonempty ι]
    (θ : σ → P → ℝ) (M_aff : σ → Matrix ι ι ℂ) (N_set : Set P) (p : P) :
    BddBelow ((fun y ↦ scmObjective θ p y) '' scmFeasibleSet θ M_aff N_set) := by
  let boxMax (j m : σ) : ℝ :=
    let hG := isHermitian_hermitianPart ((M_aff j)ᴴ * M_aff m)
    max |hG.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩|
      |hG.eigenvalues₀ ⟨0, Fintype.card_pos⟩|
  let B : ℝ := ∑ j : σ, ∑ m ∈ Finset.univ.filter (fun m ↦ j ≤ m),
    |(if j = m then (1 : ℝ) else 2) * θ j p * θ m p| * boxMax j m
  refine ⟨-B, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [neg_le]
  calc
    -(scmObjective θ p y) ≤ |scmObjective θ p y| := neg_le_abs _
    _ ≤ ∑ j : σ, |∑ m ∈ Finset.univ.filter (fun m ↦ j ≤ m),
          (if j = m then (1 : ℝ) else 2) * θ j p * θ m p * y j m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : σ, ∑ m ∈ Finset.univ.filter (fun m ↦ j ≤ m),
          |(if j = m then (1 : ℝ) else 2) * θ j p * θ m p * y j m| :=
        Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ B := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun m hm ↦ ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hbox := hy.1 j m (Finset.mem_filter.mp hm).2
        dsimp only at hbox
        exact abs_le.mpr
          ⟨by linarith [hbox.1, neg_abs_le ((isHermitian_hermitianPart
                ((M_aff j)ᴴ * M_aff m)).eigenvalues₀
                ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩),
              le_max_left |(isHermitian_hermitianPart ((M_aff j)ᴴ * M_aff m)).eigenvalues₀
                ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩|
                |(isHermitian_hermitianPart ((M_aff j)ᴴ * M_aff m)).eigenvalues₀
                  ⟨0, Fintype.card_pos⟩|],
           by linarith [hbox.2, le_abs_self ((isHermitian_hermitianPart
                ((M_aff j)ᴴ * M_aff m)).eigenvalues₀ ⟨0, Fintype.card_pos⟩),
              le_max_right |(isHermitian_hermitianPart ((M_aff j)ᴴ * M_aff m)).eigenvalues₀
                ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩|
                |(isHermitian_hermitianPart ((M_aff j)ᴴ * M_aff m)).eigenvalues₀
                  ⟨0, Fintype.card_pos⟩|]⟩

/-- **Standard SCM squared lower-bound guarantee (`\eqref{eq:stability-lb}`)**:
$\widetilde{\sigma}_{\min}^{\mathrm{LB}}(p, \mathcal{C}_k)^2 \le \sigma_{\min}(M(p))^2$. -/
theorem sigmaMinSqLB_le_minSingularValue_sq [Fintype σ] [LinearOrder σ] [Nonempty ι]
    (θ : σ → P → ℝ) (M_aff : σ → Matrix ι ι ℂ) (N_set : Set P) (p : P) :
    sigmaMinSqLB θ M_aff N_set p ≤
      (minSingularValue (LTI.affineParametricMatrix θ M_aff p)) ^ 2 := by
  have hleast := isLeast_rayleighQuotient_conjTranspose_mul_self
    (LTI.affineParametricMatrix θ M_aff p)
  obtain ⟨v₀, hv₀, hv₀_eq⟩ := hleast.1
  have hv₀_norm :
      ‖(LTI.affineParametricMatrix θ M_aff p).toEuclideanLin v₀‖ ^ 2 / ‖v₀‖ ^ 2 =
        (minSingularValue (LTI.affineParametricMatrix θ M_aff p)) ^ 2 := by
    rw [← hv₀_eq]
    dsimp only
    rw [toEuclideanLin_conjTranspose_mul_apply,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]; norm_cast
  rw [← hv₀_norm, norm_affineParametricMatrix_sq_div_eq_scmObjective θ M_aff p hv₀]
  exact csInf_le (bddBelow_image_scmObjective θ M_aff N_set p)
    ⟨_, rayleighCoeff_mem_scmFeasibleSet θ M_aff N_set hv₀, rfl⟩

/-- **Standard SCM singular-value lower-bound guarantee (`contents.tex` line 346)**:
$\sigma_{\min}^{\mathrm{LB}}(p, \mathcal{C}_k) \le \sigma_{\min}(M(p))$. -/
theorem sigmaMinLB_le_minSingularValue [Fintype σ] [LinearOrder σ] [Nonempty ι]
    (θ : σ → P → ℝ) (M_aff : σ → Matrix ι ι ℂ) (N_set : Set P) (p : P) :
    sigmaMinLB θ M_aff N_set p ≤ minSingularValue (LTI.affineParametricMatrix θ M_aff p) := by
  rw [sigmaMinLB, ← Real.sqrt_sq (minSingularValue_nonneg _)]
  refine Real.sqrt_le_sqrt (max_le ?_ (sigmaMinSqLB_le_minSingularValue_sq θ M_aff N_set p))
  exact sq_nonneg _

/-- Enrichment monotonicity of `sigmaMinSqLB`: adding constraints `N₁ ⊆ N₂` raises the lower bound.
-/
theorem sigmaMinSqLB_mono [Fintype σ] [LinearOrder σ] [Nonempty ι]
    (θ : σ → P → ℝ) (M_aff : σ → Matrix ι ι ℂ) {N₁ N₂ : Set P} (hsub : N₁ ⊆ N₂) (p : P) :
    sigmaMinSqLB θ M_aff N₁ p ≤ sigmaMinSqLB θ M_aff N₂ p := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e₀ : EuclideanSpace ℂ ι := EuclideanSpace.single i₀ 1
  have he₀ : e₀ ≠ 0 := by
    intro h0; have := congrFun (congrArg WithLp.ofLp h0) i₀; simp [e₀] at this
  have hne : ((fun y ↦ scmObjective θ p y) '' scmFeasibleSet θ M_aff N₂).Nonempty :=
    ⟨_, ⟨_, rayleighCoeff_mem_scmFeasibleSet θ M_aff N₂ he₀, rfl⟩⟩
  refine csInf_le_csInf (bddBelow_image_scmObjective θ M_aff N₁ p) hne ?_
  refine Set.image_mono fun y hy ↦ ⟨hy.1, fun p_l hp_l ↦ hy.2 p_l (hsub hp_l)⟩

/-- Standard SCM relative gap `\eqref{eq:scm-relative-gap}`:
$\epsilon(P, \mathcal{C}_k) = \frac{\sigma_{\min}^{\mathrm{UB}}(P, \mathcal{C}_k)^2 -
\widetilde{\sigma}_{\min}^{\mathrm{LB}}(P, \mathcal{C}_k)^2}
{\sigma_{\min}^{\mathrm{UB}}(P, \mathcal{C}_k)^2}$. -/
def scmRelativeGap [Fintype σ] [LinearOrder σ] [Nonempty ι] (θ : σ → P → ℝ)
    (M_aff : σ → Matrix ι ι ℂ) (C N_set : Set P) (v_sample : P → EuclideanSpace ℂ ι) (p : P) : ℝ :=
  (sigmaMinSqUB θ M_aff C v_sample p - sigmaMinSqLB θ M_aff N_set p) /
    sigmaMinSqUB θ M_aff C v_sample p

/-- Nonnegativity of `scmRelativeGap` whenever `0 < sigmaMinSqUB`. -/
theorem scmRelativeGap_nonneg [Fintype σ] [LinearOrder σ] [Nonempty ι]
    (θ : σ → P → ℝ) (M_aff : σ → Matrix ι ι ℂ) {C N_set : Set P} (hC : C.Nonempty)
    {v_sample : P → EuclideanSpace ℂ ι} (hv : ∀ p_l ∈ C, v_sample p_l ≠ 0) (p : P)
    (hub_pos : 0 < sigmaMinSqUB θ M_aff C v_sample p) :
    0 ≤ scmRelativeGap θ M_aff C N_set v_sample p := by
  rw [scmRelativeGap]
  have hle : sigmaMinSqLB θ M_aff N_set p ≤ sigmaMinSqUB θ M_aff C v_sample p :=
    (sigmaMinSqLB_le_minSingularValue_sq θ M_aff N_set p).trans
      (minSingularValue_sq_le_sigmaMinSqUB θ M_aff hC hv p)
  exact div_nonneg (sub_nonneg.mpr hle) hub_pos.le

/-- Exactness at constrained parameter points: if `p ∈ N_set`, `p ∈ C`, and `v_sample p` attains
$\sigma_{\min}(M(p))$, then `scmRelativeGap` vanishes at `p`. -/
theorem scmRelativeGap_eq_zero_of_attained [Fintype σ] [LinearOrder σ] [Nonempty ι]
    (θ : σ → P → ℝ) (M_aff : σ → Matrix ι ι ℂ) {C N_set : Set P}
    {v_sample : P → EuclideanSpace ℂ ι} (hv : ∀ p_l ∈ C, v_sample p_l ≠ 0)
    {p : P} (hpC : p ∈ C) (hpN : p ∈ N_set)
    (hatt : ‖(LTI.affineParametricMatrix θ M_aff p).toEuclideanLin (v_sample p)‖ ^ 2 /
      ‖v_sample p‖ ^ 2 = (minSingularValue (LTI.affineParametricMatrix θ M_aff p)) ^ 2) :
    scmRelativeGap θ M_aff C N_set v_sample p = 0 := by
  have hub_eq : sigmaMinSqUB θ M_aff C v_sample p =
      (minSingularValue (LTI.affineParametricMatrix θ M_aff p)) ^ 2 := by
    refine le_antisymm ?_ (minSingularValue_sq_le_sigmaMinSqUB θ M_aff ⟨p, hpC⟩ hv p)
    have hbdd : BddBelow ((fun p_l : P ↦
        scmObjective θ p (fun j m ↦ rayleighCoeff M_aff j m (v_sample p_l))) '' C) := by
      refine ⟨(minSingularValue (LTI.affineParametricMatrix θ M_aff p)) ^ 2, ?_⟩
      rintro _ ⟨p_l, hp_l, rfl⟩
      dsimp only
      rw [← norm_affineParametricMatrix_sq_div_eq_scmObjective θ M_aff p (hv p_l hp_l)]
      have hleast := isLeast_rayleighQuotient_conjTranspose_mul_self
        (LTI.affineParametricMatrix θ M_aff p)
      have hnorm_eq : (⟪v_sample p_l,
          ((LTI.affineParametricMatrix θ M_aff p)ᴴ *
            LTI.affineParametricMatrix θ M_aff p).toEuclideanLin (v_sample p_l)⟫_ℂ).re =
          ‖(LTI.affineParametricMatrix θ M_aff p).toEuclideanLin (v_sample p_l)‖ ^ 2 := by
        rw [toEuclideanLin_conjTranspose_mul_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; norm_cast
      rw [← hnorm_eq]
      exact hleast.2 ⟨v_sample p_l, hv p_l hp_l, rfl⟩
    calc
      sigmaMinSqUB θ M_aff C v_sample p ≤
          scmObjective θ p (fun j m ↦ rayleighCoeff M_aff j m (v_sample p)) :=
        csInf_le hbdd ⟨p, hpC, rfl⟩
      _ = ‖(LTI.affineParametricMatrix θ M_aff p).toEuclideanLin (v_sample p)‖ ^ 2 /
            ‖v_sample p‖ ^ 2 :=
        (norm_affineParametricMatrix_sq_div_eq_scmObjective θ M_aff p (hv p hpC)).symm
      _ = (minSingularValue (LTI.affineParametricMatrix θ M_aff p)) ^ 2 := hatt
  have hlb_eq : sigmaMinSqLB θ M_aff N_set p =
      (minSingularValue (LTI.affineParametricMatrix θ M_aff p)) ^ 2 := by
    refine le_antisymm (sigmaMinSqLB_le_minSingularValue_sq θ M_aff N_set p) ?_
    refine le_csInf ⟨_, ⟨_, rayleighCoeff_mem_scmFeasibleSet θ M_aff N_set (hv p hpC), rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hy.2 p hpN
  rw [scmRelativeGap, hub_eq, hlb_eq, sub_self, zero_div]

end StandardSCM

/-! ### 3. Natural-Norm Successive Constraint Method (Section 3.5.2 & Appendix A) -/

namespace NNSCM

section NaturalNormCore
variable {P ι σ : Type*} [Fintype ι] [DecidableEq ι]

/-- Natural-norm generalized Rayleigh quotient (`\eqref{eq:nnscm-beta}`):
$\frac{v^* (M(\overline{P})^* M(P))^{\mathrm{H}} v}{\|M(\overline{P}) v\|_2^2}$. -/
def nnscmRayleigh (M : P → Matrix ι ι ℂ) (p pBar : P) (v : EuclideanSpace ℂ ι) : ℝ :=
  (⟪v, (hermitianPart ((M pBar)ᴴ * M p)).toEuclideanLin v⟫_ℂ).re /
    ‖(M pBar).toEuclideanLin v‖ ^ 2

theorem nnscmRayleigh_def (M : P → Matrix ι ι ℂ) (p pBar : P) (v : EuclideanSpace ℂ ι) :
    nnscmRayleigh M p pBar v =
      (⟪v, (hermitianPart ((M pBar)ᴴ * M p)).toEuclideanLin v⟫_ℂ).re /
        ‖(M pBar).toEuclideanLin v‖ ^ 2 := by rfl

/-- Natural-norm stability infimum `\eqref{eq:nnscm-beta}`:
$\beta(P, \overline{P}) = \inf_{v \neq 0} \frac{v^* (M(\overline{P})^* M(P))^{\mathrm{H}} v}
{\|M(\overline{P}) v\|_2^2}$. -/
def nnscmBeta (M : P → Matrix ι ι ℂ) (p pBar : P) : ℝ :=
  sInf ((nnscmRayleigh M p pBar) '' {v : EuclideanSpace ℂ ι | v ≠ 0})

theorem nnscmBeta_def (M : P → Matrix ι ι ℂ) (p pBar : P) :
    nnscmBeta M p pBar =
      sInf ((nnscmRayleigh M p pBar) '' {v : EuclideanSpace ℂ ι | v ≠ 0}) := by rfl

private lemma norm_toEuclideanLin_pos_of_isUnit [Nonempty ι] {A : Matrix ι ι ℂ}
    (hA : IsUnit A) {v : EuclideanSpace ℂ ι} (hv : v ≠ 0) :
    0 < ‖A.toEuclideanLin v‖ := by
  have hσ : 0 < minSingularValue A := minSingularValue_pos_iff_isUnit.mpr hA
  exact (mul_pos hσ (norm_pos_iff.mpr hv)).trans_le (minSingularValue_mul_norm_le A v)

private lemma abs_nnscmRayleigh_le [Nonempty ι] (M : P → Matrix ι ι ℂ) (p : P)
    {pBar : P} (hpBar : IsUnit (M pBar)) {v : EuclideanSpace ℂ ι} (hv : v ≠ 0) :
    |nnscmRayleigh M p pBar v| ≤ maxSingularValue (M p) / minSingularValue (M pBar) := by
  have hMv_pos : 0 < ‖(M pBar).toEuclideanLin v‖ := norm_toEuclideanLin_pos_of_isUnit hpBar hv
  have hσ_pos : 0 < minSingularValue (M pBar) := minSingularValue_pos_iff_isUnit.mpr hpBar
  rw [nnscmRayleigh_def, abs_div, abs_of_pos (sq_pos_of_pos hMv_pos)]
  have hcs := abs_re_inner_hermitianPart_conjTranspose_mul_le (M pBar) (M p) v
  calc
    |(⟪v, (hermitianPart ((M pBar)ᴴ * M p)).toEuclideanLin v⟫_ℂ).re| /
        ‖(M pBar).toEuclideanLin v‖ ^ 2
      ≤ (‖(M pBar).toEuclideanLin v‖ * ‖(M p).toEuclideanLin v‖) /
          ‖(M pBar).toEuclideanLin v‖ ^ 2 :=
        div_le_div_of_nonneg_right hcs (sq_nonneg _)
    _ = ‖(M p).toEuclideanLin v‖ / ‖(M pBar).toEuclideanLin v‖ := by
        rw [sq, mul_div_mul_left _ _ hMv_pos.ne']
    _ ≤ (maxSingularValue (M p) * ‖v‖) / (minSingularValue (M pBar) * ‖v‖) := by
        refine div_le_div₀ (mul_nonneg (maxSingularValue_nonneg _) (norm_nonneg v))
          (norm_toEuclideanLin_le_maxSingularValue (M p) v)
          (mul_pos hσ_pos (norm_pos_iff.mpr hv))
          (minSingularValue_mul_norm_le (M pBar) v)
    _ = maxSingularValue (M p) / minSingularValue (M pBar) :=
        mul_div_mul_right _ _ (norm_pos_iff.mpr hv).ne'

private lemma bddBelow_image_nnscmRayleigh [Nonempty ι] (M : P → Matrix ι ι ℂ) (p : P)
    {pBar : P} (hpBar : IsUnit (M pBar)) :
    BddBelow ((nnscmRayleigh M p pBar) '' {v : EuclideanSpace ℂ ι | v ≠ 0}) := by
  refine ⟨-(maxSingularValue (M p) / minSingularValue (M pBar)), ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have h1 : -(maxSingularValue (M p) / minSingularValue (M pBar)) ≤ -|nnscmRayleigh M p pBar v| :=
    neg_le_neg (abs_nnscmRayleigh_le M p hpBar hv)
  exact h1.trans (neg_abs_le _)

/-- At `p = pBar` with invertible `M pBar`, $\beta(\overline{P}, \overline{P}) = 1$
(`contents.tex` line 370). -/
theorem nnscmBeta_self_eq_one [Nonempty ι] (M : P → Matrix ι ι ℂ)
    {pBar : P} (hpBar : IsUnit (M pBar)) :
    nnscmBeta M pBar pBar = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e₀ : EuclideanSpace ℂ ι := EuclideanSpace.single i₀ 1
  have he₀ : e₀ ≠ 0 := by
    intro h0; have := congrFun (congrArg WithLp.ofLp h0) i₀; simp [e₀] at this
  have hconst {v : EuclideanSpace ℂ ι} (hv : v ≠ 0) : nnscmRayleigh M pBar pBar v = 1 := by
    have hMv_pos : 0 < ‖(M pBar).toEuclideanLin v‖ := norm_toEuclideanLin_pos_of_isUnit hpBar hv
    rw [nnscmRayleigh_def, re_inner_hermitianPart_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    norm_cast
    exact div_self (sq_pos_of_pos hMv_pos).ne'
  rw [nnscmBeta_def]
  refine le_antisymm ?_ ?_
  · rw [← hconst he₀]
    exact csInf_le (bddBelow_image_nnscmRayleigh M pBar hpBar) ⟨e₀, he₀, rfl⟩
  · refine le_csInf ⟨_, ⟨e₀, he₀, rfl⟩⟩ ?_
    rintro _ ⟨v, hv, rfl⟩; rw [hconst hv]

/-- **Key NNSCM stability lower-bound inequality (`contents.tex` line 376)**:
for every invertible anchor `M pBar` and every `p`,
$\beta(P, \overline{P}) \, \sigma_{\min}(M(\overline{P})) \le \sigma_{\min}(M(P))$. -/
theorem nnscmBeta_mul_minSingularValue_le [Nonempty ι] (M : P → Matrix ι ι ℂ) (p : P)
    {pBar : P} (hpBar : IsUnit (M pBar)) :
    nnscmBeta M p pBar * minSingularValue (M pBar) ≤ minSingularValue (M p) := by
  have hσbar_pos : 0 < minSingularValue (M pBar) := minSingularValue_pos_iff_isUnit.mpr hpBar
  have hleast := isLeast_rayleighQuotient_conjTranspose_mul_self (M p)
  obtain ⟨v₀, hv₀, hv₀_eq⟩ := hleast.1
  have hMv_pos : 0 < ‖(M pBar).toEuclideanLin v₀‖ := norm_toEuclideanLin_pos_of_isUnit hpBar hv₀
  have hbeta_le : nnscmBeta M p pBar ≤
      ‖(M p).toEuclideanLin v₀‖ / ‖(M pBar).toEuclideanLin v₀‖ := by
    have h1 : nnscmBeta M p pBar ≤ nnscmRayleigh M p pBar v₀ :=
      csInf_le (bddBelow_image_nnscmRayleigh M p hpBar) ⟨v₀, hv₀, rfl⟩
    have h2 : nnscmRayleigh M p pBar v₀ ≤
        ‖(M p).toEuclideanLin v₀‖ / ‖(M pBar).toEuclideanLin v₀‖ := by
      rw [nnscmRayleigh_def, div_le_div_iff₀ (sq_pos_of_pos hMv_pos) hMv_pos]
      calc
        (⟪v₀, (hermitianPart ((M pBar)ᴴ * M p)).toEuclideanLin v₀⟫_ℂ).re *
            ‖(M pBar).toEuclideanLin v₀‖
          ≤ |(⟪v₀, (hermitianPart ((M pBar)ᴴ * M p)).toEuclideanLin v₀⟫_ℂ).re| *
              ‖(M pBar).toEuclideanLin v₀‖ :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hMv_pos.le
        _ ≤ (‖(M pBar).toEuclideanLin v₀‖ * ‖(M p).toEuclideanLin v₀‖) *
              ‖(M pBar).toEuclideanLin v₀‖ :=
            mul_le_mul_of_nonneg_right
              (abs_re_inner_hermitianPart_conjTranspose_mul_le (M pBar) (M p) v₀) hMv_pos.le
        _ = ‖(M p).toEuclideanLin v₀‖ * ‖(M pBar).toEuclideanLin v₀‖ ^ 2 := by ring
    exact h1.trans h2
  have hv₀_norm_eq : ‖(M p).toEuclideanLin v₀‖ = minSingularValue (M p) * ‖v₀‖ := by
    have hsq : ‖(M p).toEuclideanLin v₀‖ ^ 2 = (minSingularValue (M p) * ‖v₀‖) ^ 2 := by
      have hv_pos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀)
      rw [mul_pow, ← hv₀_eq]
      dsimp only
      rw [div_mul_cancel₀ _ hv_pos.ne',
        toEuclideanLin_conjTranspose_mul_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; norm_cast
    exact (sq_eq_sq₀ (norm_nonneg _)
      (mul_nonneg (minSingularValue_nonneg _) (norm_nonneg _))).mp hsq
  by_cases hbeta_neg : nnscmBeta M p pBar ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hbeta_neg hσbar_pos.le).trans (minSingularValue_nonneg _)
  · push Not at hbeta_neg
    have hstep1 : nnscmBeta M p pBar * minSingularValue (M pBar) * ‖v₀‖ ≤
        nnscmBeta M p pBar * ‖(M pBar).toEuclideanLin v₀‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (minSingularValue_mul_norm_le (M pBar) v₀) hbeta_neg.le
    have hstep2 : nnscmBeta M p pBar * ‖(M pBar).toEuclideanLin v₀‖ ≤
        minSingularValue (M p) * ‖v₀‖ := by
      rw [← hv₀_norm_eq]
      exact (le_div_iff₀ hMv_pos).mp hbeta_le
    exact le_of_mul_le_mul_right (hstep1.trans hstep2) (norm_pos_iff.mpr hv₀)

/-- NNSCM affine expansion coefficient `\eqref{eq:nnscm-beta-affine}`:
$z_j(v, \overline{P}) = \frac{v^* (M(\overline{P})^* M_j)^{\mathrm{H}} v}
{\|M(\overline{P}) v\|_2^2}$. -/
def nnscmAffineCoeff (M : P → Matrix ι ι ℂ) (M_aff : σ → Matrix ι ι ℂ)
    (j : σ) (pBar : P) (v : EuclideanSpace ℂ ι) : ℝ :=
  (⟪v, (hermitianPart ((M pBar)ᴴ * M_aff j)).toEuclideanLin v⟫_ℂ).re /
    ‖(M pBar).toEuclideanLin v‖ ^ 2

theorem nnscmAffineCoeff_def (M : P → Matrix ι ι ℂ) (M_aff : σ → Matrix ι ι ℂ)
    (j : σ) (pBar : P) (v : EuclideanSpace ℂ ι) :
    nnscmAffineCoeff M M_aff j pBar v =
      (⟪v, (hermitianPart ((M pBar)ᴴ * M_aff j)).toEuclideanLin v⟫_ℂ).re /
        ‖(M pBar).toEuclideanLin v‖ ^ 2 := by rfl

/-- NNSCM linear objective `\eqref{eq:nnscm-beta-affine}`:
$\mathcal{J}_{\mathrm{NN}}(P, z) = \sum_{j=1}^{Q_M} \theta_j^M(P) z_j$. -/
def nnscmObjective [Fintype σ] (θ : σ → P → ℝ) (p : P) (z : σ → ℝ) : ℝ :=
  ∑ j : σ, θ j p * z j

theorem nnscmObjective_def [Fintype σ] (θ : σ → P → ℝ) (p : P) (z : σ → ℝ) :
    nnscmObjective θ p z = ∑ j : σ, θ j p * z j := by rfl

/-- **Affine decomposition of `nnscmRayleigh` (`\eqref{eq:nnscm-beta-affine}`)**:
when $M(p) = \sum_j \theta_j(p) M_j$, `nnscmRayleigh M p pBar v = nnscmObjective θ p (z(v, pBar))`.
-/
theorem nnscmRayleigh_eq_nnscmObjective [Fintype σ] (θ : σ → P → ℝ) (M : P → Matrix ι ι ℂ)
    (M_aff : σ → Matrix ι ι ℂ) (hM_aff : ∀ p, M p = LTI.affineParametricMatrix θ M_aff p)
    (p pBar : P) (v : EuclideanSpace ℂ ι) :
    nnscmRayleigh M p pBar v =
      nnscmObjective θ p (fun j ↦ nnscmAffineCoeff M M_aff j pBar v) := by
  rw [nnscmRayleigh_def, nnscmObjective_def]
  have hmat : (M pBar)ᴴ * M p = ∑ j : σ, θ j p • ((M pBar)ᴴ * M_aff j) := by
    rw [hM_aff p, LTI.affineParametricMatrix_eq_sum_real_smul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_smul]
  have hherm : hermitianPart ((M pBar)ᴴ * M p) =
      ∑ j : σ, θ j p • hermitianPart ((M pBar)ᴴ * M_aff j) := by
    rw [hmat, hermitianPart_def, Matrix.conjTranspose_sum]
    have h1 : (∑ j : σ, θ j p • ((M pBar)ᴴ * M_aff j)) +
        ∑ j : σ, (θ j p • ((M pBar)ᴴ * M_aff j))ᴴ =
        ∑ j : σ, (θ j p • ((M pBar)ᴴ * M_aff j) + (θ j p • ((M pBar)ᴴ * M_aff j))ᴴ) :=
      Finset.sum_add_distrib.symm
    rw [h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hermitianPart_def, hermitianPart_smul_real]
  have hherm_c : hermitianPart ((M pBar)ᴴ * M p) =
      ∑ j : σ, (θ j p : ℂ) • hermitianPart ((M pBar)ᴴ * M_aff j) := by
    rw [hherm]; ext a b; simp
  have hlin : (hermitianPart ((M pBar)ᴴ * M p)).toEuclideanLin v =
      ∑ j : σ, (θ j p : ℂ) • (hermitianPart ((M pBar)ᴴ * M_aff j)).toEuclideanLin v := by
    rw [hherm_c, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply]
  rw [hlin, inner_sum, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right, Complex.re_ofReal_mul, nnscmAffineCoeff_def, mul_div_assoc]

/-- **NNSCM box bound (`contents.tex` lines 417–421)**:
$|z_j(v, \overline{P})| \le \frac{\sigma_{\max}(M_j)}{\sigma_{\min}(M(\overline{P}))}$. -/
theorem abs_nnscmAffineCoeff_le [Nonempty ι] (M : P → Matrix ι ι ℂ) (M_aff : σ → Matrix ι ι ℂ)
    (j : σ) {pBar : P} (hpBar : IsUnit (M pBar)) {v : EuclideanSpace ℂ ι} (hv : v ≠ 0) :
    |nnscmAffineCoeff M M_aff j pBar v| ≤
      maxSingularValue (M_aff j) / minSingularValue (M pBar) := by
  let M' : Bool → Matrix ι ι ℂ := fun b ↦ if b then M pBar else M_aff j
  simpa [M', nnscmAffineCoeff_def, nnscmRayleigh_def] using
    abs_nnscmRayleigh_le M' false (pBar := true) (by simpa [M'] using hpBar) hv

/-- NNSCM upper bound `\eqref{eq:nnscm-beta-ub}`:
$\beta^{\mathrm{UB}}(P, \overline{P}, \mathcal{C}_k(\overline{P})) =
\inf_{P_\ell \in \mathcal{C}_k(\overline{P})}
\mathcal{J}_{\mathrm{NN}}(P, z(v(P_\ell, \overline{P}), \overline{P}))$. -/
def nnscmBetaUB [Fintype σ] (θ : σ → P → ℝ) (M : P → Matrix ι ι ℂ) (M_aff : σ → Matrix ι ι ℂ)
    (pBar : P) (C_sub : Set P) (v_pair : P → P → EuclideanSpace ℂ ι) (p : P) : ℝ :=
  sInf ((fun p_l : P ↦
    nnscmObjective θ p (fun j ↦ nnscmAffineCoeff M M_aff j pBar (v_pair p_l pBar))) '' C_sub)

/-- **NNSCM upper-bound guarantee (`\eqref{eq:nnscm-beta-ub}`)**:
$\beta(P, \overline{P}) \le \beta^{\mathrm{UB}}(P, \overline{P}, \mathcal{C}_k(\overline{P}))$. -/
theorem nnscmBeta_le_nnscmBetaUB [Fintype σ] [Nonempty ι] (θ : σ → P → ℝ) (M : P → Matrix ι ι ℂ)
    (M_aff : σ → Matrix ι ι ℂ) (hM_aff : ∀ p, M p = LTI.affineParametricMatrix θ M_aff p)
    {pBar : P} (hpBar : IsUnit (M pBar)) {C_sub : Set P} (hC : C_sub.Nonempty)
    {v_pair : P → P → EuclideanSpace ℂ ι} (hv : ∀ p_l ∈ C_sub, v_pair p_l pBar ≠ 0) (p : P) :
    nnscmBeta M p pBar ≤ nnscmBetaUB θ M M_aff pBar C_sub v_pair p := by
  rw [nnscmBetaUB]
  refine le_csInf (hC.image _) ?_
  rintro _ ⟨p_l, hp_l, rfl⟩
  dsimp only
  rw [← nnscmRayleigh_eq_nnscmObjective θ M M_aff hM_aff]
  exact csInf_le (bddBelow_image_nnscmRayleigh M p hpBar) ⟨v_pair p_l pBar, hv p_l hp_l, rfl⟩

/-- Relaxed LP feasible set `\eqref{eq:nnscm-beta-lb}` for NNSCM at anchor `pBar`. -/
def nnscmFeasibleSet [Fintype σ] (θ : σ → P → ℝ) (M : P → Matrix ι ι ℂ)
    (M_aff : σ → Matrix ι ι ℂ) (pBar : P) (N_sub : Set P) : Set (σ → ℝ) :=
  { z : σ → ℝ |
    (∀ j : σ, |z j| ≤ maxSingularValue (M_aff j) / minSingularValue (M pBar)) ∧
    (∀ p_l ∈ N_sub, nnscmBeta M p_l pBar ≤ nnscmObjective θ p_l z) }

/-- Every nonzero vector `v` induces a feasible vector `fun j ↦ nnscmAffineCoeff M M_aff j pBar v`
in `nnscmFeasibleSet`. -/
theorem nnscmAffineCoeff_mem_nnscmFeasibleSet [Fintype σ] [Nonempty ι]
    (θ : σ → P → ℝ) (M : P → Matrix ι ι ℂ) (M_aff : σ → Matrix ι ι ℂ)
    (hM_aff : ∀ p, M p = LTI.affineParametricMatrix θ M_aff p)
    {pBar : P} (hpBar : IsUnit (M pBar)) (N_sub : Set P)
    {v : EuclideanSpace ℂ ι} (hv : v ≠ 0) :
    (fun j ↦ nnscmAffineCoeff M M_aff j pBar v) ∈
      nnscmFeasibleSet θ M M_aff pBar N_sub := by
  refine ⟨fun j ↦ abs_nnscmAffineCoeff_le M M_aff j hpBar hv, fun p_l _ ↦ ?_⟩
  rw [← nnscmRayleigh_eq_nnscmObjective θ M M_aff hM_aff]
  exact csInf_le (bddBelow_image_nnscmRayleigh M p_l hpBar) ⟨v, hv, rfl⟩

/-- NNSCM relaxed LP lower bound `\eqref{eq:nnscm-beta-lb}`:
$\beta^{\mathrm{LB}}(P, \overline{P}, \mathcal{C}_k(\overline{P})) =
\inf \{ \mathcal{J}_{\mathrm{NN}}(P, z) \mid z \in Z_{\mathrm{NN}} \}$. -/
def nnscmBetaLB [Fintype σ] (θ : σ → P → ℝ) (M : P → Matrix ι ι ℂ)
    (M_aff : σ → Matrix ι ι ℂ) (pBar : P) (N_sub : Set P) (p : P) : ℝ :=
  sInf ((fun z ↦ nnscmObjective θ p z) '' nnscmFeasibleSet θ M M_aff pBar N_sub)

private lemma bddBelow_image_nnscmObjective [Fintype σ]
    (θ : σ → P → ℝ) (M : P → Matrix ι ι ℂ) (M_aff : σ → Matrix ι ι ℂ)
    (pBar : P) (N_sub : Set P) (p : P) :
    BddBelow ((fun z ↦ nnscmObjective θ p z) '' nnscmFeasibleSet θ M M_aff pBar N_sub) := by
  refine ⟨-(∑ j : σ, |θ j p| * (maxSingularValue (M_aff j) / minSingularValue (M pBar))), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [neg_le]
  calc
    -(nnscmObjective θ p z) ≤ |nnscmObjective θ p z| := neg_le_abs _
    _ ≤ ∑ j : σ, |θ j p * z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : σ, |θ j p| * (maxSingularValue (M_aff j) / minSingularValue (M pBar)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hz.1 j) (abs_nonneg _)

/-- **NNSCM lower-bound guarantee (`\eqref{eq:nnscm-beta-lb}`)**:
$\beta^{\mathrm{LB}}(P, \overline{P}, \mathcal{C}_k(\overline{P})) \le \beta(P, \overline{P})$. -/
theorem nnscmBetaLB_le_nnscmBeta [Fintype σ] [Nonempty ι] (θ : σ → P → ℝ) (M : P → Matrix ι ι ℂ)
    (M_aff : σ → Matrix ι ι ℂ) (hM_aff : ∀ p, M p = LTI.affineParametricMatrix θ M_aff p)
    {pBar : P} (hpBar : IsUnit (M pBar)) (N_sub : Set P) (p : P) :
    nnscmBetaLB θ M M_aff pBar N_sub p ≤ nnscmBeta M p pBar := by
  rw [nnscmBetaLB, nnscmBeta_def]
  refine le_csInf ?_ ?_
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    let e₀ : EuclideanSpace ℂ ι := EuclideanSpace.single i₀ 1
    have he₀ : e₀ ≠ 0 := by
      intro h0; have := congrFun (congrArg WithLp.ofLp h0) i₀; simp [e₀] at this
    exact ⟨_, ⟨e₀, he₀, rfl⟩⟩
  · rintro _ ⟨v, hv, rfl⟩
    rw [nnscmRayleigh_eq_nnscmObjective θ M M_aff hM_aff]
    exact csInf_le (bddBelow_image_nnscmObjective θ M M_aff pBar N_sub p)
      ⟨_, nnscmAffineCoeff_mem_nnscmFeasibleSet θ M M_aff hM_aff hpBar N_sub hv, rfl⟩

/-- Monotonicity of `nnscmBetaLB` under subsample enrichment `N₁ ⊆ N₂`. -/
theorem nnscmBetaLB_mono [Fintype σ] [Nonempty ι] (θ : σ → P → ℝ) (M : P → Matrix ι ι ℂ)
    (M_aff : σ → Matrix ι ι ℂ) (hM_aff : ∀ p, M p = LTI.affineParametricMatrix θ M_aff p)
    {pBar : P} (hpBar : IsUnit (M pBar)) {N₁ N₂ : Set P} (hsub : N₁ ⊆ N₂) (p : P) :
    nnscmBetaLB θ M M_aff pBar N₁ p ≤ nnscmBetaLB θ M M_aff pBar N₂ p := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e₀ : EuclideanSpace ℂ ι := EuclideanSpace.single i₀ 1
  have he₀ : e₀ ≠ 0 := by
    intro h0; have := congrFun (congrArg WithLp.ofLp h0) i₀; simp [e₀] at this
  have hne :
      ((fun z ↦ nnscmObjective θ p z) '' nnscmFeasibleSet θ M M_aff pBar N₂).Nonempty :=
    ⟨_, ⟨_, nnscmAffineCoeff_mem_nnscmFeasibleSet θ M M_aff hM_aff hpBar N₂ he₀, rfl⟩⟩
  refine csInf_le_csInf (bddBelow_image_nnscmObjective θ M M_aff pBar N₁ p) hne ?_
  refine Set.image_mono fun z hz ↦ ⟨hz.1, fun p_l hp_l ↦ hz.2 p_l (hsub hp_l)⟩

/-- NNSCM relative gap (`contents.tex` line 426):
$\epsilon_\beta(P, \overline{P}, \mathcal{C}_k(\overline{P})) =
\frac{\beta^{\mathrm{UB}}(P, \overline{P}, \mathcal{C}_k(\overline{P})) -
\beta^{\mathrm{LB}}(P, \overline{P}, \mathcal{C}_k(\overline{P}))}
{\beta^{\mathrm{UB}}(P, \overline{P}, \mathcal{C}_k(\overline{P}))}$. -/
def nnscmRelativeGap [Fintype σ] (θ : σ → P → ℝ) (M : P → Matrix ι ι ℂ)
    (M_aff : σ → Matrix ι ι ℂ) (pBar : P) (C_sub N_sub : Set P)
    (v_pair : P → P → EuclideanSpace ℂ ι) (p : P) : ℝ :=
  (nnscmBetaUB θ M M_aff pBar C_sub v_pair p - nnscmBetaLB θ M M_aff pBar N_sub p) /
    nnscmBetaUB θ M M_aff pBar C_sub v_pair p

/-- Multi-anchor NNSCM global lower bound `\eqref{eq:nnscm-sigma-lb}`:
$\sigma_{\min}^{\mathrm{LB}}(P, \mathcal{C}_k) =
\max_{\overline{P}_\ell \in \mathcal{C}_k}
\beta^{\mathrm{LB}}(P, \overline{P}_\ell, \mathcal{C}_k(\overline{P}_\ell)) \,
\sigma_{\min}(M(\overline{P}_\ell))$. -/
def nnscmSigmaMinLB [Fintype σ] (θ : σ → P → ℝ) (M : P → Matrix ι ι ℂ)
    (M_aff : σ → Matrix ι ι ℂ) (C : Finset P) (hC : C.Nonempty)
    (N_sub : P → P → Set P) (p : P) : ℝ :=
  C.sup' hC fun pBar ↦ nnscmBetaLB θ M M_aff pBar (N_sub pBar p) p * minSingularValue (M pBar)

/-- **Multi-anchor NNSCM stability lower-bound theorem (`\eqref{eq:nnscm-sigma-lb}`)**:
if every anchor $\overline{P}_\ell \in \mathcal{C}_k$ has invertible $M(\overline{P}_\ell)$, then
$\sigma_{\min}^{\mathrm{LB}}(P, \mathcal{C}_k) \le \sigma_{\min}(M(P))$. -/
theorem nnscmSigmaMinLB_le_minSingularValue [Fintype σ] [Nonempty ι] (θ : σ → P → ℝ)
    (M : P → Matrix ι ι ℂ) (M_aff : σ → Matrix ι ι ℂ)
    (hM_aff : ∀ p, M p = LTI.affineParametricMatrix θ M_aff p)
    {C : Finset P} (hC : C.Nonempty) (hC_unit : ∀ pBar ∈ C, IsUnit (M pBar))
    (N_sub : P → P → Set P) (p : P) :
    nnscmSigmaMinLB θ M M_aff C hC N_sub p ≤ minSingularValue (M p) := by
  rw [nnscmSigmaMinLB, Finset.sup'_le_iff]
  intro pBar hpBar
  have hunit := hC_unit pBar hpBar
  have hbeta := nnscmBetaLB_le_nnscmBeta θ M M_aff hM_aff hunit (N_sub pBar p) p
  calc
    nnscmBetaLB θ M M_aff pBar (N_sub pBar p) p * minSingularValue (M pBar)
      ≤ nnscmBeta M p pBar * minSingularValue (M pBar) :=
        mul_le_mul_of_nonneg_right hbeta (minSingularValue_nonneg _)
    _ ≤ minSingularValue (M p) :=
        nnscmBeta_mul_minSingularValue_le M p hunit

/-- **End-to-end RBM error certification via NNSCM**: whenever the NNSCM stability surrogate
$\sigma_{\min}^{\mathrm{LB}}(p, \mathcal{C}_k) > 0$, `RBM.surrogateErrorEstimator` certifies
the true reduced-basis error `‖RBM.romError (M p) (b p) Φ wTilde‖`. -/
theorem norm_romError_le_surrogateErrorEstimator_of_nnscm [Fintype σ] [Nonempty ι] {ρ : Type*}
    [Fintype ρ] [DecidableEq ρ] (θ : σ → P → ℝ) (M : P → Matrix ι ι ℂ)
    (M_aff : σ → Matrix ι ι ℂ) (hM_aff : ∀ p, M p = LTI.affineParametricMatrix θ M_aff p)
    {C : Finset P} (hC : C.Nonempty) (hC_unit : ∀ pBar ∈ C, IsUnit (M pBar))
    (N_sub : P → P → Set P) {p : P}
    (hpos : 0 < nnscmSigmaMinLB θ M M_aff C hC N_sub p)
    (b : P → EuclideanSpace ℂ ι) (Φ : Matrix ι ρ ℂ) (wTilde : EuclideanSpace ℂ ρ) :
    ‖RBM.romError (M p) (b p) Φ wTilde‖ ≤
      RBM.surrogateErrorEstimator
        (nnscmSigmaMinLB θ M M_aff C hC N_sub p) (M p) (b p) Φ wTilde := by
  have hchain := RBM.norm_romError_le_surrogateErrorEstimator hpos
    (nnscmSigmaMinLB_le_minSingularValue θ M M_aff hM_aff hC hC_unit N_sub p)
    (b p) Φ wTilde
  exact hchain.2.1.trans hchain.2.2

/-! #### Algorithm 1 (`\label{alg:nnscm}`, Appendix A): Greedy Enrichment State & Soundness -/

/-- State of Algorithm 1 (`\label{alg:nnscm}`, `appendix.tex`): anchor set $\mathcal{C}_k$ and
per-anchor subsample sets $\mathcal{C}_j(\overline{P})$. -/
@[ext] structure GreedyState (P : Type*) where
  /-- Current finite anchor set $\mathcal{C}_k \subseteq \widetilde{\Pi}$. -/
  anchors : Finset P
  /-- Per-anchor subsample sets $\mathcal{C}_j(\overline{P}) \subseteq \widetilde{\Pi}$. -/
  subsamples : P → Finset P

/-- Validity invariant of Algorithm 1: $\mathcal{C}_k$ is nonempty, every
anchor $\overline{P} \in \mathcal{C}_k$ has invertible $M(\overline{P})$, and
$\overline{P} \in \mathcal{C}_j(\overline{P}) \subseteq \widetilde{\Pi}$. -/
def IsValidGreedyState (M : P → Matrix ι ι ℂ) (Pi_grid : Finset P)
    (st : GreedyState P) : Prop :=
  st.anchors.Nonempty ∧
    st.anchors ⊆ Pi_grid ∧
    ∀ pBar ∈ st.anchors,
      IsUnit (M pBar) ∧ pBar ∈ st.subsamples pBar ∧ st.subsamples pBar ⊆ Pi_grid

/-- Inner enrichment step of Algorithm 1 (lines 30–36 of `appendix.tex`): enrich the subsample set
$\mathcal{C}_j(\overline{P}_k)$ with `p₁ ∈ Pi_grid` (and optionally `p₂ ∈ Pi_grid`). -/
def innerEnrichStep [DecidableEq P] (st : GreedyState P) (pBar p₁ : P) (p₂_opt : Option P) :
    GreedyState P where
  anchors := st.anchors
  subsamples q :=
    if q = pBar then
      match p₂_opt with
      | none => insert p₁ (st.subsamples pBar)
      | some p₂ => insert p₂ (insert p₁ (st.subsamples pBar))
    else st.subsamples q

/-- Outer enrichment step of Algorithm 1 (lines 17–20 of `appendix.tex`): insert new anchor
$\overline{P}_k \in \widetilde{\Pi}$ with initial subsample set $\{\overline{P}_k\}$. -/
def outerEnrichStep [DecidableEq P] (st : GreedyState P) (pBar_new : P) : GreedyState P where
  anchors := insert pBar_new st.anchors
  subsamples q := if q = pBar_new then {pBar_new} else st.subsamples q

/-- Inner enrichment preserves `IsValidGreedyState`. -/
theorem IsValidGreedyState.innerEnrichStep [DecidableEq P]
    {M : P → Matrix ι ι ℂ} {Pi_grid : Finset P} {st : GreedyState P}
    (hst : IsValidGreedyState M Pi_grid st) {pBar p₁ : P} (hp₁ : p₁ ∈ Pi_grid)
    {p₂_opt : Option P} (hp₂ : ∀ p₂, p₂_opt = some p₂ → p₂ ∈ Pi_grid) :
    IsValidGreedyState M Pi_grid (NNSCM.innerEnrichStep st pBar p₁ p₂_opt) := by
  unfold IsValidGreedyState at hst ⊢
  unfold NNSCM.innerEnrichStep
  refine ⟨hst.1, hst.2.1, fun q hq ↦ ?_⟩
  obtain ⟨hunit, hmem, hsub⟩ := hst.2.2 q hq
  dsimp only
  split_ifs with hq_eq
  · subst hq_eq
    cases hopt : p₂_opt with
    | none =>
        refine ⟨hunit, Finset.mem_insert_of_mem hmem, Finset.insert_subset hp₁ hsub⟩
    | some p₂ =>
        refine ⟨hunit, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem),
          Finset.insert_subset (hp₂ p₂ hopt) (Finset.insert_subset hp₁ hsub)⟩
  · exact ⟨hunit, hmem, hsub⟩

/-- Outer enrichment with an invertible grid point `pBar_new ∈ Pi_grid` preserves
`IsValidGreedyState`. -/
theorem IsValidGreedyState.outerEnrichStep [DecidableEq P]
    {M : P → Matrix ι ι ℂ} {Pi_grid : Finset P} {st : GreedyState P}
    (hst : IsValidGreedyState M Pi_grid st) {pBar_new : P}
    (hp_grid : pBar_new ∈ Pi_grid) (hp_unit : IsUnit (M pBar_new)) :
    IsValidGreedyState M Pi_grid (NNSCM.outerEnrichStep st pBar_new) := by
  unfold IsValidGreedyState at hst ⊢
  unfold NNSCM.outerEnrichStep
  refine ⟨⟨pBar_new, Finset.mem_insert_self _ _⟩, Finset.insert_subset hp_grid hst.2.1, ?_⟩
  intro q hq
  dsimp only
  split_ifs with hq_eq
  · subst hq_eq
    exact ⟨hp_unit, Finset.mem_singleton_self _, Finset.singleton_subset_iff.mpr hp_grid⟩
  · exact hst.2.2 q (Finset.mem_of_mem_insert_of_ne hq hq_eq)

/-- **Algorithm 1 soundness invariant**: at every valid state of Algorithm 1,
the multi-anchor lower bound $\sigma_{\min}^{\mathrm{LB}}(P, \mathcal{C}_k)$ satisfies
$\sigma_{\min}^{\mathrm{LB}}(P, \mathcal{C}_k) \le \sigma_{\min}(M(P))$ for all $P$. -/
theorem IsValidGreedyState.nnscmSigmaMinLB_le_minSingularValue [Fintype σ] [Nonempty ι]
    (θ : σ → P → ℝ) (M : P → Matrix ι ι ℂ) (M_aff : σ → Matrix ι ι ℂ)
    (hM_aff : ∀ p, M p = LTI.affineParametricMatrix θ M_aff p)
    {Pi_grid : Finset P} {st : GreedyState P} (hst : IsValidGreedyState M Pi_grid st)
    (N_select : P → P → Set P) (p : P) :
    nnscmSigmaMinLB θ M M_aff st.anchors
      (by unfold IsValidGreedyState at hst; exact hst.1) N_select p ≤
      minSingularValue (M p) := by
  unfold IsValidGreedyState at hst
  exact NNSCM.nnscmSigmaMinLB_le_minSingularValue θ M M_aff hM_aff hst.1
    (fun pBar hpBar ↦ (hst.2.2 pBar hpBar).1) N_select p

end NaturalNormCore

/-! ### 4. Frequency-Subdomain Partitioning (Section 4.1.2, `\eqref{eq:omega-discretization}`) -/

section FrequencySubdomains
variable {ι σ : Type*} [Fintype ι] [DecidableEq ι]

/-- Frequency-subdomain slice $\widetilde{\mathcal{P}}_j = [\overline{\omega}_{j-1},
\overline{\omega}_j) \times \mathcal{P}$ (`\eqref{eq:omega-discretization}`, Section 4.1.2). -/
def freqSubdomain {P : Type*} {M_sub : ℕ} (ωBar : Fin (M_sub + 1) → ℝ) (Pset : Set P)
    (j : Fin M_sub) : Set (ℝ × P) :=
  Set.Ico (ωBar j.castSucc) (ωBar j.succ) ×ˢ Pset

/-- Exact partition cover of $[\overline{\omega}_0, \overline{\omega}_M) \times \mathcal{P}$ by
the $M$ frequency subdomains `\eqref{eq:omega-discretization}`. -/
theorem iUnion_freqSubdomain_eq {P : Type*} {M_sub : ℕ} {ωBar : Fin (M_sub + 1) → ℝ}
    (hmono : Monotone ωBar) (Pset : Set P) :
    (⋃ j : Fin M_sub, freqSubdomain ωBar Pset j) =
      Set.Ico (ωBar 0) (ωBar (Fin.last M_sub)) ×ˢ Pset := by
  ext ⟨ω, p⟩
  simp only [freqSubdomain, Set.mem_iUnion, Set.mem_prod, Set.mem_Ico]
  constructor
  · rintro ⟨j, ⟨hlo, hhi⟩, hp⟩
    refine ⟨⟨(hmono (Fin.zero_le _)).trans hlo, hhi.trans_le (hmono (Fin.le_last _))⟩, hp⟩
  · rintro ⟨⟨hlo, hhi⟩, hp⟩
    revert ωBar
    induction M_sub with
    | zero =>
        intro ωBar _ hlo hhi
        exfalso; exact not_lt_of_ge hlo hhi
    | succ k ih =>
        intro ωBar hmono hlo hhi
        by_cases hsplit : ω < ωBar (Fin.last k).castSucc
        · obtain ⟨j, hj, _⟩ := ih (fun a b hab ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hab))
            hlo hsplit
          exact ⟨j.castSucc, hj, hp⟩
        · push Not at hsplit
          exact ⟨Fin.last k, ⟨hsplit, hhi⟩, hp⟩

/-- Subdomain-dispatched NNSCM lower bound across $M$ frequency subdomains (Section 4.1.2). -/
noncomputable def subdomainSigmaMinLB [Fintype σ] {P : Type*} {M_sub : ℕ}
    (θ : σ → (ℝ × P) → ℝ) (M : (ℝ × P) → Matrix ι ι ℂ) (M_aff : σ → Matrix ι ι ℂ)
    (C_sub : Fin M_sub → Finset (ℝ × P)) (hC_sub : ∀ j, (C_sub j).Nonempty)
    (N_sub : Fin M_sub → (ℝ × P) → (ℝ × P) → Set (ℝ × P))
    (j : Fin M_sub) (qp : ℝ × P) : ℝ :=
  nnscmSigmaMinLB θ M M_aff (C_sub j) (hC_sub j) (N_sub j) qp

/-- **Subdomain-wise NNSCM lower-bound theorem (Section 4.1.2)**: on every subdomain $j$,
the locally trained NNSCM lower bound certifies $\sigma_{\min}(M(\omega, p))$. -/
theorem subdomainSigmaMinLB_le_minSingularValue [Fintype σ] [Nonempty ι] {P : Type*} {M_sub : ℕ}
    (θ : σ → (ℝ × P) → ℝ) (M : (ℝ × P) → Matrix ι ι ℂ) (M_aff : σ → Matrix ι ι ℂ)
    (hM_aff : ∀ qp, M qp = LTI.affineParametricMatrix θ M_aff qp)
    (C_sub : Fin M_sub → Finset (ℝ × P)) (hC_sub : ∀ j, (C_sub j).Nonempty)
    (hC_unit : ∀ j, ∀ pBar ∈ C_sub j, IsUnit (M pBar))
    (N_sub : Fin M_sub → (ℝ × P) → (ℝ × P) → Set (ℝ × P))
    (j : Fin M_sub) (qp : ℝ × P) :
    subdomainSigmaMinLB θ M M_aff C_sub hC_sub N_sub j qp ≤ minSingularValue (M qp) :=
  nnscmSigmaMinLB_le_minSingularValue θ M M_aff hM_aff (hC_sub j) (hC_unit j) (N_sub j) qp

end FrequencySubdomains

end NNSCM

/-! ### 5. Real-Valued POD Dimension Bound $r \le 2 r_0$ (Section 4.1.3) -/

namespace RBM

section RealPodBasis
variable {ι ρ κ μ ν : Type*}

/-- Real-and-imaginary horizontal concatenation
$\widetilde{\Phi} = [\mathrm{Re}(\Phi_c) \;\; \mathrm{Im}(\Phi_c)] \in \mathbb{R}^{n \times 2 r_0}$
constructed from a complex reduced-basis matrix $\Phi_c \in \mathbb{C}^{n \times r_0}$
(Section 4.1.3, `contents.tex` line 467). -/
def realImagConcat (Φ_c : Matrix ι ρ ℂ) : Matrix ι (ρ ⊕ ρ) ℝ :=
  Matrix.of fun i : ι ↦ Sum.elim (fun k ↦ (Φ_c i k).re) (fun k ↦ (Φ_c i k).im)

theorem realImagConcat_def (Φ_c : Matrix ι ρ ℂ) :
    realImagConcat Φ_c =
      Matrix.of fun i : ι ↦ Sum.elim (fun k ↦ (Φ_c i k).re) (fun k ↦ (Φ_c i k).im) := by rfl

@[simp, grind =] theorem realImagConcat_apply_inl (Φ_c : Matrix ι ρ ℂ) (i : ι) (k : ρ) :
    realImagConcat Φ_c i (Sum.inl k) = (Φ_c i k).re := by rfl

@[simp, grind =] theorem realImagConcat_apply_inr (Φ_c : Matrix ι ρ ℂ) (i : ι) (k : ρ) :
    realImagConcat Φ_c i (Sum.inr k) = (Φ_c i k).im := by rfl

/-- **Real POD rank bound $r \le 2 r_0$ (Section 4.1.3)**: the real matrix
$[\mathrm{Re}(\Phi_c) \;\; \mathrm{Im}(\Phi_c)] \in \mathbb{R}^{n \times 2 r_0}$ has rank at
most $2 r_0$. -/
theorem rank_realImagConcat_le [Fintype ρ] (Φ_c : Matrix ι ρ ℂ) :
    (realImagConcat Φ_c).rank ≤ 2 * Fintype.card ρ := by
  have hle := (realImagConcat Φ_c).rank_le_card_width
  simpa [Fintype.card_sum, two_mul] using hle

/-- Real part of any complex reduced-basis combination $\Phi_c w$ lies in the column space of
`realImagConcat Φ_c`. -/
theorem re_mulVec_mem_range_realImagConcat [Fintype ρ] (Φ_c : Matrix ι ρ ℂ) (w : ρ → ℂ) :
    (fun i : ι ↦ (Φ_c *ᵥ w) i |>.re) ∈ LinearMap.range (realImagConcat Φ_c).mulVecLin := by
  refine ⟨Sum.elim (fun k ↦ (w k).re) (fun k ↦ -(w k).im), ?_⟩
  ext i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, realImagConcat_apply_inl, realImagConcat_apply_inr,
    Complex.re_sum, Complex.mul_re]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Imaginary part of any complex reduced-basis combination $\Phi_c w$ lies in the column space of
`realImagConcat Φ_c`. -/
theorem im_mulVec_mem_range_realImagConcat [Fintype ρ] (Φ_c : Matrix ι ρ ℂ) (w : ρ → ℂ) :
    (fun i : ι ↦ (Φ_c *ᵥ w) i |>.im) ∈ LinearMap.range (realImagConcat Φ_c).mulVecLin := by
  refine ⟨Sum.elim (fun k ↦ (w k).im) (fun k ↦ (w k).re), ?_⟩
  ext i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, realImagConcat_apply_inl, realImagConcat_apply_inr,
    Complex.im_sum, Complex.mul_im]
  rw [← Finset.sum_add_distrib]

/-- **Real-valued reduced LTI system theorem (Section 4.1.3)**: when $(A, B, C)$ are real matrices
and $\Phi \in \mathbb{R}^{n \times r}$ is a real reduced basis, the Galerkin-projected matrices
$\widetilde{A}, \widetilde{B}, \widetilde{C}$ equal the complex embeddings of the real matrices
$\Phi^{\mathsf{T}} A \Phi$, $\Phi^{\mathsf{T}} B$, and $C \Phi$. -/
theorem galerkinProj_real_eq_complex_map [Fintype ι]
    (Φ : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (B : Matrix ι μ ℝ) (C : Matrix ν ι ℝ) :
    galerkinProjA (Φ.map Complex.ofReal) (A.map Complex.ofReal) =
        (Φᵀ * A * Φ).map Complex.ofReal ∧
      galerkinProjB (Φ.map Complex.ofReal) (B.map Complex.ofReal) =
        (Φᵀ * B).map Complex.ofReal ∧
      galerkinProjC (Φ.map Complex.ofReal) (C.map Complex.ofReal) =
        (C * Φ).map Complex.ofReal := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp [galerkinProjA_apply, Matrix.mul_apply, Complex.conj_ofReal]
  · ext i j
    simp [galerkinProjB_apply, Matrix.mul_apply, Complex.conj_ofReal]
  · ext i j
    simp [galerkinProjC_apply, Matrix.mul_apply]

end RealPodBasis

end RBM

/-! ### 6. Coupled Non-Vacuous `Fin 2` SCM & NNSCM Witness -/

section CoupledWitness

/-- **Coupled `Fin 2` SCM and NNSCM witness**: for the 2-term real-affine parameter-dependent
family $M(p) = \theta_0(p) I_2 + \theta_1(p) J$ with $\theta_0(p) = 1 + p_0 > 0$,
$\theta_1(p) = p_1$, and $J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ ($J^{\mathsf{H}} = 0$,
$J^* J = I_2$), $\sigma_{\min}(M(p)) = \sqrt{(1 + p_0)^2 + p_1^2}$, the standard SCM lower bound at
$p = (1, 1)$ constrained by $\mathcal{N} = \{(0, 0), (1, 1)\}$ equals $\sqrt{5} > 0$, and the NNSCM
stability factor $\beta((1, 1), (0, 0)) = 2$ yields $\beta((1, 1), (0, 0)) \sigma_{\min}(M(0, 0))
= 2 \le \sqrt{5}$. -/
theorem coupled_fin2_scm_nnscm_witness :
    let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![-1, 0]]
    let M_aff : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![1, J]
    let θ : Fin 2 → (Fin 2 → ℝ) → ℝ := ![fun p ↦ 1 + p 0, fun p ↦ p 1]
    let p₀ : Fin 2 → ℝ := ![0, 0]
    let p₁ : Fin 2 → ℝ := ![1, 1]
    IsUnit (LTI.affineParametricMatrix θ M_aff p₀) ∧
      minSingularValue (LTI.affineParametricMatrix θ M_aff p₀) = 1 ∧
      minSingularValue (LTI.affineParametricMatrix θ M_aff p₁) = Real.sqrt 5 ∧
      0 < sigmaMinLB θ M_aff {p₀, p₁} p₁ ∧
      sigmaMinLB θ M_aff {p₀, p₁} p₁ ≤
        minSingularValue (LTI.affineParametricMatrix θ M_aff p₁) ∧
      NNSCM.nnscmBeta (LTI.affineParametricMatrix θ M_aff) p₁ p₀ = 2 ∧
      NNSCM.nnscmBeta (LTI.affineParametricMatrix θ M_aff) p₁ p₀ *
        minSingularValue (LTI.affineParametricMatrix θ M_aff p₀) ≤
        minSingularValue (LTI.affineParametricMatrix θ M_aff p₁) := by
  dsimp only
  let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![-1, 0]]
  let M_aff : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![1, J]
  let θ : Fin 2 → (Fin 2 → ℝ) → ℝ := ![fun p ↦ 1 + p 0, fun p ↦ p 1]
  let p₀ : Fin 2 → ℝ := ![0, 0]
  let p₁ : Fin 2 → ℝ := ![1, 1]
  have hM0 : LTI.affineParametricMatrix θ M_aff p₀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [LTI.affineParametricMatrix_apply, θ, M_aff, J, p₀]
  have hunit0 : IsUnit (LTI.affineParametricMatrix θ M_aff p₀) := hM0 ▸ isUnit_one
  have hmin0 : minSingularValue (LTI.affineParametricMatrix θ M_aff p₀) = 1 := by
    have hsq : (minSingularValue (LTI.affineParametricMatrix θ M_aff p₀)) ^ 2 = 1 := by
      rw [minSingularValue_sq_eq_sInf_norm_sq, hM0]
      let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
      have he₀ : e₀ ≠ 0 := by
        intro h0; have := congrFun (congrArg WithLp.ofLp h0) 0; simp [e₀] at this
      have h1 (v : EuclideanSpace ℂ (Fin 2)) (hv : v ≠ 0) :
          ‖(1 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin v‖ ^ 2 / ‖v‖ ^ 2 = 1 := by
        have hact : (1 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin v = v :=
          WithLp.ofLp_injective 2 (Matrix.one_mulVec v.ofLp)
        rw [hact, div_self (sq_pos_of_pos (norm_pos_iff.mpr hv)).ne']
      refine le_antisymm ?_ ?_
      · rw [← h1 e₀ he₀]; exact csInf_le ⟨0, by rintro _ ⟨v, _, rfl⟩; positivity⟩ ⟨e₀, he₀, rfl⟩
      · refine le_csInf ⟨_, ⟨e₀, he₀, rfl⟩⟩ ?_
        rintro _ ⟨v, hv, rfl⟩; exact (h1 v hv).ge
    have h1 : minSingularValue (LTI.affineParametricMatrix θ M_aff p₀) = Real.sqrt 1 :=
      (Real.sqrt_sq (minSingularValue_nonneg _)).symm.trans (by rw [hsq])
    simpa using h1
  have hM1_norm (v : EuclideanSpace ℂ (Fin 2)) :
      ‖(LTI.affineParametricMatrix θ M_aff p₁).toEuclideanLin v‖ ^ 2 = 5 * ‖v‖ ^ 2 := by
    have hact0 : ((LTI.affineParametricMatrix θ M_aff p₁).toEuclideanLin v).ofLp 0 =
        2 * v.ofLp 0 + v.ofLp 1 := by
      change ((LTI.affineParametricMatrix θ M_aff p₁) *ᵥ v.ofLp) 0 = 2 * v.ofLp 0 + v.ofLp 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, LTI.affineParametricMatrix_apply,
        θ, M_aff, J, p₁, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.of_apply]
      norm_num
    have hact1 : ((LTI.affineParametricMatrix θ M_aff p₁).toEuclideanLin v).ofLp 1 =
        -v.ofLp 0 + 2 * v.ofLp 1 := by
      change ((LTI.affineParametricMatrix θ M_aff p₁) *ᵥ v.ofLp) 1 = -v.ofLp 0 + 2 * v.ofLp 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, LTI.affineParametricMatrix_apply,
        θ, M_aff, J, p₁, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.of_apply]
      norm_num
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    change ‖((LTI.affineParametricMatrix θ M_aff p₁).toEuclideanLin v).ofLp 0‖ ^ 2 +
        ‖((LTI.affineParametricMatrix θ M_aff p₁).toEuclideanLin v).ofLp 1‖ ^ 2 =
      5 * (‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2)
    rw [hact0, hact1, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hmin1 : minSingularValue (LTI.affineParametricMatrix θ M_aff p₁) = Real.sqrt 5 := by
    have hsq : (minSingularValue (LTI.affineParametricMatrix θ M_aff p₁)) ^ 2 = 5 := by
      rw [minSingularValue_sq_eq_sInf_norm_sq]
      let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
      have he₀ : e₀ ≠ 0 := by
        intro h0; have := congrFun (congrArg WithLp.ofLp h0) 0; simp [e₀] at this
      have h5 (v : EuclideanSpace ℂ (Fin 2)) (hv : v ≠ 0) :
          ‖(LTI.affineParametricMatrix θ M_aff p₁).toEuclideanLin v‖ ^ 2 / ‖v‖ ^ 2 = 5 := by
        rw [hM1_norm v, mul_div_cancel_right₀ _ (sq_pos_of_pos (norm_pos_iff.mpr hv)).ne']
      refine le_antisymm ?_ ?_
      · rw [← h5 e₀ he₀]; exact csInf_le ⟨0, by rintro _ ⟨v, _, rfl⟩; positivity⟩ ⟨e₀, he₀, rfl⟩
      · refine le_csInf ⟨_, ⟨e₀, he₀, rfl⟩⟩ ?_
        rintro _ ⟨v, hv, rfl⟩; exact (h5 v hv).ge
    exact (Real.sqrt_sq (minSingularValue_nonneg _)).symm.trans (by rw [hsq])
  have hscm_pos : 0 < sigmaMinLB θ M_aff {p₀, p₁} p₁ := by
    have hle5 : 5 ≤ sigmaMinSqLB θ M_aff {p₀, p₁} p₁ := by
      let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
      have he₀ : e₀ ≠ 0 := by
        intro h0; have := congrFun (congrArg WithLp.ofLp h0) 0; simp [e₀] at this
      have hne : ((fun y ↦ scmObjective θ p₁ y) '' scmFeasibleSet θ M_aff {p₀, p₁}).Nonempty :=
        ⟨_, ⟨_, rayleighCoeff_mem_scmFeasibleSet θ M_aff {p₀, p₁} he₀, rfl⟩⟩
      refine le_csInf hne ?_
      rintro _ ⟨y, hy, rfl⟩
      have hp1_con := hy.2 p₁ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hmin1_sq : (minSingularValue (LTI.affineParametricMatrix θ M_aff p₁)) ^ 2 = 5 := by
        rw [hmin1, Real.sq_sqrt (by norm_num)]
      rwa [hmin1_sq] at hp1_con
    rw [sigmaMinLB]
    exact Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (hle5.trans (le_max_right _ _)))
  have hbeta : NNSCM.nnscmBeta (LTI.affineParametricMatrix θ M_aff) p₁ p₀ = 2 := by
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : e₀ ≠ 0 := by
      intro h0; have := congrFun (congrArg WithLp.ofLp h0) 0; simp [e₀] at this
    have hray2 (v : EuclideanSpace ℂ (Fin 2)) (hv : v ≠ 0) :
        NNSCM.nnscmRayleigh (LTI.affineParametricMatrix θ M_aff) p₁ p₀ v = 2 := by
      rw [NNSCM.nnscmRayleigh_def, hM0]
      have hact0 : (1 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin v = v :=
        WithLp.ofLp_injective 2 (Matrix.one_mulVec v.ofLp)
      have hherm : hermitianPart ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
          LTI.affineParametricMatrix θ M_aff p₁) = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [hermitianPart_apply, LTI.affineParametricMatrix_apply, θ, M_aff, J, p₁] <;> norm_num
      rw [hact0, hherm]
      set M₂ : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      have hact2 : M₂.toEuclideanLin v = (2 : ℂ) • v :=
        WithLp.ofLp_injective 2 (by
          change M₂ *ᵥ v.ofLp = (2 : ℂ) • v.ofLp
          dsimp only [M₂]; rw [Matrix.smul_mulVec, Matrix.one_mulVec])
      have hinner2 : (⟪v, M₂.toEuclideanLin v⟫_ℂ).re = 2 * ‖v‖ ^ 2 := by
        rw [hact2, inner_smul_right, inner_self_eq_norm_sq_to_K]
        simp [← Complex.ofReal_pow]
      rw [hinner2, mul_div_cancel_right₀ _ (sq_pos_of_pos (norm_pos_iff.mpr hv)).ne']
    rw [NNSCM.nnscmBeta_def]
    refine le_antisymm ?_ ?_
    · rw [← hray2 e₀ he₀]
      exact csInf_le (NNSCM.bddBelow_image_nnscmRayleigh _ p₁ hunit0) ⟨e₀, he₀, rfl⟩
    · refine le_csInf ⟨_, ⟨e₀, he₀, rfl⟩⟩ ?_
      rintro _ ⟨v, hv, rfl⟩; exact (hray2 v hv).ge
  exact ⟨hunit0, hmin0, hmin1, hscm_pos, sigmaMinLB_le_minSingularValue θ M_aff {p₀, p₁} p₁,
    hbeta, NNSCM.nnscmBeta_mul_minSingularValue_le _ p₁ hunit0⟩

end CoupledWitness

end SCM

end Papers.arxiv_2512_23814
end
