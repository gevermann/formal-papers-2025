module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamitra Chaudhuri, Yang Ni, and Anirban
   Bhattacharya, "Consistent causal discovery with equal error variances: a least-squares
   perspective" (arXiv listing: "Consistent Bayesian causal discovery for structural equation
   models with equal error variances"), arXiv:2509.15197 (2026-03-23 revision),
   https://arxiv.org/abs/2509.15197. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2509_15197.AsymptoticBounds
public import Papers.arxiv_2509_15197.MarginalLikelihood
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.InfinitePi

/-!
# Empirical Residual Convergence and Shifted Misspecified Wilks Bound

Asymptotic convergence of empirical residual criteria (`V_n`, `R_{j,n}^γ`, `R_n^γ`) and Appendix 1
Lemma 3 of `arXiv:2509.15197`:

1. **Full-rank sample event and empirical residual convergence**: `fullDesignRankEvent`,
   `goodSampleEvent`, convergence of their probabilities to `1` (`tendsto_prob_goodSampleEvent`),
   convergence in probability `V_n → ∑ j, Σ_{jj}`, `R_{j,n}^γ → r_j^γ`, and `R_n^γ → r^γ`
   (`tendstoInProb_empiricalTotalVar`, `tendstoInProb_empiricalNodeRSS`,
   `tendstoInProb_empiricalTotalRSS`), and non-supergraph log-ratio convergence
   `tendstoInProb_log_ratio_of_not_le`.
2. **Shifted misspecified likelihood-ratio bound (Lemma 3 `\label{lem:mis_wilk_shift}`)**:
   for any acyclic supergraph `γ ≥ M.dag`, orthogonal projection trace bounds yield
   `-(np/2)(log R_n^* - log R_n^γ) = O_p(1)` (`isBigOProb_unshifted_lr_of_le`), and Lemma 2
   (`abs_log_add_sub_log_add_le`) yields
   `-(np/2)(log(V_n + n R_n^*) - log(V_n + n R_n^γ)) = O_p(1)` (`isBigOProb_shifted_lr_of_le`).

## Main declarations

- `Papers.arxiv_2509_15197.fullDesignRankEvent`,
  `Papers.arxiv_2509_15197.goodSampleEvent`,
  `Papers.arxiv_2509_15197.tendsto_prob_goodSampleEvent`,
  `Papers.arxiv_2509_15197.tendstoInProb_empiricalTotalVar`,
  `Papers.arxiv_2509_15197.tendstoInProb_empiricalNodeRSS`,
  `Papers.arxiv_2509_15197.tendstoInProb_empiricalTotalRSS`,
  `Papers.arxiv_2509_15197.tendstoInProb_log_ratio_of_not_le`
- `Papers.arxiv_2509_15197.isBigOProb_unshifted_lr_of_le`,
  `Papers.arxiv_2509_15197.isBigOProb_shifted_lr_of_le`

## Source correspondence

- `BCDBiometrika.tex`:
  - Appendix 1, proof of Theorem 2 (`\label{eq:def_delta}`, lines 734–750):
    `tendstoInProb_empiricalTotalVar`, `tendstoInProb_empiricalNodeRSS`,
    `tendstoInProb_empiricalTotalRSS`, `tendstoInProb_log_ratio_of_not_le`.
  - Appendix 1, Lemma 3 (`\label{lem:mis_wilk_shift}`, lines 695–709):
    `isBigOProb_unshifted_lr_of_le`, `isBigOProb_shifted_lr_of_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_15197

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators Matrix ENNReal

/-! ### 1. Full-Rank Design Event and Empirical Residual Convergence -/

section EmpiricalConvergence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}

/-- Event on `Fin n → Ω` where `parentDesignMatrix (sampleMatrix M n ω) γ j` has full column
rank for every acyclic graph `γ` and every vertex `j`. -/
def fullDesignRankEvent (M : LinearEqualVarSEM Ω P p) (n : ℕ) : Set (Fin n → Ω) :=
  {ω | ∀ (γ : AcyclicDigraph (Fin p)) (j : Fin p),
    IsUnit (gramMatrix (parentDesignMatrix (sampleMatrix M n ω) (γ : Digraph (Fin p)) j)).det}

/-- Definitional unfolding of `fullDesignRankEvent`. -/
lemma fullDesignRankEvent_def (M : LinearEqualVarSEM Ω P p) (n : ℕ) :
    fullDesignRankEvent M n =
      {ω | ∀ (γ : AcyclicDigraph (Fin p)) (j : Fin p),
        IsUnit (gramMatrix
          (parentDesignMatrix (sampleMatrix M n ω) (γ : Digraph (Fin p)) j)).det} := by rfl

/-- Regularity event on `Fin n → Ω` combining full design rank for every acyclic graph with
strictly positive lower-bounded residual mean squared error `empiricalTotalRSS > (p * σ^2) / 2`. -/
def goodSampleEvent (M : LinearEqualVarSEM Ω P p) (n : ℕ) : Set (Fin n → Ω) :=
  fullDesignRankEvent M n ∩
    {ω | ∀ γ : AcyclicDigraph (Fin p),
      ((p : ℝ) * M.σ ^ 2) / 2 < empiricalTotalRSS (sampleMatrix M n ω) (γ : Digraph (Fin p))}

/-- Definitional unfolding of `goodSampleEvent`. -/
lemma goodSampleEvent_def (M : LinearEqualVarSEM Ω P p) (n : ℕ) :
    goodSampleEvent M n =
      fullDesignRankEvent M n ∩
        {ω | ∀ γ : AcyclicDigraph (Fin p),
          ((p : ℝ) * M.σ ^ 2) / 2 <
            empiricalTotalRSS (sampleMatrix M n ω) (γ : Digraph (Fin p))} := by rfl

/-- Scaling identity relating `empiricalCovSubmatrix` and `gramMatrix (parentDesignMatrix ...)`. -/
theorem empiricalCovSubmatrix_eq_smul_gramMatrix (M : LinearEqualVarSEM Ω P p) (n : ℕ)
    (γ : Digraph (Fin p)) (j : Fin p) (ω : Fin n → Ω) :
    empiricalCovSubmatrix M n (parentFinset γ j) ω =
      (n : ℝ)⁻¹ • gramMatrix (parentDesignMatrix (sampleMatrix M n ω) γ j) := by
  ext k l
  simp [empiricalCovSubmatrix_apply, empiricalCovEntry_def, gramMatrix_apply,
    parentDesignMatrix_apply, sampleMatrix_apply]

/-- For `0 < n`, strict positivity of `(empiricalCovSubmatrix M n (parentFinset γ j) ω).det`
implies full column rank of `parentDesignMatrix (sampleMatrix M n ω) γ j`. -/
theorem isUnit_det_gramMatrix_of_pos_det_empiricalCovSubmatrix {n : ℕ} (_hn : 0 < n)
    (M : LinearEqualVarSEM Ω P p) (γ : Digraph (Fin p)) (j : Fin p) (ω : Fin n → Ω)
    (hpos : 0 < (empiricalCovSubmatrix M n (parentFinset γ j) ω).det) :
    IsUnit (gramMatrix (parentDesignMatrix (sampleMatrix M n ω) γ j)).det := by
  rw [empiricalCovSubmatrix_eq_smul_gramMatrix, Matrix.det_smul, Fintype.card_coe] at hpos
  have hne : (n : ℝ)⁻¹ ^ (parentFinset γ j).card *
      (gramMatrix (parentDesignMatrix (sampleMatrix M n ω) γ j)).det ≠ 0 := hpos.ne'
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hne)

/-- Expressing `empiricalTotalVar (sampleMatrix M n ω)` as the sum of diagonal empirical second
moments. -/
theorem empiricalTotalVar_sampleMatrix_eq (M : LinearEqualVarSEM Ω P p) (n : ℕ) (ω : Fin n → Ω) :
    empiricalTotalVar (sampleMatrix M n ω) = ∑ j : Fin p, empiricalCovEntry M n j j ω := by
  rw [empiricalTotalVar_eq_sum_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [empiricalCovEntry_def, sampleMatrix_apply, sq]

/-- Expressing `empiricalNodeRSS (sampleMatrix M n ω) γ j` as `empiricalSubsetRisk` for `0 < n`.
-/
theorem empiricalNodeRSS_sampleMatrix_eq {n : ℕ} (hn : 0 < n) (M : LinearEqualVarSEM Ω P p)
    (γ : Digraph (Fin p)) (j : Fin p) (ω : Fin n → Ω) :
    empiricalNodeRSS (sampleMatrix M n ω) γ j =
      empiricalSubsetRisk M n (parentFinset γ j) j ω := by
  rw [empiricalNodeRSS_eq_schur hn, empiricalSubsetRisk_def]
  congr 1
  · simp [empiricalCovEntry_def, sampleMatrix_apply, sq]
  · have hG : (n : ℝ)⁻¹ • gramMatrix (parentDesignMatrix (sampleMatrix M n ω) γ j) =
        empiricalCovSubmatrix M n (parentFinset γ j) ω :=
      (empiricalCovSubmatrix_eq_smul_gramMatrix M n γ j ω).symm
    have hc₁ : (fun k : ↥(parentFinset γ j) ↦
          (n : ℝ)⁻¹ * ∑ i : Fin n, sampleMatrix M n ω i k.1 * sampleMatrix M n ω i j) =
        fun k : ↥(parentFinset γ j) ↦ empiricalCovEntry M n j k.1 ω := by
      ext k; simp [empiricalCovEntry_def, sampleMatrix_apply, mul_comm]
    have hc₂ : (fun k : ↥(parentFinset γ j) ↦
          (n : ℝ)⁻¹ * ∑ i : Fin n, sampleMatrix M n ω i k.1 * sampleMatrix M n ω i j) =
        fun k : ↥(parentFinset γ j) ↦ empiricalCovEntry M n k.1 j ω := by
      ext k; simp [empiricalCovEntry_def, sampleMatrix_apply]
    rw [hG]
    congr 1

variable [IsProbabilityMeasure P]

/-- `V_n` converges in probability to `∑ j, M.covMatrix j j`. -/
theorem tendstoInProb_empiricalTotalVar (M : LinearEqualVarSEM Ω P p) :
    TendstoInProb (sampleMeasure P)
      (fun n ω ↦ empiricalTotalVar (sampleMatrix M n ω)) (∑ j : Fin p, M.covMatrix j j) := by
  simp_rw [empiricalTotalVar_sampleMatrix_eq]
  exact tendstoInProb_finset_sum Finset.univ fun j _ ↦ tendstoInProb_empiricalCovEntry M j j

/-- `V_n / n` converges in probability to `0`. -/
theorem tendstoInProb_empiricalTotalVar_div_nat (M : LinearEqualVarSEM Ω P p) :
    TendstoInProb (sampleMeasure P)
      (fun n ω ↦ empiricalTotalVar (sampleMatrix M n ω) / (n : ℝ)) 0 :=
  (tendstoInProb_empiricalTotalVar M).div_nat

/-- `R_{j,n}^γ` converges in probability to `M.nodeRisk γ j`. -/
theorem tendstoInProb_empiricalNodeRSS (M : LinearEqualVarSEM Ω P p) (γ : Digraph (Fin p))
    (j : Fin p) :
    TendstoInProb (sampleMeasure P)
      (fun n ω ↦ empiricalNodeRSS (sampleMatrix M n ω) γ j) (M.nodeRisk γ j) := by
  intro ε hε
  have hlim := tendstoInProb_empiricalSubsetRisk M (parentFinset γ j) j ε hε
  have hev : ∀ᶠ n : ℕ in atTop,
      (sampleMeasure P n).real
          {ω | ε ≤ |empiricalNodeRSS (sampleMatrix M n ω) γ j - M.nodeRisk γ j|} =
        (sampleMeasure P n).real
          {ω | ε ≤ |empiricalSubsetRisk M n (parentFinset γ j) j ω -
            M.subsetRisk (parentFinset γ j) j|} := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq]
    rw [empiricalNodeRSS_sampleMatrix_eq (by omega) M γ j ω, M.nodeRisk_eq_subsetRisk γ j]
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

/-- `R_n^γ` converges in probability to `M.totalRisk γ`. -/
theorem tendstoInProb_empiricalTotalRSS (M : LinearEqualVarSEM Ω P p) (γ : Digraph (Fin p)) :
    TendstoInProb (sampleMeasure P)
      (fun n ω ↦ empiricalTotalRSS (sampleMatrix M n ω) γ) (M.totalRisk γ) := by
  simp_rw [empiricalTotalRSS_def, LinearEqualVarSEM.totalRisk_def]
  exact tendstoInProb_finset_sum Finset.univ fun j _ ↦ tendstoInProb_empiricalNodeRSS M γ j

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 := by
  rw [Measure.real, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

private lemma tendsto_prob_iInter_finset {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    {μ : ∀ n, Measure (α n)} [∀ n, IsProbabilityMeasure (μ n)] {ι : Type*} (s : Finset ι)
    {E : ι → ∀ n, Set (α n)}
    (hEm : ∀ i ∈ s, ∀ n, MeasurableSet (E i n))
    (hE : ∀ i ∈ s, Tendsto (fun n ↦ (μ n).real (E i n)) atTop (nhds 1)) :
    Tendsto (fun n ↦ (μ n).real (⋂ i ∈ s, E i n)) atTop (nhds 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hE a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi ↦ hEm i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hE i (Finset.mem_insert_of_mem hi))
    have hlim : Tendsto (fun n ↦ (μ n).real (E a n) + (μ n).real (⋂ i ∈ s, E i n) - 1)
        atTop (nhds (1 + 1 - 1)) :=
      (h1.add h2).sub tendsto_const_nhds
    norm_num at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
      (fun n ↦ ?_) (fun n ↦ measureReal_le_one_of_prob (μ n) _)
    have hm2 : MeasurableSet (⋂ i ∈ s, E i n) :=
      Finset.measurableSet_biInter s fun i hi ↦ hEm i (Finset.mem_insert_of_mem hi) n
    have hunion := measureReal_union_add_inter (s := E a n) (t := ⋂ i ∈ s, E i n) (μ := μ n) hm2
    have hle : (μ n).real (E a n ∪ ⋂ i ∈ s, E i n) ≤ 1 := measureReal_le_one_of_prob (μ n) _
    have hinter : (⋂ x ∈ insert a s, E x n) = E a n ∩ ⋂ i ∈ s, E i n := by
      ext x; simp
    rw [hinter]; linarith

private lemma measurable_matrix_inv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [MeasurableSpace α] {A : α → Matrix ι ι ℝ}
    (hA : ∀ a b : ι, Measurable fun x ↦ A x a b) (k l : ι) :
    Measurable fun x ↦ (A x)⁻¹ k l := by
  simp only [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, smul_eq_mul,
    Ring.inverse_eq_inv']
  have hdet : Measurable fun x ↦ (A x).det := by
    simp only [Matrix.det_apply]
    exact Finset.measurable_sum Finset.univ fun σ _ ↦
      (Finset.measurable_prod Finset.univ fun u _ ↦ hA (σ u) u).const_smul _
  refine hdet.inv.mul ?_
  have hupd : ∀ i j : ι, Measurable fun x ↦ (A x).updateRow l (Pi.single k 1) i j := by
    intro i j
    by_cases hi : i = l
    · subst hi
      have heq : (fun x ↦ (A x).updateRow i (Pi.single k 1) i j) =
          fun _ : α ↦ (Pi.single k (1 : ℝ) : ι → ℝ) j := by
        ext x; simp [Matrix.updateRow_apply]
      rw [heq]; exact measurable_const
    · have heq : (fun x ↦ (A x).updateRow l (Pi.single k 1) i j) = fun x ↦ A x i j := by
        ext x; simp [Matrix.updateRow_apply, hi]
      rw [heq]; exact hA i j
  simp only [Matrix.det_apply]
  exact Finset.measurable_sum Finset.univ fun σ _ ↦
    (Finset.measurable_prod Finset.univ fun u _ ↦ hupd (σ u) u).const_smul (Equiv.Perm.sign σ)

/-- The probability of `goodSampleEvent M n` converges to `1` as `n → ∞` (for `0 < p`). -/
theorem tendsto_prob_goodSampleEvent (hp : 0 < p) (M : LinearEqualVarSEM Ω P p) :
    Tendsto (fun n ↦ (sampleMeasure P n).real (goodSampleEvent M n)) atTop (nhds 1) := by
  classical
  let idx := (Finset.univ : Finset (AcyclicDigraph (Fin p) × Fin p))
  let E₁ : AcyclicDigraph (Fin p) × Fin p → ∀ n : ℕ, Set (Fin n → Ω) :=
    fun q n ↦ {ω | 0 < (empiricalCovSubmatrix M n (parentFinset (q.1 : Digraph (Fin p)) q.2) ω).det}
  have hE₁ : ∀ q ∈ idx, Tendsto (fun n ↦ (sampleMeasure P n).real (E₁ q n)) atTop (nhds 1) :=
    fun q _ ↦ tendsto_prob_pos_det_empiricalCovSubmatrix M _
  have hE₁_meas : ∀ q ∈ idx, ∀ n : ℕ, MeasurableSet (E₁ q n) := by
    intro q _ n
    have hcov_meas : ∀ a b : ↥(parentFinset (q.1 : Digraph (Fin p)) q.2),
        Measurable fun ω : Fin n → Ω ↦
          empiricalCovSubmatrix M n (parentFinset (q.1 : Digraph (Fin p)) q.2) ω a b := by
      intro a b
      simp only [empiricalCovSubmatrix_apply, empiricalCovEntry_def]
      exact (Finset.measurable_sum Finset.univ fun u _ ↦
        ((M.measurable_obs a.1).comp (measurable_pi_apply u)).mul
          ((M.measurable_obs b.1).comp (measurable_pi_apply u))).const_mul _
    have hdet_meas : Measurable fun ω : Fin n → Ω ↦
        (empiricalCovSubmatrix M n (parentFinset (q.1 : Digraph (Fin p)) q.2) ω).det := by
      simp only [Matrix.det_apply]
      exact Finset.measurable_sum Finset.univ fun σ _ ↦
        (Finset.measurable_prod Finset.univ fun u _ ↦ hcov_meas (σ u) u).const_smul _
    exact measurableSet_lt measurable_const hdet_meas
  let E₂ : AcyclicDigraph (Fin p) → ∀ n : ℕ, Set (Fin n → Ω) :=
    fun γ n ↦ {ω | ((p : ℝ) * M.σ ^ 2) / 2 <
      empiricalTotalRSS (sampleMatrix M n ω) (γ : Digraph (Fin p))}
  have hE₂_meas : ∀ γ ∈ (Finset.univ : Finset (AcyclicDigraph (Fin p))),
      ∀ n : ℕ, MeasurableSet (E₂ γ n) := by
    intro γ _ n
    have hmeas_rss : Measurable fun ω : Fin n → Ω ↦
        empiricalTotalRSS (sampleMatrix M n ω) (γ : Digraph (Fin p)) := by
      simp only [empiricalTotalRSS_def, empiricalNodeRSS_def, parentProjectionMatrix_def]
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_mul _
      have hcol_meas : ∀ r : Fin n, Measurable fun ω : Fin n → Ω ↦
          sampleCol (sampleMatrix M n ω) j r := fun r ↦
        (M.measurable_obs j).comp (measurable_pi_apply r)
      have hgram_meas : ∀ a b : ↥(parentFinset (γ : Digraph (Fin p)) j),
          Measurable fun ω : Fin n → Ω ↦
            gramMatrix (parentDesignMatrix (sampleMatrix M n ω) (γ : Digraph (Fin p)) j) a b := by
        intro a b; simp only [gramMatrix_apply, parentDesignMatrix_apply, sampleMatrix_apply]
        exact Finset.measurable_sum Finset.univ fun u _ ↦
          ((M.measurable_obs a.1).comp (measurable_pi_apply u)).mul
            ((M.measurable_obs b.1).comp (measurable_pi_apply u))
      have hmat_meas : ∀ r s : Fin n, Measurable fun ω : Fin n → Ω ↦
          ((1 : Matrix (Fin n) (Fin n) ℝ) -
            parentDesignMatrix (sampleMatrix M n ω) (γ : Digraph (Fin p)) j *
              (gramMatrix (parentDesignMatrix (sampleMatrix M n ω) (γ : Digraph (Fin p)) j))⁻¹ *
              (parentDesignMatrix (sampleMatrix M n ω) (γ : Digraph (Fin p)) j)ᵀ) r s := by
        intro r s
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply]
        refine measurable_const.sub (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
        refine (Finset.measurable_sum Finset.univ fun l _ ↦ ?_).mul
          ((M.measurable_obs k.1).comp (measurable_pi_apply s))
        exact ((M.measurable_obs l.1).comp (measurable_pi_apply r)).mul
          (measurable_matrix_inv_apply hgram_meas l k)
      exact (hcol_meas i).mul (Finset.measurable_sum Finset.univ fun s _ ↦
        (hmat_meas i s).mul (hcol_meas s))
    exact measurableSet_lt measurable_const hmeas_rss
  have hE₂ : ∀ γ ∈ (Finset.univ : Finset (AcyclicDigraph (Fin p))),
      Tendsto (fun n ↦ (sampleMeasure P n).real (E₂ γ n)) atTop (nhds 1) := by
    intro γ _
    have hbase : 0 < ((p : ℝ) * M.σ ^ 2) / 2 := by
      have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
      have hσ : 0 < M.σ ^ 2 := pow_pos M.σ_pos 2
      positivity
    have hge : (p : ℝ) * M.σ ^ 2 ≤ M.totalRisk (γ : Digraph (Fin p)) :=
      M.totalRisk_dag ▸ M.totalRisk_ge γ.isAcyclic
    have hconv := tendstoInProb_empiricalTotalRSS M (γ : Digraph (Fin p))
      (((p : ℝ) * M.σ ^ 2) / 2) hbase
    have hzero : Tendsto (fun n ↦ (sampleMeasure P n).real
        {ω | empiricalTotalRSS (sampleMatrix M n ω) (γ : Digraph (Fin p)) ≤
          ((p : ℝ) * M.σ ^ 2) / 2}) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
        (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [abs_of_neg (by linarith)]; linarith
    have hcompl : ∀ n, (sampleMeasure P n).real (E₂ γ n) =
        1 - (sampleMeasure P n).real {ω | empiricalTotalRSS (sampleMatrix M n ω)
          (γ : Digraph (Fin p)) ≤ ((p : ℝ) * M.σ ^ 2) / 2} := by
      intro n
      have hset : {ω | empiricalTotalRSS (sampleMatrix M n ω)
          (γ : Digraph (Fin p)) ≤ ((p : ℝ) * M.σ ^ 2) / 2} = (E₂ γ n)ᶜ := by
        ext ω; simp [E₂]
      rw [hset, probReal_compl_eq_one_sub (hE₂_meas γ (Finset.mem_univ γ) n)]
      ring
    simp_rw [hcompl]; simpa using tendsto_const_nhds.sub hzero
  have hint1 := tendsto_prob_iInter_finset idx hE₁_meas hE₁
  have hint2 := tendsto_prob_iInter_finset Finset.univ hE₂_meas hE₂
  have hcomb : Tendsto (fun n ↦ (sampleMeasure P n).real (⋂ q ∈ idx, E₁ q n) +
      (sampleMeasure P n).real (⋂ γ ∈ (Finset.univ : Finset (AcyclicDigraph (Fin p))), E₂ γ n) - 1)
      atTop (nhds 1) := by
    simpa using (hint1.add hint2).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hev : ∀ᶠ n : ℕ in atTop,
      (sampleMeasure P n).real (⋂ q ∈ idx, E₁ q n) +
        (sampleMeasure P n).real
          (⋂ γ ∈ (Finset.univ : Finset (AcyclicDigraph (Fin p))), E₂ γ n) - 1 ≤
        (sampleMeasure P n).real (goodSampleEvent M n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsub : (⋂ q ∈ idx, E₁ q n) ∩
        (⋂ γ ∈ (Finset.univ : Finset (AcyclicDigraph (Fin p))), E₂ γ n) ⊆
        goodSampleEvent M n := by
      intro ω ⟨h1, h2⟩
      simp only [idx, Set.mem_iInter, Finset.mem_univ, forall_true_left, Prod.forall] at h1 h2
      refine ⟨fun γ j ↦ isUnit_det_gramMatrix_of_pos_det_empiricalCovSubmatrix
        (by omega) M _ j ω (h1 γ j), h2⟩
    have hm2 : MeasurableSet
        (⋂ γ ∈ (Finset.univ : Finset (AcyclicDigraph (Fin p))), E₂ γ n) :=
      Finset.measurableSet_biInter Finset.univ fun γ hγ ↦ hE₂_meas γ hγ n
    have hunion := measureReal_union_add_inter (s := ⋂ q ∈ idx, E₁ q n)
      (t := ⋂ γ ∈ (Finset.univ : Finset (AcyclicDigraph (Fin p))), E₂ γ n)
      (μ := sampleMeasure P n) hm2
    have hle : (sampleMeasure P n).real ((⋂ q ∈ idx, E₁ q n) ∪
        (⋂ γ ∈ (Finset.univ : Finset (AcyclicDigraph (Fin p))), E₂ γ n)) ≤ 1 :=
      measureReal_le_one_of_prob (sampleMeasure P n) _
    linarith [measureReal_mono (μ := sampleMeasure P n) hsub]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hcomb tendsto_const_nhds hev
    (Eventually.of_forall fun _ ↦ measureReal_le_one_of_prob (sampleMeasure P _) _)

end EmpiricalConvergence

/-! ### 2. Excess Log-Risk Convergence for Non-Supergraphs -/

section NonSupergraphLogRatio

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}

/-- For any acyclic non-supergraph `γ` (`¬ M.dag ≤ γ`),
`log(V_n / n + R_n^*) - log(V_n / n + R_n^γ) → -M.excessLogRisk γ` in probability
(`arXiv:2509.15197`, Appendix 1, Equation `\label{eq:def_delta}`). -/
theorem tendstoInProb_log_ratio_of_not_le (M : LinearEqualVarSEM Ω P p)
    {γ : Digraph (Fin p)} (hγ : γ.IsAcyclic) (hnot : ¬ M.dag ≤ γ) :
    TendstoInProb (sampleMeasure P)
      (fun n ω ↦
        Real.log (empiricalTotalVar (sampleMatrix M n ω) / (n : ℝ) +
            empiricalTotalRSS (sampleMatrix M n ω) M.dag) -
          Real.log (empiricalTotalVar (sampleMatrix M n ω) / (n : ℝ) +
            empiricalTotalRSS (sampleMatrix M n ω) γ))
      (-M.excessLogRisk γ) := by
  have hne : M.dag ≠ ⊥ := fun hbot ↦ hnot (hbot ▸ bot_le)
  have hp : 0 < p :=
    lt_of_lt_of_le Nat.zero_lt_two (two_le_of_isAcyclic_of_ne_bot M.isAcyclic_dag hne)
  have hbase_pos : 0 < (p : ℝ) * M.σ ^ 2 := mul_pos (Nat.cast_pos.mpr hp) (pow_pos M.σ_pos 2)
  have hrγ_pos : 0 < M.totalRisk γ := M.totalRisk_pos hγ hp
  have hnum : TendstoInProb (sampleMeasure P)
      (fun n ω ↦ empiricalTotalVar (sampleMatrix M n ω) / (n : ℝ) +
        empiricalTotalRSS (sampleMatrix M n ω) M.dag)
      ((p : ℝ) * M.σ ^ 2) := by
    simpa [M.totalRisk_dag] using
      (tendstoInProb_empiricalTotalVar_div_nat M).add (tendstoInProb_empiricalTotalRSS M M.dag)
  have hden : TendstoInProb (sampleMeasure P)
      (fun n ω ↦ empiricalTotalVar (sampleMatrix M n ω) / (n : ℝ) +
        empiricalTotalRSS (sampleMatrix M n ω) γ)
      (M.totalRisk γ) := by
    simpa using
      (tendstoInProb_empiricalTotalVar_div_nat M).add (tendstoInProb_empiricalTotalRSS M γ)
  have hlog1 := TendstoInProb.continuousAt_comp (Real.continuousAt_log hbase_pos.ne') hnum
  have hlog2 := TendstoInProb.continuousAt_comp (Real.continuousAt_log hrγ_pos.ne') hden
  have heq : Real.log ((p : ℝ) * M.σ ^ 2) - Real.log (M.totalRisk γ) = -M.excessLogRisk γ := by
    rw [M.excessLogRisk_def]; ring
  exact heq ▸ hlog1.sub hlog2

end NonSupergraphLogRatio

/-! ### 3. Nested Supergraph Quadratic-Form Bound and Lemma 3 -/

section ShiftedMisspecifiedWilks

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}

private noncomputable def nestedProjDiffFromObs (M : LinearEqualVarSEM Ω P p)
    {γ : Digraph (Fin p)} (hle : M.dag ≤ γ) (j : Fin p) (n : ℕ)
    (Y : Fin n → ↥(parentFinset γ j) → ℝ) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  let Dγ : Matrix (Fin n) ↥(parentFinset γ j) ℝ := Matrix.of fun r k ↦ Y r k
  let Dstar : Matrix (Fin n) ↥(parentFinset M.dag j) ℝ :=
    Matrix.of fun r k ↦ Y r (parentInclusion hle j k)
  exact if IsUnit (gramMatrix Dγ).det then
    Dγ * (gramMatrix Dγ)⁻¹ * Dγᵀ - Dstar * (gramMatrix Dstar)⁻¹ * Dstarᵀ
  else 0

omit [IsProbabilityMeasure P] in
private lemma measurable_nestedProjDiffFromObs_apply (M : LinearEqualVarSEM Ω P p)
    {γ : Digraph (Fin p)} (hle : M.dag ≤ γ) (j : Fin p) (n : ℕ) (i₁ i₂ : Fin n) :
    Measurable fun Y : Fin n → ↥(parentFinset γ j) → ℝ ↦
      nestedProjDiffFromObs M hle j n Y i₁ i₂ := by
  classical
  dsimp only [nestedProjDiffFromObs]
  have hcoord : ∀ (r : Fin n) (k : ↥(parentFinset γ j)),
      Measurable fun Y : Fin n → ↥(parentFinset γ j) → ℝ ↦ Y r k :=
    fun r k ↦ (measurable_pi_apply k).comp (measurable_pi_apply r)
  have hgramγ : ∀ a b : ↥(parentFinset γ j), Measurable fun Y : Fin n → ↥(parentFinset γ j) → ℝ ↦
      gramMatrix (Matrix.of fun r k ↦ Y r k) a b := fun a b ↦ by
    simp only [gramMatrix_apply, Matrix.of_apply]
    exact Finset.measurable_sum Finset.univ fun r _ ↦ (hcoord r a).mul (hcoord r b)
  have hgramstar : ∀ a b : ↥(parentFinset M.dag j),
      Measurable fun Y : Fin n → ↥(parentFinset γ j) → ℝ ↦
        gramMatrix (Matrix.of fun r (m : ↥(parentFinset M.dag j)) ↦
          Y r (parentInclusion hle j m)) a b := fun a b ↦ by
    simp only [gramMatrix_apply, Matrix.of_apply]
    exact Finset.measurable_sum Finset.univ fun r _ ↦
      (hcoord r (parentInclusion hle j a)).mul (hcoord r (parentInclusion hle j b))
  have hdetγ : Measurable fun Y : Fin n → ↥(parentFinset γ j) → ℝ ↦
      (gramMatrix (Matrix.of fun r k ↦ Y r k)).det := by
    simp only [Matrix.det_apply]
    exact Finset.measurable_sum Finset.univ fun σ _ ↦
      (Finset.measurable_prod Finset.univ fun u _ ↦ hgramγ (σ u) u).const_smul _
  have hset : MeasurableSet {Y : Fin n → ↥(parentFinset γ j) → ℝ |
      IsUnit (gramMatrix (Matrix.of fun r k ↦ Y r k)).det} := by
    have heq : {Y : Fin n → ↥(parentFinset γ j) → ℝ |
        IsUnit (gramMatrix (Matrix.of fun r k ↦ Y r k)).det} =
        {Y | (gramMatrix (Matrix.of fun r k ↦ Y r k)).det ≠ 0} := by
      ext Y; exact isUnit_iff_ne_zero
    rw [heq]
    exact (measurableSet_singleton 0).compl.preimage hdetγ
  have hite :
      (fun Y : Fin n → ↥(parentFinset γ j) → ℝ ↦
        (if IsUnit (gramMatrix (Matrix.of fun r k ↦ Y r k)).det then
          (Matrix.of fun r k ↦ Y r k) * (gramMatrix (Matrix.of fun r k ↦ Y r k))⁻¹ *
              (Matrix.of fun r k ↦ Y r k)ᵀ -
            (Matrix.of fun r (m : ↥(parentFinset M.dag j)) ↦ Y r (parentInclusion hle j m)) *
              (gramMatrix (Matrix.of fun r (m : ↥(parentFinset M.dag j)) ↦
                Y r (parentInclusion hle j m)))⁻¹ *
              (Matrix.of fun r (m : ↥(parentFinset M.dag j)) ↦ Y r (parentInclusion hle j m))ᵀ
        else (0 : Matrix (Fin n) (Fin n) ℝ)) i₁ i₂) =
      fun Y : Fin n → ↥(parentFinset γ j) → ℝ ↦
        if IsUnit (gramMatrix (Matrix.of fun r k ↦ Y r k)).det then
          ((Matrix.of fun r k ↦ Y r k) * (gramMatrix (Matrix.of fun r k ↦ Y r k))⁻¹ *
              (Matrix.of fun r k ↦ Y r k)ᵀ -
            (Matrix.of fun r (m : ↥(parentFinset M.dag j)) ↦ Y r (parentInclusion hle j m)) *
              (gramMatrix (Matrix.of fun r (m : ↥(parentFinset M.dag j)) ↦
                Y r (parentInclusion hle j m)))⁻¹ *
              (Matrix.of fun r (m : ↥(parentFinset M.dag j)) ↦
                Y r (parentInclusion hle j m))ᵀ) i₁ i₂
        else 0 := by
    ext Y; split_ifs <;> rfl
  rw [hite]
  refine Measurable.ite hset ?_ measurable_const
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  refine (Finset.measurable_sum Finset.univ fun k _ ↦ ?_).sub
    (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
  · refine (Finset.measurable_sum Finset.univ fun l _ ↦ ?_).mul (hcoord i₂ k)
    exact (hcoord i₁ l).mul (measurable_matrix_inv_apply hgramγ l k)
  · refine (Finset.measurable_sum Finset.univ fun l _ ↦ ?_).mul
      (hcoord i₂ (parentInclusion hle j k))
    exact (hcoord i₁ (parentInclusion hle j l)).mul (measurable_matrix_inv_apply hgramstar l k)

private noncomputable def nestedProjDiffOrZero (M : LinearEqualVarSEM Ω P p)
    {γ : Digraph (Fin p)} (hle : M.dag ≤ γ) (j : Fin p) (n : ℕ) (ω : Fin n → Ω) :
    Matrix (Fin n) (Fin n) ℝ :=
  nestedProjDiffFromObs M hle j n (fun r (k : ↥(parentFinset γ j)) ↦ M.obs k.1 (ω r))

omit [IsProbabilityMeasure P] in
private lemma nestedProjDiffOrZero_eq_ite (M : LinearEqualVarSEM Ω P p) {γ : Digraph (Fin p)}
    (hle : M.dag ≤ γ) (j : Fin p) (n : ℕ) (ω : Fin n → Ω) :
    nestedProjDiffOrZero M hle j n ω =
      by
        classical
        exact if IsUnit (gramMatrix (parentDesignMatrix (sampleMatrix M n ω) γ j)).det then
          parentProjectionMatrix (sampleMatrix M n ω) γ j -
            parentProjectionMatrix (sampleMatrix M n ω) M.dag j
        else 0 := by
  classical
  dsimp only [nestedProjDiffOrZero, nestedProjDiffFromObs]
  simp only [parentProjectionMatrix_def, parentDesignMatrix_def, sampleMatrix_apply,
    coe_parentInclusion]
  congr 1

omit [IsProbabilityMeasure P] in
private lemma nestedProjDiffOrZero_isSymm (M : LinearEqualVarSEM Ω P p) {γ : Digraph (Fin p)}
    (hle : M.dag ≤ γ) (j : Fin p) (n : ℕ) (ω : Fin n → Ω) :
    (nestedProjDiffOrZero M hle j n ω)ᵀ = nestedProjDiffOrZero M hle j n ω := by
  classical
  rw [nestedProjDiffOrZero_eq_ite]
  split_ifs
  · exact isSymm_parentProjectionMatrix_sub_of_le (sampleMatrix M n ω) M.dag γ j
  · simp

omit [IsProbabilityMeasure P] in
private lemma nestedProjDiffOrZero_idem (M : LinearEqualVarSEM Ω P p) {γ : Digraph (Fin p)}
    (hle : M.dag ≤ γ) (j : Fin p) (n : ℕ) (ω : Fin n → Ω) :
    nestedProjDiffOrZero M hle j n ω * nestedProjDiffOrZero M hle j n ω =
      nestedProjDiffOrZero M hle j n ω := by
  classical
  rw [nestedProjDiffOrZero_eq_ite]
  split_ifs with hD
  · exact idem_parentProjectionMatrix_sub_of_le hle hD
  · simp

omit [IsProbabilityMeasure P] in
private lemma nestedProjDiffOrZero_quad_nonneg (M : LinearEqualVarSEM Ω P p) {γ : Digraph (Fin p)}
    (hle : M.dag ≤ γ) (j : Fin p) (n : ℕ) (ω : Fin n → Ω) (v : Fin n → ℝ) :
    0 ≤ v ⬝ᵥ (nestedProjDiffOrZero M hle j n ω *ᵥ v) := by
  have hsymm := nestedProjDiffOrZero_isSymm M hle j n ω
  have hidem := nestedProjDiffOrZero_idem M hle j n ω
  have heq : v ⬝ᵥ (nestedProjDiffOrZero M hle j n ω *ᵥ v) =
      (nestedProjDiffOrZero M hle j n ω *ᵥ v) ⬝ᵥ (nestedProjDiffOrZero M hle j n ω *ᵥ v) := by
    calc v ⬝ᵥ (nestedProjDiffOrZero M hle j n ω *ᵥ v)
        = v ⬝ᵥ ((nestedProjDiffOrZero M hle j n ω * nestedProjDiffOrZero M hle j n ω) *ᵥ v) := by
            rw [hidem]
      _ = v ⬝ᵥ ((nestedProjDiffOrZero M hle j n ω)ᵀ *ᵥ
            (nestedProjDiffOrZero M hle j n ω *ᵥ v)) := by
            rw [hsymm, Matrix.mulVec_mulVec]
      _ = (v ᵥ* (nestedProjDiffOrZero M hle j n ω)ᵀ) ⬝ᵥ (nestedProjDiffOrZero M hle j n ω *ᵥ v) :=
            Matrix.dotProduct_mulVec v _ _
      _ = (nestedProjDiffOrZero M hle j n ω *ᵥ v) ⬝ᵥ (nestedProjDiffOrZero M hle j n ω *ᵥ v) := by
            rw [Matrix.vecMul_transpose]
  rw [heq]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

omit [IsProbabilityMeasure P] in
private lemma nestedProjDiffOrZero_entry_abs_le_one (M : LinearEqualVarSEM Ω P p)
    {γ : Digraph (Fin p)} (hle : M.dag ≤ γ) (j : Fin p) (n : ℕ) (ω : Fin n → Ω)
    (i₁ i₂ : Fin n) :
    |nestedProjDiffOrZero M hle j n ω i₁ i₂| ≤ 1 := by
  let Q := nestedProjDiffOrZero M hle j n ω
  have hsymm : Qᵀ = Q := nestedProjDiffOrZero_isSymm M hle j n ω
  have hidem : Q * Q = Q := nestedProjDiffOrZero_idem M hle j n ω
  have hdiag_le : ∀ i : Fin n, Q i i ≤ 1 := by
    intro i
    have h1 : Q i i = ∑ k : Fin n, Q i k ^ 2 := by
      have hkk := congrFun (congrFun hidem i) i
      simp only [Matrix.mul_apply] at hkk
      rw [← hkk]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsymm_ik : Q k i = Q i k :=
        (by simpa using congrFun (congrFun hsymm k) i : Q i k = Q k i).symm
      rw [hsymm_ik, sq]
    have h2 : (1 - Q) i i = ∑ k : Fin n, (1 - Q) i k ^ 2 := by
      have hidem' : (1 - Q) * (1 - Q) = 1 - Q := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hidem]
        simp only [Matrix.one_mul]; abel
      have hkk := congrFun (congrFun hidem' i) i
      simp only [Matrix.mul_apply] at hkk
      rw [← hkk]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsymm_ik : (1 - Q) k i = (1 - Q) i k := by
        simp only [Matrix.sub_apply, Matrix.one_apply, eq_comm]
        have hq : Q k i = Q i k :=
          (by simpa using congrFun (congrFun hsymm k) i : Q i k = Q k i).symm
        rw [hq]
      rw [hsymm_ik, sq]
    have hnn : 0 ≤ (1 - Q) i i := by rw [h2]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simp only [Matrix.sub_apply, Matrix.one_apply, ite_true] at hnn
    linarith
  have hentry_sq : Q i₁ i₂ ^ 2 ≤ Q i₁ i₁ := by
    have hkk := congrFun (congrFun hidem i₁) i₁
    simp only [Matrix.mul_apply] at hkk
    have hsymm_ik : Q i₂ i₁ = Q i₁ i₂ :=
      (by simpa using congrFun (congrFun hsymm i₂) i₁ : Q i₁ i₂ = Q i₂ i₁).symm
    have hterm : Q i₁ i₂ ^ 2 = Q i₁ i₂ * Q i₂ i₁ := by rw [hsymm_ik, sq]
    rw [← hkk, hterm]
    exact Finset.single_le_sum
      (f := fun k ↦ Q i₁ k * Q k i₁)
      (fun k _ ↦ by
        have hk : Q k i₁ = Q i₁ k :=
          (by simpa using congrFun (congrFun hsymm k) i₁ : Q i₁ k = Q k i₁).symm
        rw [hk]; exact mul_self_nonneg _)
      (Finset.mem_univ i₂)
  have hsq_le : Q i₁ i₂ ^ 2 ≤ 1 := hentry_sq.trans (hdiag_le i₁)
  nlinarith [abs_nonneg (Q i₁ i₂), sq_abs (Q i₁ i₂)]

omit [IsProbabilityMeasure P] in
private lemma nestedProjDiffOrZero_trace_le (M : LinearEqualVarSEM Ω P p) {γ : Digraph (Fin p)}
    (hle : M.dag ≤ γ) (j : Fin p) (n : ℕ) (ω : Fin n → Ω) :
    Matrix.trace (nestedProjDiffOrZero M hle j n ω) ≤
      ((parentFinset γ j).card : ℝ) - (parentFinset M.dag j).card := by
  classical
  rw [nestedProjDiffOrZero_eq_ite]
  split_ifs with hD
  · exact (trace_parentProjectionMatrix_sub_of_le hle hD).le
  · simp only [Matrix.trace_zero, sub_nonneg, Nat.cast_le]
    exact Finset.card_le_card (parentFinset_mono hle j)

omit [IsProbabilityMeasure P] in
private lemma sampleCol_eq_design_mulVec_add_err (M : LinearEqualVarSEM Ω P p) (n : ℕ)
    (j : Fin p) (ω : Fin n → Ω) :
    sampleCol (sampleMatrix M n ω) j =
      parentDesignMatrix (sampleMatrix M n ω) M.dag j *ᵥ M.coef j +
        fun i : Fin n ↦ M.err j (ω i) := by
  ext i
  simp only [sampleCol_apply, sampleMatrix_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
    parentDesignMatrix_apply]
  exact M.obs_eq j (ω i)

omit [IsProbabilityMeasure P] in
private lemma measurable_nestedProjDiffOrZero_apply (M : LinearEqualVarSEM Ω P p)
    {γ : Digraph (Fin p)} (hle : M.dag ≤ γ) (j : Fin p) (n : ℕ) (i₁ i₂ : Fin n) :
    Measurable fun ω : Fin n → Ω ↦ nestedProjDiffOrZero M hle j n ω i₁ i₂ := by
  have hY : Measurable fun ω : Fin n → Ω ↦
      fun r (k : ↥(parentFinset γ j)) ↦ M.obs k.1 (ω r) :=
    Measurable.of_eval fun r ↦ Measurable.of_eval fun k ↦
      (M.measurable_obs k.1).comp (measurable_pi_apply r)
  exact (measurable_nestedProjDiffFromObs_apply M hle j n i₁ i₂).comp hY

private lemma iIndepFun_bool_of_indepFun_pair {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {μ : Measure α} [IsProbabilityMeasure μ] {f g : α → γ} (hfg : IndepFun f g μ) :
    iIndepFun (fun b : Bool ↦ if b then g else f) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S E _
  by_cases ht : true ∈ S <;> by_cases hf' : false ∈ S
  · have hS : S = {false, true} := by ext b; cases b <;> simp [ht, hf']
    subst hS
    simp only [Finset.prod_pair (by decide : false ≠ true), Finset.mem_insert,
      Finset.mem_singleton, Set.iInter_iInter_eq_or_left, Set.iInter_iInter_eq_left,
      Bool.false_eq_true, ↓reduceIte]
    exact hfg.measure_inter_preimage_eq_mul (E false) (E true)
      (by simpa using ‹∀ b ∈ ({false, true} : Finset Bool), MeasurableSet (E b)› false (by simp))
      (by simpa using ‹∀ b ∈ ({false, true} : Finset Bool), MeasurableSet (E b)› true (by simp))
  · have hS : S = {true} := by ext b; cases b <;> simp [ht, hf']
    subst hS; simp
  · have hS : S = {false} := by ext b; cases b <;> simp [ht, hf']
    subst hS; simp
  · have hS : S = ∅ := by ext b; cases b <;> simp [ht, hf']
    subst hS; simp

private lemma indepFun_pi_of_coordwise_pair {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Nonempty α] [Nonempty β]
    {f : Ω → α} {g : Ω → β} (hf : Measurable f) (hg : Measurable g) (hfg : IndepFun f g P)
    (n : ℕ) :
    IndepFun (fun ω : Fin n → Ω ↦ fun r ↦ f (ω r)) (fun ω : Fin n → Ω ↦ fun r ↦ g (ω r))
      (Measure.pi fun _ : Fin n ↦ P) := by
  let Y : Ω → Bool → α ⊕ β := fun x b ↦ if b then Sum.inr (g x) else Sum.inl (f x)
  have hYm : Measurable Y := by
    refine measurable_pi_iff.mpr fun b ↦ ?_
    cases b
    · exact measurable_inl.comp hf
    · exact measurable_inr.comp hg
  let X : Fin n → Bool → (Fin n → Ω) → α ⊕ β := fun r b ω ↦ Y (ω r) b
  have hXm : ∀ r b, Measurable (X r b) := fun r b ↦ by
    cases b
    · exact (measurable_inl.comp hf).comp (measurable_pi_apply r)
    · exact (measurable_inr.comp hg).comp (measurable_pi_apply r)
  have h1 : iIndepFun (fun r (ω : Fin n → Ω) ↦ (X r · ω)) (Measure.pi fun _ : Fin n ↦ P) :=
    iIndepFun_pi (X := fun _ ↦ Y) (fun _ ↦ hYm.aemeasurable)
  have h2 : ∀ r : Fin n, iIndepFun (X r) (Measure.pi fun _ : Fin n ↦ P) := fun r ↦ by
    have hi := iIndepFun_bool_of_indepFun_pair (hfg.comp measurable_inl measurable_inr)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
    intro S E hE
    have hpre : ∀ b : Bool, X r b ⁻¹' E b =
        (fun ω : Fin n → Ω ↦ ω r) ⁻¹' ((fun x ↦ Y x b) ⁻¹' E b) := fun _ ↦ rfl
    simp_rw [hpre, ← Set.preimage_iInter₂]
    have hmeas : MeasurableSet (⋂ b ∈ S, (fun x ↦ Y x b) ⁻¹' E b) :=
      Finset.measurableSet_biInter S fun b hb ↦ by
        cases b
        · exact (measurable_inl.comp hf) (hE false hb)
        · exact (measurable_inr.comp hg) (hE true hb)
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) r
    rw [hmp.measure_preimage hmeas.nullMeasurableSet]
    have hprod : ∏ b ∈ S, (Measure.pi fun _ : Fin n ↦ P) ((fun ω ↦ ω r) ⁻¹'
        ((fun x ↦ Y x b) ⁻¹' E b)) =
        ∏ b ∈ S, P ((fun x ↦ Y x b) ⁻¹' E b) := by
      refine Finset.prod_congr rfl fun b hb ↦ hmp.measure_preimage ?_
      cases b
      · exact ((measurable_inl.comp hf) (hE false hb)).nullMeasurableSet
      · exact ((measurable_inr.comp hg) (hE true hb)).nullMeasurableSet
    rw [hprod]
    convert hi S hE using 2
    · refine Set.iInter₂_congr fun b _ ↦ ?_
      cases b <;> rfl
    · cases ‹Bool› <;> rfl
  have h3 : iIndepFun (fun (q : Fin n × Bool) (ω : Fin n → Ω) ↦ X q.1 q.2 ω)
      (Measure.pi fun _ : Fin n ↦ P) :=
    iIndepFun_uncurry' hXm h1 h2
  let S : Set (Fin n × Bool) := {q | q.2 = false}
  let T : Set (Fin n × Bool) := {q | q.2 = true}
  have hST : Disjoint S T := Set.disjoint_left.mpr fun q hqS hqT ↦ by
    simp only [S, T, Set.mem_ofPred_eq] at hqS hqT
    exact Bool.false_ne_true (hqS.symm.trans hqT)
  have hind := h3.indepFun_set S T hST fun q ↦ hXm q.1 q.2
  let φ : (S → α ⊕ β) → (Fin n → α) := fun u r ↦
    match u ⟨(r, false), rfl⟩ with
    | Sum.inl a => a
    | Sum.inr _ => Classical.arbitrary α
  let ψ : (T → α ⊕ β) → (Fin n → β) := fun u r ↦
    match u ⟨(r, true), rfl⟩ with
    | Sum.inl _ => Classical.arbitrary β
    | Sum.inr b => b
  have hφ : Measurable φ := by
    refine measurable_pi_iff.mpr fun r ↦ ?_
    have hsum : Measurable (Sum.elim (id : α → α) (fun _ : β ↦ Classical.arbitrary α)) :=
      Measurable.sumElim measurable_id measurable_const
    let s0 : S := ⟨(r, false), rfl⟩
    convert hsum.comp (measurable_pi_apply (X := fun _ : S ↦ α ⊕ β) s0) using 1
    ext u; dsimp only [φ, Function.comp_apply, s0]; cases u ⟨(r, false), rfl⟩ <;> rfl
  have hψ : Measurable ψ := by
    refine measurable_pi_iff.mpr fun r ↦ ?_
    have hsum : Measurable (Sum.elim (fun _ : α ↦ Classical.arbitrary β) (id : β → β)) :=
      Measurable.sumElim measurable_const measurable_id
    let t0 : T := ⟨(r, true), rfl⟩
    convert hsum.comp (measurable_pi_apply (X := fun _ : T ↦ α ⊕ β) t0) using 1
    ext u; dsimp only [ψ, Function.comp_apply, t0]; cases u ⟨(r, true), rfl⟩ <;> rfl
  exact hind.comp hφ hψ

private lemma integrable_nestedProjDiffOrZero_term (M : LinearEqualVarSEM Ω P p)
    {γ : Digraph (Fin p)} (hle : M.dag ≤ γ) (j : Fin p) (n : ℕ) (i₁ i₂ : Fin n) :
    Integrable (fun ω : Fin n → Ω ↦
      nestedProjDiffOrZero M hle j n ω i₁ i₂ * (M.err j (ω i₁) * M.err j (ω i₂)))
      (sampleMeasure P n) := by
  have hint12 : Integrable (fun ω : Fin n → Ω ↦ M.err j (ω i₁) * M.err j (ω i₂))
      (sampleMeasure P n) := by
    rw [sampleMeasure_def]
    exact ((M.memLp_err j).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ P) i₁)).integrable_mul
      ((M.memLp_err j).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ P) i₂))
  refine hint12.norm.mono'
    ((measurable_nestedProjDiffOrZero_apply M hle j n i₁ i₂).mul
      (((M.measurable_err j).comp (measurable_pi_apply i₁)).mul
        ((M.measurable_err j).comp (measurable_pi_apply i₂)))).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (nestedProjDiffOrZero_entry_abs_le_one M hle j n ω i₁ i₂)

private lemma integrable_nestedProjDiffOrZero_quad (M : LinearEqualVarSEM Ω P p)
    {γ : Digraph (Fin p)} (hle : M.dag ≤ γ) (j : Fin p) (n : ℕ) :
    Integrable (fun ω : Fin n → Ω ↦
      (fun i ↦ M.err j (ω i)) ⬝ᵥ (nestedProjDiffOrZero M hle j n ω *ᵥ fun i ↦ M.err j (ω i)))
      (sampleMeasure P n) := by
  have hexp : (fun ω : Fin n → Ω ↦
      (fun i ↦ M.err j (ω i)) ⬝ᵥ (nestedProjDiffOrZero M hle j n ω *ᵥ fun i ↦ M.err j (ω i))) =
      fun ω ↦ ∑ i₁ : Fin n, ∑ i₂ : Fin n,
        nestedProjDiffOrZero M hle j n ω i₁ i₂ * (M.err j (ω i₁) * M.err j (ω i₂)) := by
    ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by ring
  rw [hexp]
  exact integrable_finsetSum Finset.univ fun i₁ _ ↦
    integrable_finsetSum Finset.univ fun i₂ _ ↦
      integrable_nestedProjDiffOrZero_term M hle j n i₁ i₂

private lemma integral_nestedProjDiffOrZero_quad_le (M : LinearEqualVarSEM Ω P p)
    {γ : Digraph (Fin p)} (hγ : γ.IsAcyclic) (hle : M.dag ≤ γ) (j : Fin p) (n : ℕ) :
    ∫ ω : Fin n → Ω,
        (fun i ↦ M.err j (ω i)) ⬝ᵥ (nestedProjDiffOrZero M hle j n ω *ᵥ fun i ↦ M.err j (ω i))
      ∂(sampleMeasure P n) ≤
      M.σ ^ 2 * (((parentFinset γ j).card : ℝ) - (parentFinset M.dag j).card) := by
  let Q := nestedProjDiffOrZero M hle j n
  have hexpand : ∀ ω : Fin n → Ω,
      (fun i ↦ M.err j (ω i)) ⬝ᵥ (Q ω *ᵥ fun i ↦ M.err j (ω i)) =
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, Q ω i₁ i₂ * (M.err j (ω i₁) * M.err j (ω i₂)) := fun ω ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by ring
  have hQ_int : ∀ i₁ i₂ : Fin n, Integrable (fun ω : Fin n → Ω ↦ Q ω i₁ i₂) (sampleMeasure P n) :=
    fun i₁ i₂ ↦ Integrable.of_bound
      (measurable_nestedProjDiffOrZero_apply M hle j n i₁ i₂).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact nestedProjDiffOrZero_entry_abs_le_one M hle j n ω i₁ i₂)
  have herr_prod_int : ∀ i₁ i₂ : Fin n,
      Integrable (fun ω : Fin n → Ω ↦ M.err j (ω i₁) * M.err j (ω i₂)) (sampleMeasure P n) := by
    intro i₁ i₂; rw [sampleMeasure_def]
    exact ((M.memLp_err j).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ P) i₁)).integrable_mul
      ((M.memLp_err j).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ P) i₂))
  have hindep_term : ∀ i₁ i₂ : Fin n,
      IndepFun (fun ω : Fin n → Ω ↦ Q ω i₁ i₂)
        (fun ω : Fin n → Ω ↦ M.err j (ω i₁) * M.err j (ω i₂)) (sampleMeasure P n) := by
    intro i₁ i₂
    have hY_meas : Measurable fun (x : Ω) (k : ↥(parentFinset γ j)) ↦ M.obs k.1 x :=
      Measurable.of_eval fun k ↦ M.measurable_obs k.1
    have hpair_indep :
        IndepFun (fun ω : Fin n → Ω ↦ fun r (k : ↥(parentFinset γ j)) ↦ M.obs k.1 (ω r))
          (fun ω : Fin n → Ω ↦ fun r : Fin n ↦ M.err j (ω r)) (sampleMeasure P n) := by
      rw [sampleMeasure_def]
      exact indepFun_pi_of_coordwise_pair hY_meas (M.measurable_err j)
        (M.indepFun_obs_parent_err hγ hle j) n
    exact hpair_indep.comp (measurable_nestedProjDiffFromObs_apply M hle j n i₁ i₂)
      ((measurable_pi_apply i₁).mul (measurable_pi_apply i₂))
  have herr_exp : ∀ i₁ i₂ : Fin n,
      (∫ ω : Fin n → Ω, M.err j (ω i₁) * M.err j (ω i₂) ∂(sampleMeasure P n)) =
        if i₁ = i₂ then M.σ ^ 2 else 0 := by
    intro i₁ i₂; rw [sampleMeasure_def]
    by_cases h12 : i₁ = i₂
    · subst h12; simp only [ite_true, ← sq]
      rw [integral_comp_eval (μ := fun _ : Fin n ↦ P)
        ((M.measurable_err j).pow_const 2).aestronglyMeasurable]
      have hvar := M.var_err j
      rw [variance_of_integral_eq_zero (M.measurable_err j).aemeasurable (M.mean_err j)] at hvar
      exact hvar
    · simp only [h12, ite_false]
      have hind_pi : IndepFun (fun ω : Fin n → Ω ↦ M.err j (ω i₁))
          (fun ω : Fin n → Ω ↦ M.err j (ω i₂)) (Measure.pi fun _ : Fin n ↦ P) :=
        (iIndepFun_pi (X := fun (_ : Fin n) x ↦ M.err j x)
          (fun _ ↦ (M.measurable_err j).aemeasurable)).indepFun h12
      have hprod_eq := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind_pi
        ((M.measurable_err j).comp (measurable_pi_apply i₁)).aestronglyMeasurable
        ((M.measurable_err j).comp (measurable_pi_apply i₂)).aestronglyMeasurable
      simpa only [Pi.mul_apply,
        integral_comp_eval (μ := fun _ : Fin n ↦ P) (M.measurable_err j).aestronglyMeasurable,
        M.mean_err j, zero_mul] using hprod_eq
  have hint_expand :
      (∫ ω : Fin n → Ω, (fun i ↦ M.err j (ω i)) ⬝ᵥ (Q ω *ᵥ fun i ↦ M.err j (ω i))
        ∂(sampleMeasure P n)) =
        ∫ ω : Fin n → Ω, ∑ i₁ : Fin n, ∑ i₂ : Fin n,
          Q ω i₁ i₂ * (M.err j (ω i₁) * M.err j (ω i₂)) ∂(sampleMeasure P n) :=
    integral_congr_ae (Eventually.of_forall hexpand)
  rw [hint_expand, integral_finsetSum Finset.univ fun i₁ _ ↦
    integrable_finsetSum Finset.univ fun i₂ _ ↦
      integrable_nestedProjDiffOrZero_term M hle j n i₁ i₂]
  have hrow_int : ∀ i₁ : Fin n,
      (∫ ω : Fin n → Ω, ∑ i₂ : Fin n, Q ω i₁ i₂ * (M.err j (ω i₁) * M.err j (ω i₂))
        ∂(sampleMeasure P n)) =
        (∫ ω : Fin n → Ω, Q ω i₁ i₁ ∂(sampleMeasure P n)) * M.σ ^ 2 := by
    intro i₁
    rw [integral_finsetSum Finset.univ fun i₂ _ ↦
      integrable_nestedProjDiffOrZero_term M hle j n i₁ i₂, Finset.sum_eq_single i₁]
    · have hprod_eq := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral (hindep_term i₁ i₁)
        (hQ_int i₁ i₁).aestronglyMeasurable (herr_prod_int i₁ i₁).aestronglyMeasurable
      simpa only [Pi.mul_apply, herr_exp i₁ i₁, ite_true] using hprod_eq
    · intro i₂ _ hne
      have hprod_eq := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral (hindep_term i₁ i₂)
        (hQ_int i₁ i₂).aestronglyMeasurable (herr_prod_int i₁ i₂).aestronglyMeasurable
      simp only [Pi.mul_apply, herr_exp i₁ i₂, Ne.symm hne, ↓reduceIte, mul_zero] at hprod_eq
      exact hprod_eq
    · simp
  have hsum_rows :
      (∑ i₁ : Fin n, ∫ ω : Fin n → Ω,
        ∑ i₂ : Fin n, Q ω i₁ i₂ * (M.err j (ω i₁) * M.err j (ω i₂)) ∂(sampleMeasure P n)) =
        ∑ i₁ : Fin n, (∫ ω : Fin n → Ω, Q ω i₁ i₁ ∂(sampleMeasure P n)) * M.σ ^ 2 :=
    Finset.sum_congr rfl fun i₁ _ ↦ hrow_int i₁
  have hsum_int :
      (∑ i₁ : Fin n, (∫ ω : Fin n → Ω, Q ω i₁ i₁ ∂(sampleMeasure P n)) * M.σ ^ 2) =
        (∫ ω : Fin n → Ω, ∑ i₁ : Fin n, Q ω i₁ i₁ ∂(sampleMeasure P n)) * M.σ ^ 2 := by
    rw [← Finset.sum_mul, integral_finsetSum Finset.univ fun i₁ _ ↦ hQ_int i₁ i₁]
  rw [hsum_rows, hsum_int, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg M.σ)
  calc ∫ ω : Fin n → Ω, ∑ i₁ : Fin n, Q ω i₁ i₁ ∂(sampleMeasure P n)
      ≤ ∫ _ : Fin n → Ω, (((parentFinset γ j).card : ℝ) - (parentFinset M.dag j).card)
          ∂(sampleMeasure P n) :=
        integral_mono (integrable_finsetSum Finset.univ fun i₁ _ ↦ hQ_int i₁ i₁)
          (integrable_const _) fun ω ↦ nestedProjDiffOrZero_trace_le M hle j n ω
    _ = ((parentFinset γ j).card : ℝ) - (parentFinset M.dag j).card := by simp

private noncomputable def boundedRSSDiff (M : LinearEqualVarSEM Ω P p) {γ : Digraph (Fin p)}
    (hle : M.dag ≤ γ) (n : ℕ) (ω : Fin n → Ω) : ℝ :=
  ∑ j : Fin p,
    (fun i ↦ M.err j (ω i)) ⬝ᵥ (nestedProjDiffOrZero M hle j n ω *ᵥ fun i ↦ M.err j (ω i))

private lemma isBigOProb_boundedRSSDiff (M : LinearEqualVarSEM Ω P p) {γ : Digraph (Fin p)}
    (hγ : γ.IsAcyclic) (hle : M.dag ≤ γ) :
    IsBigOProb (sampleMeasure P) (boundedRSSDiff M hle) (fun _ _ ↦ 1) := by
  refine isBigOProb_one_of_nonneg_integral_le
    (fun n ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_nestedProjDiffOrZero_quad M hle j n)
    (fun n ω ↦ Finset.sum_nonneg fun j _ ↦ nestedProjDiffOrZero_quad_nonneg M hle j n ω _)
    (C := M.σ ^ 2 * ∑ j : Fin p, (((parentFinset γ j).card : ℝ) - (parentFinset M.dag j).card))
    (fun n ↦ ?_)
  dsimp only [boundedRSSDiff]
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_nestedProjDiffOrZero_quad M hle j n, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ integral_nestedProjDiffOrZero_quad_le M hγ hle j n

omit [IsProbabilityMeasure P] in
theorem measurableSet_goodSampleEvent (M : LinearEqualVarSEM Ω P p) (n : ℕ) :
    MeasurableSet (goodSampleEvent M n) := by
  classical
  have hset : goodSampleEvent M n =
      (⋂ q : AcyclicDigraph (Fin p) × Fin p,
        {ω : Fin n → Ω | IsUnit (gramMatrix
          (parentDesignMatrix (sampleMatrix M n ω) (q.1 : Digraph (Fin p)) q.2)).det}) ∩
      (⋂ γ : AcyclicDigraph (Fin p),
        {ω : Fin n → Ω | ((p : ℝ) * M.σ ^ 2) / 2 <
          empiricalTotalRSS (sampleMatrix M n ω) (γ : Digraph (Fin p))}) := by
    ext ω; simp [goodSampleEvent_def, fullDesignRankEvent_def, Prod.forall]
  rw [hset]
  refine MeasurableSet.inter (MeasurableSet.iInter fun q ↦ ?_)
    (MeasurableSet.iInter fun γ ↦ ?_)
  · have hgram_meas : ∀ a b : ↥(parentFinset (q.1 : Digraph (Fin p)) q.2),
        Measurable fun ω : Fin n → Ω ↦
          gramMatrix (parentDesignMatrix (sampleMatrix M n ω)
            (q.1 : Digraph (Fin p)) q.2) a b := fun a b ↦ by
      simp only [gramMatrix_apply, parentDesignMatrix_apply, sampleMatrix_apply]
      exact Finset.measurable_sum Finset.univ fun u _ ↦
        ((M.measurable_obs a.1).comp (measurable_pi_apply u)).mul
          ((M.measurable_obs b.1).comp (measurable_pi_apply u))
    have hdet : Measurable fun ω : Fin n → Ω ↦
        (gramMatrix (parentDesignMatrix (sampleMatrix M n ω)
          (q.1 : Digraph (Fin p)) q.2)).det := by
      simp only [Matrix.det_apply]
      exact Finset.measurable_sum Finset.univ fun σ _ ↦
        (Finset.measurable_prod Finset.univ fun u _ ↦ hgram_meas (σ u) u).const_smul _
    have heq : {ω : Fin n → Ω | IsUnit (gramMatrix
        (parentDesignMatrix (sampleMatrix M n ω) (q.1 : Digraph (Fin p)) q.2)).det} =
        {ω : Fin n → Ω | (gramMatrix
          (parentDesignMatrix (sampleMatrix M n ω) (q.1 : Digraph (Fin p)) q.2)).det ≠ 0} := by
      ext ω; exact isUnit_iff_ne_zero
    rw [heq]
    exact (measurableSet_singleton 0).compl.preimage hdet
  · have hmeas_rss : Measurable fun ω : Fin n → Ω ↦
        empiricalTotalRSS (sampleMatrix M n ω) (γ : Digraph (Fin p)) := by
      simp only [empiricalTotalRSS_def, empiricalNodeRSS_def, parentProjectionMatrix_def]
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_mul _
      have hcol_meas : ∀ r : Fin n, Measurable fun ω : Fin n → Ω ↦
          sampleCol (sampleMatrix M n ω) j r := fun r ↦
        (M.measurable_obs j).comp (measurable_pi_apply r)
      have hgram_meas : ∀ a b : ↥(parentFinset (γ : Digraph (Fin p)) j),
          Measurable fun ω : Fin n → Ω ↦
            gramMatrix (parentDesignMatrix (sampleMatrix M n ω)
              (γ : Digraph (Fin p)) j) a b := fun a b ↦ by
        simp only [gramMatrix_apply, parentDesignMatrix_apply, sampleMatrix_apply]
        exact Finset.measurable_sum Finset.univ fun u _ ↦
          ((M.measurable_obs a.1).comp (measurable_pi_apply u)).mul
            ((M.measurable_obs b.1).comp (measurable_pi_apply u))
      have hmat_meas : ∀ r s : Fin n, Measurable fun ω : Fin n → Ω ↦
          ((1 : Matrix (Fin n) (Fin n) ℝ) -
            parentDesignMatrix (sampleMatrix M n ω) (γ : Digraph (Fin p)) j *
              (gramMatrix (parentDesignMatrix (sampleMatrix M n ω) (γ : Digraph (Fin p)) j))⁻¹ *
              (parentDesignMatrix (sampleMatrix M n ω) (γ : Digraph (Fin p)) j)ᵀ) r s := by
        intro r s
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply]
        refine measurable_const.sub (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
        refine (Finset.measurable_sum Finset.univ fun l _ ↦ ?_).mul
          ((M.measurable_obs k.1).comp (measurable_pi_apply s))
        exact ((M.measurable_obs l.1).comp (measurable_pi_apply r)).mul
          (measurable_matrix_inv_apply hgram_meas l k)
      exact (hcol_meas i).mul (Finset.measurable_sum Finset.univ fun s _ ↦
        (hmat_meas i s).mul (hcol_meas s))
    exact measurableSet_lt measurable_const hmeas_rss

/-- Unshifted misspecified Wilks bound (`arXiv:2509.15197`, Appendix 1, line 700):
for any acyclic supergraph `γ ≥ M.dag`, `-(np/2)(log R_n^* - log R_n^γ) = O_p(1)`. -/
theorem isBigOProb_unshifted_lr_of_le (hp : 0 < p) (M : LinearEqualVarSEM Ω P p)
    {γ : Digraph (Fin p)} (hγ : γ.IsAcyclic) (hle : M.dag ≤ γ) :
    IsBigOProb (sampleMeasure P)
      (fun n ω ↦
        -((n * p : ℝ) / 2) *
          (Real.log (empiricalTotalRSS (sampleMatrix M n ω) M.dag) -
            Real.log (empiricalTotalRSS (sampleMatrix M n ω) γ)))
      (fun _ _ ↦ 1) := by
  rw [isBigOProb_def]
  intro δ hδ0 _
  have hδ2_pos : 0 < δ / 2 := half_pos hδ0
  have hδ2_lt : δ / 2 < 1 := by linarith
  obtain ⟨N₁, B₀, hB₀, hN₁⟩ :=
    (isBigOProb_def (sampleMeasure P) (boundedRSSDiff M hle) (fun _ _ ↦ 1)).mp
      (isBigOProb_boundedRSSDiff M hγ hle) (δ / 2) hδ2_pos hδ2_lt
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((tendsto_prob_goodSampleEvent hp M).eventually
      (Ioi_mem_nhds (by linarith : 1 - δ / 2 < 1)))
  let c₀ : ℝ := ((p : ℝ) * M.σ ^ 2) / 2
  have hc₀ : 0 < c₀ := by
    have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hσ : 0 < M.σ ^ 2 := pow_pos M.σ_pos 2
    dsimp only [c₀]; positivity
  let B : ℝ := ((p : ℝ) / (2 * c₀)) * B₀ + 1
  have hB : 0 < B := by positivity
  refine ⟨max N₁ N₂, B, hB, fun n hn ↦ ?_⟩
  have hn1 : N₁ < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn.le
  have hBn := hN₁ n hn1
  have hgood_n := hN₂ n hn2
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hsub : {ω : Fin n → Ω |
      B * |(1 : ℝ)| < |-((n * p : ℝ) / 2) *
        (Real.log (empiricalTotalRSS (sampleMatrix M n ω) M.dag) -
          Real.log (empiricalTotalRSS (sampleMatrix M n ω) γ))|} ⊆
      {ω | B₀ * |(1 : ℝ)| < |boundedRSSDiff M hle n ω|} ∪ (goodSampleEvent M n)ᶜ := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, abs_one, mul_one, Set.mem_union, Set.mem_compl_iff] at hω ⊢
    by_cases hgω : ω ∈ goodSampleEvent M n
    · left
      have hrank : ∀ j : Fin p,
          IsUnit (gramMatrix (parentDesignMatrix (sampleMatrix M n ω) γ j)).det :=
        fun j ↦ hgω.1 ⟨γ, hγ⟩ j
      have hRγ_gt : c₀ < empiricalTotalRSS (sampleMatrix M n ω) γ := hgω.2 ⟨γ, hγ⟩
      have hRγ_pos : 0 < empiricalTotalRSS (sampleMatrix M n ω) γ := hc₀.trans hRγ_gt
      have hdiff_eq :
          (n : ℝ) * (empiricalTotalRSS (sampleMatrix M n ω) M.dag -
            empiricalTotalRSS (sampleMatrix M n ω) γ) =
            boundedRSSDiff M hle n ω := by
        simp only [empiricalTotalRSS_def, boundedRSSDiff, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hstep := (empiricalNodeRSS_sub_of_le_of_eq_add (by omega) hle (hrank j)
          (M.coef j) (fun i ↦ M.err j (ω i)) (sampleCol_eq_design_mulVec_add_err M n j ω)).1
        rw [hstep]
        congr 1; ext i
        classical
        rw [nestedProjDiffOrZero_eq_ite]
        split_ifs with hD
        · rfl
        · exact absurd (hrank j) hD
      have hdiff_nn : 0 ≤ boundedRSSDiff M hle n ω :=
        Finset.sum_nonneg fun j _ ↦ nestedProjDiffOrZero_quad_nonneg M hle j n ω _
      have hRstar_ge : empiricalTotalRSS (sampleMatrix M n ω) γ ≤
          empiricalTotalRSS (sampleMatrix M n ω) M.dag := by
        have h1 : 0 ≤ (n : ℝ) * (empiricalTotalRSS (sampleMatrix M n ω) M.dag -
            empiricalTotalRSS (sampleMatrix M n ω) γ) := hdiff_eq ▸ hdiff_nn
        have h2 := nonneg_of_mul_nonneg_right h1 hnR
        linarith
      have hlog_le :
          Real.log (empiricalTotalRSS (sampleMatrix M n ω) M.dag) -
            Real.log (empiricalTotalRSS (sampleMatrix M n ω) γ) ≤
            (empiricalTotalRSS (sampleMatrix M n ω) M.dag -
              empiricalTotalRSS (sampleMatrix M n ω) γ) /
              empiricalTotalRSS (sampleMatrix M n ω) γ := by
        rw [← Real.log_div (hRγ_pos.trans_le hRstar_ge).ne' hRγ_pos.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos (hRγ_pos.trans_le hRstar_ge) hRγ_pos)).trans ?_
        rw [div_sub_one hRγ_pos.ne']
      have hlog_nn : 0 ≤ Real.log (empiricalTotalRSS (sampleMatrix M n ω) M.dag) -
          Real.log (empiricalTotalRSS (sampleMatrix M n ω) γ) :=
        sub_nonneg.mpr (Real.log_le_log hRγ_pos hRstar_ge)
      have habs_eq :
          |-((n * p : ℝ) / 2) *
            (Real.log (empiricalTotalRSS (sampleMatrix M n ω) M.dag) -
              Real.log (empiricalTotalRSS (sampleMatrix M n ω) γ))| =
            ((n * p : ℝ) / 2) *
              (Real.log (empiricalTotalRSS (sampleMatrix M n ω) M.dag) -
                Real.log (empiricalTotalRSS (sampleMatrix M n ω) γ)) := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg hlog_nn]
      rw [habs_eq] at hω
      have hbound1 :
          ((n * p : ℝ) / 2) *
            (Real.log (empiricalTotalRSS (sampleMatrix M n ω) M.dag) -
              Real.log (empiricalTotalRSS (sampleMatrix M n ω) γ)) ≤
            ((p : ℝ) / (2 * c₀)) * boundedRSSDiff M hle n ω := by
        calc ((n * p : ℝ) / 2) *
              (Real.log (empiricalTotalRSS (sampleMatrix M n ω) M.dag) -
                Real.log (empiricalTotalRSS (sampleMatrix M n ω) γ))
            ≤ ((n * p : ℝ) / 2) *
                ((empiricalTotalRSS (sampleMatrix M n ω) M.dag -
                  empiricalTotalRSS (sampleMatrix M n ω) γ) /
                  empiricalTotalRSS (sampleMatrix M n ω) γ) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
          _ = ((p : ℝ) / (2 * empiricalTotalRSS (sampleMatrix M n ω) γ)) *
                ((n : ℝ) * (empiricalTotalRSS (sampleMatrix M n ω) M.dag -
                  empiricalTotalRSS (sampleMatrix M n ω) γ)) := by ring
          _ = ((p : ℝ) / (2 * empiricalTotalRSS (sampleMatrix M n ω) γ)) *
                boundedRSSDiff M hle n ω := by rw [hdiff_eq]
          _ ≤ ((p : ℝ) / (2 * c₀)) * boundedRSSDiff M hle n ω := by
              refine mul_le_mul_of_nonneg_right ?_ hdiff_nn
              exact div_le_div_of_nonneg_left hpR.le (by positivity) (by linarith)
      rw [abs_of_nonneg hdiff_nn]
      have hcoef_pos : 0 < (p : ℝ) / (2 * c₀) := by positivity
      dsimp only [B] at hω
      nlinarith
    · exact Or.inr hgω
  have hcompl_lt : (sampleMeasure P n).real (goodSampleEvent M n)ᶜ < δ / 2 := by
    rw [probReal_compl_eq_one_sub (measurableSet_goodSampleEvent M n)]
    linarith
  calc (sampleMeasure P n).real {ω | B * |(1 : ℝ)| < |-((n * p : ℝ) / 2) *
        (Real.log (empiricalTotalRSS (sampleMatrix M n ω) M.dag) -
          Real.log (empiricalTotalRSS (sampleMatrix M n ω) γ))|}
      ≤ (sampleMeasure P n).real
          ({ω | B₀ * |(1 : ℝ)| < |boundedRSSDiff M hle n ω|} ∪ (goodSampleEvent M n)ᶜ) :=
        measureReal_mono hsub
    _ ≤ (sampleMeasure P n).real {ω | B₀ * |(1 : ℝ)| < |boundedRSSDiff M hle n ω|} +
          (sampleMeasure P n).real (goodSampleEvent M n)ᶜ := measureReal_union_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add hBn hcompl_lt
    _ = δ := add_halves δ

/-- **Lemma 3**: for any acyclic supergraph `γ ≥ M.dag`,
`-(np/2)(log(V_n + n R_n^*) - log(V_n + n R_n^γ)) = O_p(1)`. -/
theorem isBigOProb_shifted_lr_of_le (hp : 0 < p) (M : LinearEqualVarSEM Ω P p)
    {γ : Digraph (Fin p)} (hγ : γ.IsAcyclic) (hle : M.dag ≤ γ) :
    IsBigOProb (sampleMeasure P)
      (fun n ω ↦
        -((n * p : ℝ) / 2) *
          (Real.log (empiricalTotalVar (sampleMatrix M n ω) +
              (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) M.dag) -
            Real.log (empiricalTotalVar (sampleMatrix M n ω) +
              (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) γ)))
      (fun _ _ ↦ 1) := by
  rw [isBigOProb_def]
  intro δ hδ0 _
  have hδ2_pos : 0 < δ / 2 := half_pos hδ0
  have hδ2_lt : δ / 2 < 1 := by linarith
  obtain ⟨N₁, B₀, hB₀, hN₁⟩ :=
    (isBigOProb_def (sampleMeasure P) _ (fun _ _ ↦ 1)).mp
      (isBigOProb_unshifted_lr_of_le hp M hγ hle) (δ / 2) hδ2_pos hδ2_lt
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((tendsto_prob_goodSampleEvent hp M).eventually
      (Ioi_mem_nhds (by linarith : 1 - δ / 2 < 1)))
  refine ⟨max N₁ N₂, B₀, hB₀, fun n hn ↦ ?_⟩
  have hn1 : N₁ < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn.le
  have hBn := hN₁ n hn1
  have hgood_n := hN₂ n hn2
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsub : {ω : Fin n → Ω |
      B₀ * |(1 : ℝ)| < |-((n * p : ℝ) / 2) *
        (Real.log (empiricalTotalVar (sampleMatrix M n ω) +
            (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) M.dag) -
          Real.log (empiricalTotalVar (sampleMatrix M n ω) +
            (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) γ))|} ⊆
      {ω | B₀ * |(1 : ℝ)| < |-((n * p : ℝ) / 2) *
        (Real.log (empiricalTotalRSS (sampleMatrix M n ω) M.dag) -
          Real.log (empiricalTotalRSS (sampleMatrix M n ω) γ))|} ∪ (goodSampleEvent M n)ᶜ := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, abs_one, mul_one, Set.mem_union, Set.mem_compl_iff] at hω ⊢
    by_cases hgω : ω ∈ goodSampleEvent M n
    · left
      have hRstar_pos : 0 < empiricalTotalRSS (sampleMatrix M n ω) M.dag := by
        have hc : 0 < ((p : ℝ) * M.σ ^ 2) / 2 := by
          have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
          have hσ : 0 < M.σ ^ 2 := pow_pos M.σ_pos 2
          positivity
        exact hc.trans (hgω.2 M.acyclicDag)
      have hRγ_pos : 0 < empiricalTotalRSS (sampleMatrix M n ω) γ := by
        have hc : 0 < ((p : ℝ) * M.σ ^ 2) / 2 := by
          have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
          have hσ : 0 < M.σ ^ 2 := pow_pos M.σ_pos 2
          positivity
        exact hc.trans (hgω.2 ⟨γ, hγ⟩)
      have hV_nn : 0 ≤ empiricalTotalVar (sampleMatrix M n ω) / (n : ℝ) :=
        div_nonneg (empiricalTotalVar_nonneg _) hnR.le
      have hshift_eq :
          Real.log (empiricalTotalVar (sampleMatrix M n ω) +
              (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) M.dag) -
            Real.log (empiricalTotalVar (sampleMatrix M n ω) +
              (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) γ) =
            Real.log (empiricalTotalRSS (sampleMatrix M n ω) M.dag +
                empiricalTotalVar (sampleMatrix M n ω) / (n : ℝ)) -
              Real.log (empiricalTotalRSS (sampleMatrix M n ω) γ +
                empiricalTotalVar (sampleMatrix M n ω) / (n : ℝ)) := by
        have ha_eq : empiricalTotalVar (sampleMatrix M n ω) +
            (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) M.dag =
            (n : ℝ) * (empiricalTotalRSS (sampleMatrix M n ω) M.dag +
              empiricalTotalVar (sampleMatrix M n ω) / (n : ℝ)) := by
          field_simp [hnR.ne']; ring
        have hb_eq : empiricalTotalVar (sampleMatrix M n ω) +
            (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) γ =
            (n : ℝ) * (empiricalTotalRSS (sampleMatrix M n ω) γ +
              empiricalTotalVar (sampleMatrix M n ω) / (n : ℝ)) := by
          field_simp [hnR.ne']; ring
        have ha_pos : 0 < empiricalTotalRSS (sampleMatrix M n ω) M.dag +
            empiricalTotalVar (sampleMatrix M n ω) / (n : ℝ) := by linarith
        have hb_pos : 0 < empiricalTotalRSS (sampleMatrix M n ω) γ +
            empiricalTotalVar (sampleMatrix M n ω) / (n : ℝ) := by linarith
        rw [ha_eq, hb_eq, Real.log_mul hnR.ne' ha_pos.ne', Real.log_mul hnR.ne' hb_pos.ne']
        ring
      have hcontract := abs_log_add_sub_log_add_le hRstar_pos hRγ_pos hV_nn
      rw [abs_mul, abs_neg] at hω ⊢
      rw [hshift_eq] at hω
      exact lt_of_lt_of_le hω (mul_le_mul_of_nonneg_left hcontract (abs_nonneg _))
    · exact Or.inr hgω
  have hcompl_lt : (sampleMeasure P n).real (goodSampleEvent M n)ᶜ < δ / 2 := by
    rw [probReal_compl_eq_one_sub (measurableSet_goodSampleEvent M n)]
    linarith
  calc (sampleMeasure P n).real {ω | B₀ * |(1 : ℝ)| < |-((n * p : ℝ) / 2) *
        (Real.log (empiricalTotalVar (sampleMatrix M n ω) +
            (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) M.dag) -
          Real.log (empiricalTotalVar (sampleMatrix M n ω) +
            (n : ℝ) * empiricalTotalRSS (sampleMatrix M n ω) γ))|}
      ≤ (sampleMeasure P n).real ({ω | B₀ * |(1 : ℝ)| < |-((n * p : ℝ) / 2) *
          (Real.log (empiricalTotalRSS (sampleMatrix M n ω) M.dag) -
            Real.log (empiricalTotalRSS (sampleMatrix M n ω) γ))|} ∪
          (goodSampleEvent M n)ᶜ) := measureReal_mono hsub
    _ ≤ (sampleMeasure P n).real {ω | B₀ * |(1 : ℝ)| < |-((n * p : ℝ) / 2) *
          (Real.log (empiricalTotalRSS (sampleMatrix M n ω) M.dag) -
            Real.log (empiricalTotalRSS (sampleMatrix M n ω) γ))|} +
        (sampleMeasure P n).real (goodSampleEvent M n)ᶜ := measureReal_union_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add hBn hcompl_lt
    _ = δ := add_halves δ

end ShiftedMisspecifiedWilks

end Papers.arxiv_2509_15197
