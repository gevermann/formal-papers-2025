module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Lambert, Emmanuel Schertzer, Yannic
   Wenzel, "Geometry and stability of species complexes: larger species speciate less often",
   arXiv:2503.22784 (v3), https://arxiv.org/abs/2503.22784. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.22784/README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2503_22784.Duality
public import Papers.arxiv_2503_22784.DualityEquilibria
public import Papers.arxiv_2503_22784.MeanFieldQuadVar
public import Papers.arxiv_2503_22784.MeanFieldTightness

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Large-Locus Mean-Field Limit and Master Proximity ODE Convergence

Establishes deterministic ODE uniqueness for both the nonlinear Kolmogorov partition ODE and the
master genetic proximity ODE, proves weak convergence (`TendstoInDistribution`) in Skorokhod space
$D([0, \infty), \mathcal{M}_1(\mathcal{P}_N))$ of the empirical allelic partition frequency
process $\vec{X}^L$ to the deterministic Kolmogorov ODE solution $\vec{X}$, proves weak
convergence in $D([0, \infty), \mathbb{R}^{N \times N})$ of the empirical genetic proximity
process $P^L$ to the deterministic proximity flow $P$ solving the master ODE, and provides both
i.i.d. initial-locus distributions (`iidLocusInit`) and $C^1$ (`ContDiffOn ℝ 1`) Lipschitz-constant-
and uniformization-free specializations. All results depend only on standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.22784».kolmogorovSimplexFlow_eq_moranPartitionFlow`,
  `Papers.«arxiv-2503.22784».blockProbCLM_moranPartitionFlow`,
  `Papers.«arxiv-2503.22784».eq_moranPartitionFlow_of_hasDerivAt`,
  `Papers.«arxiv-2503.22784».eq_moranPartitionFlow_of_hasDerivWithinAt`,
  `Papers.«arxiv-2503.22784».eq_of_hasDerivWithinAt_proximityDrift`,
  `Papers.«arxiv-2503.22784».eq_moranProximityFlow_of_hasDerivWithinAt`.
* `Papers.«arxiv-2503.22784».moranPartitionSkorokhod`,
  `Papers.«arxiv-2503.22784».moranProximitySkorokhod`,
  `Papers.«arxiv-2503.22784».moranProximitySkorokhod_eq_mapCLM`,
  `Papers.«arxiv-2503.22784».tendsto_measure_exists_dist_empiricalFreq_ge`,
  `Papers.«arxiv-2503.22784».tendstoInDistribution_empiricalFreqSkorokhod`,
  `Papers.«arxiv-2503.22784».tendstoInDistribution_empiricalFreqSkorokhod_of_contDiffOn`.
* `Papers.«arxiv-2503.22784».iidLocusInit`,
  `Papers.«arxiv-2503.22784».iidLocusInit_nonneg`,
  `Papers.«arxiv-2503.22784».sum_iidLocusInit`,
  `Papers.«arxiv-2503.22784».integral_sq_norm_empiricalFreqProcess_zero_sub_le`,
  `Papers.«arxiv-2503.22784».tendstoInDistribution_empiricalFreqSkorokhod_iid`,
  `Papers.«arxiv-2503.22784».tendstoInDistribution_empiricalFreqSkorokhod_iid_of_contDiffOn`.
* `Papers.«arxiv-2503.22784».tendstoInDistribution_empiricalProximitySkorokhod`,
  `Papers.«arxiv-2503.22784».tendstoInDistribution_empiricalProximitySkorokhod_of_contDiffOn`,
  `Papers.«arxiv-2503.22784».tendstoInDistribution_empiricalProximitySkorokhod_iid`,
  `Papers.«arxiv-2503.22784».tendstoInDistribution_empiricalProximitySkorokhod_iid_of_contDiffOn`.

## Source correspondence

- `main.tex` (`arXiv:2503.22784v3`):
  - Section `\label{chap:model}`, `\eqref{eq:ODE}`, and SI Section `\label{chap:master_eq}`
    (lines 1435–1441): Theorem `\ref{thm:mast_eq}` (`\eqref{eq:EqSystemPij}`,
    `eq_moranProximityFlow_of_hasDerivWithinAt`,
    `tendstoInDistribution_empiricalProximitySkorokhod`,
    `tendstoInDistribution_empiricalProximitySkorokhod_iid_of_contDiffOn`).
  - SI Section `\label{chap:master_eq_part}` (lines 1509–1518, 1608–1625): Theorem
    `\ref{thm:conv-L}` (`\eqref{ast}`, `eq_moranPartitionFlow_of_hasDerivAt`,
    `tendstoInDistribution_empiricalFreqSkorokhod`,
    `tendstoInDistribution_empiricalFreqSkorokhod_iid_of_contDiffOn`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2503_22784

/-! ### 1. Unification of Partition and Proximity Flows and ODE Uniqueness -/

section FlowUnificationAndODEUniqueness

private lemma lipschitzOnWith_kolmogorovPartitionDrift {N : ℕ} (μ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) {h : ℝ → ℝ} {K : ℝ≥0}
    (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) :
    ∃ L_drift : ℝ≥0, LipschitzOnWith L_drift (kolmogorovPartitionDrift μ M h)
      {η : EuclideanSpace ℝ (AllelicPartition N) | (∀ π, 0 ≤ η π) ∧ ∑ π, η π = 1} := by
  obtain ⟨L_drift, hLip0⟩ :=
    exists_lipschitzOnWith_kolmogorovDrift_partitionRateMatrix μ M hh_lip
  refine ⟨L_drift, ?_⟩
  rw [show kolmogorovPartitionDrift μ M h =
    Matrix.kolmogorovDrift (fun ξ ↦ partitionRateMatrix μ M h (fun π ↦ ξ π)) from
    funext (kolmogorovPartitionDrift_def μ M h)]
  exact hLip0

/-- Definitional unification between `kolmogorovSimplexFlow` and `moranPartitionFlow`. -/
@[grind =] theorem kolmogorovSimplexFlow_eq_moranPartitionFlow {N : ℕ} (μ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N))
    (t : ℝ) : kolmogorovSimplexFlow μ M h η₀ t = moranPartitionFlow μ M h η₀ t := by
  rw [kolmogorovSimplexFlow_def, moranPartitionFlow_def]

/-- Entrywise identification of `(blockProbCLM N) (moranPartitionFlow μ M h η₀ t)` with
`moranProximityFlow μ M h η₀ t`. -/
theorem blockProbCLM_moranPartitionFlow {N : ℕ} (μ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N))
    (t : ℝ) (i j : Fin N) :
    blockProbCLM N (moranPartitionFlow μ M h η₀ t) i j = moranProximityFlow μ M h η₀ t i j := by
  rw [blockProbCLM_apply, moranProximityFlow_apply]

/-- Uniqueness of simplex trajectories solving the nonlinear Kolmogorov ODE on `[0, ∞)` (row-vector
`HasDerivAt` formulation). -/
theorem eq_moranPartitionFlow_of_hasDerivAt {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {X : ℝ → EuclideanSpace ℝ (AllelicPartition N)} (hX0 : X 0 = η₀)
    (hX_mem : ∀ t, 0 ≤ t → (∀ π, 0 ≤ X t π) ∧ ∑ π, X t π = 1)
    (hX_deriv : ∀ t, 0 ≤ t → HasDerivAt X
      (WithLp.toLp 2 ((X t).ofLp ᵥ* partitionRateMatrix μ M h (fun π ↦ X t π))) t)
    {t : ℝ} (ht : 0 ≤ t) : X t = moranPartitionFlow μ M h η₀ t := by
  obtain ⟨_, hLip⟩ := exists_lipschitzOnWith_kolmogorovDrift_partitionRateMatrix μ M hh_lip
  have hG : ∀ ξ : EuclideanSpace ℝ (AllelicPartition N),
      (∀ π, 0 ≤ ξ π) ∧ ∑ π, ξ π = 1 →
        (partitionRateMatrix μ M h (fun π ↦ ξ π)).IsMarkovGenerator :=
    fun _ hξ ↦ isMarkovGenerator_partitionRateMatrix_of_simplex hμ hM hh_nn hξ.1 hξ.2
  have hd : ∀ s, 0 ≤ s → HasDerivAt X
      (Matrix.kolmogorovDrift (fun ξ ↦ partitionRateMatrix μ M h (fun π ↦ ξ π)) (X s)) s :=
    fun s hs ↦ (hX_deriv s hs).congr_deriv (by
      ext π; simp [Matrix.kolmogorovDrift_apply, Matrix.vecMul, dotProduct])
  rw [moranPartitionFlow_def]
  exact Matrix.eq_nonlinearMarkovFlow_of_hasDerivAt hG hLip hη₀ hX0 hX_mem hd ht

/-- Uniqueness of simplex trajectories solving the nonlinear Kolmogorov ODE on `[0, ∞)` under
`HasDerivWithinAt ... (Set.Ici 0)`. -/
theorem eq_moranPartitionFlow_of_hasDerivWithinAt {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {X : ℝ → EuclideanSpace ℝ (AllelicPartition N)} (hX0 : X 0 = η₀)
    (hX_mem : ∀ t, 0 ≤ t → (∀ π, 0 ≤ X t π) ∧ ∑ π, X t π = 1)
    (hX_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt X
      (WithLp.toLp 2 ((X t).ofLp ᵥ* partitionRateMatrix μ M h (fun π ↦ X t π))) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : X t = moranPartitionFlow μ M h η₀ t := by
  obtain ⟨L_drift, hLip0⟩ :=
    exists_lipschitzOnWith_kolmogorovDrift_partitionRateMatrix μ M hh_lip
  obtain ⟨L_d, hLip⟩ := lipschitzOnWith_kolmogorovPartitionDrift μ M hh_lip
  have hG : ∀ ξ : EuclideanSpace ℝ (AllelicPartition N),
      (∀ π, 0 ≤ ξ π) ∧ ∑ π, ξ π = 1 →
        (partitionRateMatrix μ M h (fun π ↦ ξ π)).IsMarkovGenerator :=
    fun _ hξ ↦ isMarkovGenerator_partitionRateMatrix_of_simplex hμ hM hh_nn hξ.1 hξ.2
  have hX_cont : ContinuousOn X (Set.Icc 0 t) := fun s hs ↦
    (hX_deriv s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
  have hX_deriv_eq (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt X (kolmogorovPartitionDrift μ M h (X s)) (Set.Ici 0) s :=
    (hX_deriv s hs).congr_deriv (by
      ext π; rw [kolmogorovPartitionDrift_apply]; simp [Matrix.vecMul, dotProduct])
  have hX_sol : ∀ s ∈ Set.Icc (0 : ℝ) t,
      X s = η₀ + ∫ u in (0 : ℝ)..s, kolmogorovPartitionDrift μ M h (X u) := fun s hs ↦ by
    have hcont_f : ContinuousOn (fun u ↦ kolmogorovPartitionDrift μ M h (X u)) (Set.Icc 0 s) :=
      hLip.continuousOn.comp (hX_cont.mono (Set.Icc_subset_Icc_right hs.2))
        fun u hu ↦ hX_mem u hu.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1
      (hX_cont.mono (Set.Icc_subset_Icc_right hs.2))
      (fun u hu ↦ (hX_deriv_eq u hu.1.le).mono fun _ hz ↦ (hu.1.trans hz).le)
      (hcont_f.intervalIntegrable_of_Icc hs.1)
    rw [hftc, hX0]; abel
  rw [moranPartitionFlow_def]
  exact (Matrix.eqOn_nonlinearMarkovFlow_of_eq_integral hG hLip0 hη₀ ht hX_cont
    (fun s hs ↦ hX_mem s hs.1) fun s hs ↦ by
      rw [hX_sol s hs]; congr 1
      exact intervalIntegral.integral_congr fun u _ ↦
        kolmogorovPartitionDrift_def μ M h (X u)) ⟨ht, le_rfl⟩

/-- `C¹` (`ContDiffOn ℝ 1`) specialization of `eq_moranPartitionFlow_of_hasDerivAt` with zero
auxiliary Lipschitz binder. -/
theorem eq_moranPartitionFlow_of_contDiffOn {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh : ContDiffOn ℝ 1 h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {X : ℝ → EuclideanSpace ℝ (AllelicPartition N)} (hX0 : X 0 = η₀)
    (hX_mem : ∀ t, 0 ≤ t → (∀ π, 0 ≤ X t π) ∧ ∑ π, X t π = 1)
    (hX_deriv : ∀ t, 0 ≤ t → HasDerivAt X
      (WithLp.toLp 2 ((X t).ofLp ᵥ* partitionRateMatrix μ M h (fun π ↦ X t π))) t)
    {t : ℝ} (ht : 0 ≤ t) : X t = moranPartitionFlow μ M h η₀ t := by
  obtain ⟨_, hK⟩ := exists_lipschitzOnWith_of_contDiffOn_Icc hh
  exact eq_moranPartitionFlow_of_hasDerivAt hμ hM hK hh_nn hη₀ hX0 hX_mem hX_deriv ht

private lemma abs_proximityDrift_sub_le {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    {h : ℝ → ℝ} {K : ℝ≥0} (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1))
    (hh_bdd : BddAbove ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1)) :
    ∃ L_prox : ℝ, 0 ≤ L_prox ∧
      ∀ {P₁ P₂ : Matrix (Fin N) (Fin N) ℝ},
        (∀ i j, P₁ i j ∈ Set.Icc (0 : ℝ) 1) → (∀ i j, P₂ i j ∈ Set.Icc (0 : ℝ) 1) →
        ∑ i : Fin N, ∑ j : Fin N, |proximityDrift μ M h P₁ i j - proximityDrift μ M h P₂ i j| ≤
          L_prox * ∑ i : Fin N, ∑ j : Fin N, |P₁ i j - P₂ i j| := by
  let C_h : ℝ := max (sSup ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1)) 0
  have hC_nn : 0 ≤ C_h := le_max_right _ _
  have hh_le (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : |h x| ≤ C_h :=
    (le_csSup hh_bdd ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  let B_M : ℝ := ∑ a : Fin N, ∑ b : Fin N, |M a b|
  have hBM_nn : 0 ≤ B_M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM_le (a b : Fin N) : |M a b| ≤ B_M :=
    (Finset.single_le_sum (fun x _ ↦ abs_nonneg (M a x)) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (fun y _ ↦ Finset.sum_nonneg fun x _ ↦ abs_nonneg (M y x))
        (Finset.mem_univ a))
  let L_ij : ℝ := 2 * (N : ℝ) * B_M * ((K : ℝ) + C_h) +
    2 * (N : ℝ) * B_M * ((K : ℝ) + C_h) + 2 * |μ|
  have hL_ij_nn : 0 ≤ L_ij := by positivity
  refine ⟨(N : ℝ) ^ 2 * L_ij, by positivity, fun {P₁ P₂} hP₁ hP₂ ↦ ?_⟩
  let S₁ : ℝ := ∑ a : Fin N, ∑ b : Fin N, |P₁ a b - P₂ a b|
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hP_diff (a b : Fin N) : |P₁ a b - P₂ a b| ≤ S₁ :=
    (Finset.single_le_sum (fun x _ ↦ abs_nonneg (P₁ a x - P₂ a x)) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (fun y _ ↦ Finset.sum_nonneg fun x _ ↦ abs_nonneg (P₁ y x - P₂ y x))
        (Finset.mem_univ a))
  have hh_diff (a b : Fin N) : |h (P₁ a b) - h (P₂ a b)| ≤ (K : ℝ) * |P₁ a b - P₂ a b| := by
    simpa only [Real.dist_eq] using hh_lip.dist_le_mul (P₁ a b) (hP₁ a b) (P₂ a b) (hP₂ a b)
  have hprod_le (u₁ u₂ v₁ v₂ : ℝ) (hu : |u₁| ≤ C_h) (hv : |v₂| ≤ 1)
      (hdu : |u₁ - u₂| ≤ (K : ℝ) * S₁) (hdv : |v₁ - v₂| ≤ S₁) :
      |u₁ * v₁ - u₂ * v₂| ≤ (C_h + (K : ℝ)) * S₁ := by
    rw [show u₁ * v₁ - u₂ * v₂ = u₁ * (v₁ - v₂) + (u₁ - u₂) * v₂ by ring]
    calc |u₁ * (v₁ - v₂) + (u₁ - u₂) * v₂|
        ≤ |u₁| * |v₁ - v₂| + |u₁ - u₂| * |v₂| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ C_h * S₁ + (K : ℝ) * S₁ * 1 :=
          add_le_add (mul_le_mul hu hdv (abs_nonneg _) hC_nn)
            (mul_le_mul hdu hv (abs_nonneg _) (by positivity))
      _ = (C_h + (K : ℝ)) * S₁ := by ring
  have hterm (i j : Fin N) : |proximityDrift μ M h P₁ i j - proximityDrift μ M h P₂ i j| ≤
      L_ij * S₁ := by
    by_cases hij : i = j
    · subst hij; simp only [proximityDrift_diag, sub_self, abs_zero]; positivity
    · rw [proximityDrift_of_ne μ M h P₁ hij, proximityDrift_of_ne μ M h P₂ hij]
      have h1 : |(∑ k : Fin N, (M k i * h (P₁ k i) * P₁ k j + M k j * h (P₁ k j) * P₁ k i)) -
          (∑ k : Fin N, (M k i * h (P₂ k i) * P₂ k j + M k j * h (P₂ k j) * P₂ k i))| ≤
          2 * (N : ℝ) * B_M * ((K : ℝ) + C_h) * S₁ := by
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ k : Fin N, |M k i * h (P₁ k i) * P₁ k j + M k j * h (P₁ k j) * P₁ k i -
              (M k i * h (P₂ k i) * P₂ k j + M k j * h (P₂ k j) * P₂ k i)|
            ≤ ∑ _k : Fin N, 2 * B_M * ((K : ℝ) + C_h) * S₁ := Finset.sum_le_sum fun k _ ↦ by
              rw [show M k i * h (P₁ k i) * P₁ k j + M k j * h (P₁ k j) * P₁ k i -
                  (M k i * h (P₂ k i) * P₂ k j + M k j * h (P₂ k j) * P₂ k i) =
                  M k i * (h (P₁ k i) * P₁ k j - h (P₂ k i) * P₂ k j) +
                    M k j * (h (P₁ k j) * P₁ k i - h (P₂ k j) * P₂ k i) by ring]
              have ha := hprod_le (h (P₁ k i)) (h (P₂ k i)) (P₁ k j) (P₂ k j)
                (hh_le _ (hP₁ k i)) (by rw [abs_of_nonneg (hP₂ k j).1]; exact (hP₂ k j).2)
                ((hh_diff k i).trans
                  (mul_le_mul_of_nonneg_left (hP_diff k i) (NNReal.coe_nonneg K)))
                (hP_diff k j)
              have hb := hprod_le (h (P₁ k j)) (h (P₂ k j)) (P₁ k i) (P₂ k i)
                (hh_le _ (hP₁ k j)) (by rw [abs_of_nonneg (hP₂ k i).1]; exact (hP₂ k i).2)
                ((hh_diff k j).trans
                  (mul_le_mul_of_nonneg_left (hP_diff k j) (NNReal.coe_nonneg K)))
                (hP_diff k i)
              calc |M k i * (h (P₁ k i) * P₁ k j - h (P₂ k i) * P₂ k j) +
                    M k j * (h (P₁ k j) * P₁ k i - h (P₂ k j) * P₂ k i)|
                  ≤ |M k i| * |h (P₁ k i) * P₁ k j - h (P₂ k i) * P₂ k j| +
                      |M k j| * |h (P₁ k j) * P₁ k i - h (P₂ k j) * P₂ k i| :=
                    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
                _ ≤ B_M * ((C_h + (K : ℝ)) * S₁) + B_M * ((C_h + (K : ℝ)) * S₁) :=
                    add_le_add (mul_le_mul (hM_le k i) ha (abs_nonneg _) hBM_nn)
                      (mul_le_mul (hM_le k j) hb (abs_nonneg _) hBM_nn)
                _ = 2 * B_M * ((K : ℝ) + C_h) * S₁ := by ring
          _ = 2 * (N : ℝ) * B_M * ((K : ℝ) + C_h) * S₁ := by simp; ring
      have h2_id : P₁ i j * ((∑ k : Fin N, (M k i * h (P₁ k i) + M k j * h (P₁ k j))) + 2 * μ) -
          P₂ i j * ((∑ k : Fin N, (M k i * h (P₂ k i) + M k j * h (P₂ k j))) + 2 * μ) =
          (∑ k : Fin N, (M k i * (h (P₁ k i) * P₁ i j - h (P₂ k i) * P₂ i j) +
            M k j * (h (P₁ k j) * P₁ i j - h (P₂ k j) * P₂ i j))) +
            (2 * μ) * (P₁ i j - P₂ i j) := by
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        have h1a : (∑ k : Fin N, P₁ i j * (M k i * h (P₁ k i))) -
            ∑ k : Fin N, P₂ i j * (M k i * h (P₂ k i)) =
            ∑ k : Fin N, M k i * (h (P₁ k i) * P₁ i j - h (P₂ k i) * P₂ i j) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        have h1b : (∑ k : Fin N, P₁ i j * (M k j * h (P₁ k j))) -
            ∑ k : Fin N, P₂ i j * (M k j * h (P₂ k j)) =
            ∑ k : Fin N, M k j * (h (P₁ k j) * P₁ i j - h (P₂ k j) * P₂ i j) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        have hadd :
            (∑ k : Fin N, M k i * (h (P₁ k i) * P₁ i j - h (P₂ k i) * P₂ i j)) +
              (∑ k : Fin N, M k j * (h (P₁ k j) * P₁ i j - h (P₂ k j) * P₂ i j)) =
            ∑ k : Fin N, (M k i * (h (P₁ k i) * P₁ i j - h (P₂ k i) * P₂ i j) +
              M k j * (h (P₁ k j) * P₁ i j - h (P₂ k j) * P₂ i j)) := by
          rw [← Finset.sum_add_distrib]
        calc (∑ k : Fin N, P₁ i j * (M k i * h (P₁ k i))) +
              (∑ k : Fin N, P₁ i j * (M k j * h (P₁ k j))) + P₁ i j * (2 * μ) -
              ((∑ k : Fin N, P₂ i j * (M k i * h (P₂ k i))) +
                (∑ k : Fin N, P₂ i j * (M k j * h (P₂ k j))) + P₂ i j * (2 * μ))
            = ((∑ k : Fin N, P₁ i j * (M k i * h (P₁ k i))) -
                ∑ k : Fin N, P₂ i j * (M k i * h (P₂ k i))) +
              ((∑ k : Fin N, P₁ i j * (M k j * h (P₁ k j))) -
                ∑ k : Fin N, P₂ i j * (M k j * h (P₂ k j))) +
              (2 * μ) * (P₁ i j - P₂ i j) := by ring
          _ = (∑ k : Fin N, M k i * (h (P₁ k i) * P₁ i j - h (P₂ k i) * P₂ i j)) +
              (∑ k : Fin N, M k j * (h (P₁ k j) * P₁ i j - h (P₂ k j) * P₂ i j)) +
              (2 * μ) * (P₁ i j - P₂ i j) := by rw [h1a, h1b]
          _ = _ := by rw [hadd]
      have h2 : |P₁ i j * ((∑ k : Fin N, (M k i * h (P₁ k i) + M k j * h (P₁ k j))) + 2 * μ) -
          P₂ i j * ((∑ k : Fin N, (M k i * h (P₂ k i) + M k j * h (P₂ k j))) + 2 * μ)| ≤
          (2 * (N : ℝ) * B_M * ((K : ℝ) + C_h) + 2 * |μ|) * S₁ := by
        have hsum_le : |∑ k : Fin N, (M k i * (h (P₁ k i) * P₁ i j - h (P₂ k i) * P₂ i j) +
            M k j * (h (P₁ k j) * P₁ i j - h (P₂ k j) * P₂ i j))| ≤
            2 * (N : ℝ) * B_M * ((K : ℝ) + C_h) * S₁ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ k : Fin N, |M k i * (h (P₁ k i) * P₁ i j - h (P₂ k i) * P₂ i j) +
                M k j * (h (P₁ k j) * P₁ i j - h (P₂ k j) * P₂ i j)|
              ≤ ∑ _k : Fin N, 2 * B_M * ((K : ℝ) + C_h) * S₁ := Finset.sum_le_sum fun k _ ↦ by
                have ha := hprod_le (h (P₁ k i)) (h (P₂ k i)) (P₁ i j) (P₂ i j)
                  (hh_le _ (hP₁ k i)) (by rw [abs_of_nonneg (hP₂ i j).1]; exact (hP₂ i j).2)
                  ((hh_diff k i).trans
                    (mul_le_mul_of_nonneg_left (hP_diff k i) (NNReal.coe_nonneg K)))
                  (hP_diff i j)
                have hb := hprod_le (h (P₁ k j)) (h (P₂ k j)) (P₁ i j) (P₂ i j)
                  (hh_le _ (hP₁ k j)) (by rw [abs_of_nonneg (hP₂ i j).1]; exact (hP₂ i j).2)
                  ((hh_diff k j).trans
                    (mul_le_mul_of_nonneg_left (hP_diff k j) (NNReal.coe_nonneg K)))
                  (hP_diff i j)
                calc |M k i * (h (P₁ k i) * P₁ i j - h (P₂ k i) * P₂ i j) +
                      M k j * (h (P₁ k j) * P₁ i j - h (P₂ k j) * P₂ i j)|
                    ≤ |M k i| * |h (P₁ k i) * P₁ i j - h (P₂ k i) * P₂ i j| +
                        |M k j| * |h (P₁ k j) * P₁ i j - h (P₂ k j) * P₂ i j| :=
                      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
                  _ ≤ B_M * ((C_h + (K : ℝ)) * S₁) + B_M * ((C_h + (K : ℝ)) * S₁) :=
                      add_le_add (mul_le_mul (hM_le k i) ha (abs_nonneg _) hBM_nn)
                        (mul_le_mul (hM_le k j) hb (abs_nonneg _) hBM_nn)
                  _ = 2 * B_M * ((K : ℝ) + C_h) * S₁ := by ring
            _ = 2 * (N : ℝ) * B_M * ((K : ℝ) + C_h) * S₁ := by simp; ring
        have hmu_le : |(2 * μ) * (P₁ i j - P₂ i j)| ≤ 2 * |μ| * S₁ := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left (hP_diff i j) (by positivity)
        rw [h2_id]
        exact (abs_add_le _ _).trans ((add_le_add hsum_le hmu_le).trans_eq (by ring))
      rw [show (∑ k : Fin N, (M k i * h (P₁ k i) * P₁ k j + M k j * h (P₁ k j) * P₁ k i)) -
          P₁ i j * ((∑ k : Fin N, (M k i * h (P₁ k i) + M k j * h (P₁ k j))) + 2 * μ) -
          ((∑ k : Fin N, (M k i * h (P₂ k i) * P₂ k j + M k j * h (P₂ k j) * P₂ k i)) -
            P₂ i j * ((∑ k : Fin N, (M k i * h (P₂ k i) + M k j * h (P₂ k j))) + 2 * μ)) =
          ((∑ k : Fin N, (M k i * h (P₁ k i) * P₁ k j + M k j * h (P₁ k j) * P₁ k i)) -
            (∑ k : Fin N, (M k i * h (P₂ k i) * P₂ k j + M k j * h (P₂ k j) * P₂ k i))) -
          (P₁ i j * ((∑ k : Fin N, (M k i * h (P₁ k i) + M k j * h (P₁ k j))) + 2 * μ) -
            P₂ i j * ((∑ k : Fin N, (M k i * h (P₂ k i) + M k j * h (P₂ k j))) + 2 * μ)) by ring]
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [L_ij]; ring))
  calc ∑ i : Fin N, ∑ j : Fin N, |proximityDrift μ M h P₁ i j - proximityDrift μ M h P₂ i j|
      ≤ ∑ _i : Fin N, ∑ _j : Fin N, L_ij * S₁ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = (N : ℝ) ^ 2 * L_ij * S₁ := by simp; ring

/-- Uniqueness of `[0, 1]`-valued solutions to the master proximity ODE on `[0, ∞)`. -/
theorem eq_of_hasDerivWithinAt_proximityDrift {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {K : ℝ≥0} (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1))
    {P₁ P₂ : ℝ → Matrix (Fin N) (Fin N) ℝ} (hP0 : ∀ i j, P₁ 0 i j = P₂ 0 i j)
    (hP₁_mem : ∀ t, 0 ≤ t → ∀ i j, P₁ t i j ∈ Set.Icc (0 : ℝ) 1)
    (hP₂_mem : ∀ t, 0 ≤ t → ∀ i j, P₂ t i j ∈ Set.Icc (0 : ℝ) 1)
    (hP₁_deriv : ∀ t, 0 ≤ t → ∀ i j,
      HasDerivWithinAt (fun u ↦ P₁ u i j) (proximityDrift μ M h (P₁ t) i j) (Set.Ici 0) t)
    (hP₂_deriv : ∀ t, 0 ≤ t → ∀ i j,
      HasDerivWithinAt (fun u ↦ P₂ u i j) (proximityDrift μ M h (P₂ t) i j) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : P₁ t = P₂ t := by
  have hh_bdd := bddAbove_abs_image_Icc_of_lipschitzOnWith hh_lip
  obtain ⟨L_prox, hL_nn, hL_bound⟩ := abs_proximityDrift_sub_le μ M hh_lip hh_bdd
  have hcont₁ (i j : Fin N) : ContinuousOn (fun u ↦ P₁ u i j) (Set.Icc 0 t) := fun s hs ↦
    (hP₁_deriv s hs.1 i j).continuousWithinAt.mono Set.Icc_subset_Ici_self
  have hcont₂ (i j : Fin N) : ContinuousOn (fun u ↦ P₂ u i j) (Set.Icc 0 t) := fun s hs ↦
    (hP₂_deriv s hs.1 i j).continuousWithinAt.mono Set.Icc_subset_Ici_self
  have hdrift_cont (P : ℝ → Matrix (Fin N) (Fin N) ℝ)
      (hc : ∀ i j, ContinuousOn (fun u ↦ P u i j) (Set.Icc 0 t))
      (hm : ∀ s, 0 ≤ s → ∀ i j, P s i j ∈ Set.Icc (0 : ℝ) 1) (i j : Fin N) :
      ContinuousOn (fun u ↦ proximityDrift μ M h (P u) i j) (Set.Icc 0 t) := by
    by_cases hij : i = j
    · subst hij; simp only [proximityDrift_diag]; exact continuousOn_const
    · simp_rw [proximityDrift_of_ne μ M h _ hij]
      have hhc (a b : Fin N) : ContinuousOn (fun u ↦ h (P u a b)) (Set.Icc 0 t) :=
        hh_lip.continuousOn.comp (hc a b) fun u hu ↦ hm u hu.1 a b
      refine ContinuousOn.sub
        (continuousOn_finsetSum _ fun k _ ↦
          ((continuousOn_const.mul (hhc k i)).mul (hc k j)).add
            ((continuousOn_const.mul (hhc k j)).mul (hc k i)))
        ((hc i j).mul ((continuousOn_finsetSum _ fun k _ ↦
          (continuousOn_const.mul (hhc k i)).add (continuousOn_const.mul (hhc k j))).add
          continuousOn_const))
  have hc₁ := hdrift_cont P₁ hcont₁ hP₁_mem
  have hc₂ := hdrift_cont P₂ hcont₂ hP₂_mem
  have hsub_int (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) t) (i j : Fin N) :
      P₁ s i j - P₂ s i j =
        ∫ u in (0 : ℝ)..s,
          (proximityDrift μ M h (P₁ u) i j - proximityDrift μ M h (P₂ u) i j) := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1
      ((hcont₁ i j).mono (Set.Icc_subset_Icc_right hs.2))
      (fun u hu ↦ (hP₁_deriv u hu.1.le i j).mono fun _ hz ↦ (hu.1.trans hz).le)
      (((hc₁ i j).mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
    have h2 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1
      ((hcont₂ i j).mono (Set.Icc_subset_Icc_right hs.2))
      (fun u hu ↦ (hP₂_deriv u hu.1.le i j).mono fun _ hz ↦ (hu.1.trans hz).le)
      (((hc₂ i j).mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
    have hi1 : IntervalIntegrable (fun u ↦ proximityDrift μ M h (P₁ u) i j) volume 0 s :=
      ((hc₁ i j).mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
    have hi2 : IntervalIntegrable (fun u ↦ proximityDrift μ M h (P₂ u) i j) volume 0 s :=
      ((hc₂ i j).mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
    rw [intervalIntegral.integral_sub hi1 hi2, h1, h2, hP0 i j]
    ring
  let φ : ℝ → ℝ := fun s ↦ ∑ i : Fin N, ∑ j : Fin N, |P₁ s i j - P₂ s i j|
  have hφ_cont : ContinuousOn φ (Set.Icc 0 t) :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      ((hcont₁ i j).sub (hcont₂ i j)).abs
  have hgr : ∀ s ∈ Set.Icc (0 : ℝ) t, φ s ≤ 0 + L_prox * ∫ u in (0 : ℝ)..s, φ u := by
    intro s hs
    have hi_diff (i j : Fin N) :
        IntervalIntegrable (fun u ↦ proximityDrift μ M h (P₁ u) i j -
          proximityDrift μ M h (P₂ u) i j) volume 0 s :=
      ((hc₁ i j).sub (hc₂ i j)).mono (Set.Icc_subset_Icc_right hs.2) |>.intervalIntegrable_of_Icc
        hs.1
    have hcoord (i j : Fin N) : |P₁ s i j - P₂ s i j| ≤
        ∫ u in (0 : ℝ)..s, |proximityDrift μ M h (P₁ u) i j - proximityDrift μ M h (P₂ u) i j| := by
      rw [hsub_int s hs i j]
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.abs_integral_le_integral_abs
          (f := fun u ↦ proximityDrift μ M h (P₁ u) i j - proximityDrift μ M h (P₂ u) i j) hs.1
    have hsum_int :
        (∑ i : Fin N, ∑ j : Fin N,
          ∫ u in (0 : ℝ)..s,
            |proximityDrift μ M h (P₁ u) i j - proximityDrift μ M h (P₂ u) i j|) =
        ∫ u in (0 : ℝ)..s,
          ∑ i : Fin N, ∑ j : Fin N,
            |proximityDrift μ M h (P₁ u) i j - proximityDrift μ M h (P₂ u) i j| := by
      let g : Fin N → Fin N → ℝ → ℝ := fun i j u ↦
        |proximityDrift μ M h (P₁ u) i j - proximityDrift μ M h (P₂ u) i j|
      have hinner (i : Fin N) :
          (∑ j : Fin N, ∫ u in (0 : ℝ)..s, g i j u) =
          ∫ u in (0 : ℝ)..s, ∑ j : Fin N, g i j u :=
        (intervalIntegral.integral_finsetSum (f := g i) fun j _ ↦ (hi_diff i j).abs).symm
      simp_rw [g] at hinner
      simp_rw [hinner]
      refine (intervalIntegral.integral_finsetSum (f := fun i u ↦ ∑ j : Fin N, g i j u)
        fun i _ ↦ ?_).symm
      convert IntervalIntegrable.sum (f := g i) Finset.univ fun j _ ↦ (hi_diff i j).abs using 1
      funext u; simp [Finset.sum_apply]
    have hsum_ii : IntervalIntegrable (fun u ↦ ∑ i : Fin N, ∑ j : Fin N,
        |proximityDrift μ M h (P₁ u) i j - proximityDrift μ M h (P₂ u) i j|) volume 0 s := by
      convert IntervalIntegrable.sum (f := fun i u ↦ ∑ j : Fin N,
          |proximityDrift μ M h (P₁ u) i j - proximityDrift μ M h (P₂ u) i j|) Finset.univ
        fun i _ ↦ ?_ using 1
      · funext u; simp [Finset.sum_apply]
      · convert IntervalIntegrable.sum (f := fun j u ↦
            |proximityDrift μ M h (P₁ u) i j - proximityDrift μ M h (P₂ u) i j|) Finset.univ
          fun j _ ↦ (hi_diff i j).abs using 1
        funext u; simp [Finset.sum_apply]
    have hφ_ii : IntervalIntegrable (fun u ↦ L_prox * φ u) volume 0 s :=
      (continuousOn_const.mul
        (hφ_cont.mono (Set.Icc_subset_Icc_right hs.2))).intervalIntegrable_of_Icc hs.1
    rw [zero_add]
    calc φ s ≤ ∑ i : Fin N, ∑ j : Fin N, ∫ u in (0 : ℝ)..s,
            |proximityDrift μ M h (P₁ u) i j - proximityDrift μ M h (P₂ u) i j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcoord i j
      _ = ∫ u in (0 : ℝ)..s, ∑ i : Fin N, ∑ j : Fin N,
            |proximityDrift μ M h (P₁ u) i j - proximityDrift μ M h (P₂ u) i j| := hsum_int
      _ ≤ ∫ u in (0 : ℝ)..s, L_prox * φ u :=
          intervalIntegral.integral_mono_on hs.1 hsum_ii hφ_ii fun u hu ↦
            hL_bound (hP₁_mem u hu.1) (hP₂_mem u hu.1)
      _ = L_prox * ∫ u in (0 : ℝ)..s, φ u := intervalIntegral.integral_const_mul _ _
  have hφ_le := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hL_nn hgr t ⟨ht, le_rfl⟩
  rw [zero_mul] at hφ_le
  have hφ_zero : φ t = 0 := le_antisymm hφ_le
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  ext i j
  have hij_le : |P₁ t i j - P₂ t i j| ≤ 0 := hφ_zero ▸
    (Finset.single_le_sum (fun x _ ↦ abs_nonneg (P₁ t i x - P₂ t i x)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun y _ ↦ Finset.sum_nonneg fun x _ ↦ abs_nonneg (P₁ t y x - P₂ t y x))
        (Finset.mem_univ i))
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hij_le)

/-- Two-sided `HasDerivAt` version of `eq_of_hasDerivWithinAt_proximityDrift`. -/
theorem eq_of_hasDerivAt_proximityDrift {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {K : ℝ≥0} (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1))
    {P₁ P₂ : ℝ → Matrix (Fin N) (Fin N) ℝ} (hP0 : ∀ i j, P₁ 0 i j = P₂ 0 i j)
    (hP₁_mem : ∀ t, 0 ≤ t → ∀ i j, P₁ t i j ∈ Set.Icc (0 : ℝ) 1)
    (hP₂_mem : ∀ t, 0 ≤ t → ∀ i j, P₂ t i j ∈ Set.Icc (0 : ℝ) 1)
    (hP₁_deriv : ∀ t, 0 ≤ t → ∀ i j,
      HasDerivAt (fun u ↦ P₁ u i j) (proximityDrift μ M h (P₁ t) i j) t)
    (hP₂_deriv : ∀ t, 0 ≤ t → ∀ i j,
      HasDerivAt (fun u ↦ P₂ u i j) (proximityDrift μ M h (P₂ t) i j) t)
    {t : ℝ} (ht : 0 ≤ t) : P₁ t = P₂ t :=
  eq_of_hasDerivWithinAt_proximityDrift hh_lip hP0 hP₁_mem hP₂_mem
    (fun s hs i j ↦ (hP₁_deriv s hs i j).hasDerivWithinAt)
    (fun s hs i j ↦ (hP₂_deriv s hs i j).hasDerivWithinAt) ht

/-- Uniqueness of `[0, 1]`-valued solutions to the master proximity ODE with initial value equal
to `moranProximityFlow μ M h η₀ 0`. -/
theorem eq_moranProximityFlow_of_hasDerivWithinAt {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1))
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {P : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hP0 : ∀ i j, P 0 i j = moranProximityFlow μ M h η₀ 0 i j)
    (hP_mem : ∀ t, 0 ≤ t → ∀ i j, P t i j ∈ Set.Icc (0 : ℝ) 1)
    (hP_deriv : ∀ t, 0 ≤ t → ∀ i j,
      HasDerivWithinAt (fun u ↦ P u i j) (proximityDrift μ M h (P t) i j) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : P t = moranProximityFlow μ M h η₀ t :=
  eq_of_hasDerivWithinAt_proximityDrift hh_lip hP0 hP_mem
    (fun _ hs a b ↦ moranProximityFlow_mem_Icc hμ hM hh_lip hh_nn hη₀ hs a b)
    hP_deriv (fun _ hs a b ↦ hasDerivWithinAt_moranProximityFlow hμ hM hh_lip hh_nn hη₀ hs a b) ht

/-- Two-sided `HasDerivAt` version of `eq_moranProximityFlow_of_hasDerivWithinAt`. -/
theorem eq_moranProximityFlow_of_hasDerivAt {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1))
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {P : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hP0 : ∀ i j, P 0 i j = moranProximityFlow μ M h η₀ 0 i j)
    (hP_mem : ∀ t, 0 ≤ t → ∀ i j, P t i j ∈ Set.Icc (0 : ℝ) 1)
    (hP_deriv : ∀ t, 0 ≤ t → ∀ i j,
      HasDerivAt (fun u ↦ P u i j) (proximityDrift μ M h (P t) i j) t)
    {t : ℝ} (ht : 0 ≤ t) : P t = moranProximityFlow μ M h η₀ t :=
  eq_moranProximityFlow_of_hasDerivWithinAt hμ hM hh_lip hh_nn hη₀ hP0 hP_mem
    (fun s hs i j ↦ (hP_deriv s hs i j).hasDerivWithinAt) ht

/-- `C¹` (`ContDiffOn ℝ 1`) specialization of `eq_moranProximityFlow_of_hasDerivWithinAt` with zero
auxiliary Lipschitz binder. -/
theorem eq_moranProximityFlow_of_contDiffOn {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh : ContDiffOn ℝ 1 h (Set.Icc (0 : ℝ) 1))
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {P : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hP0 : ∀ i j, P 0 i j = moranProximityFlow μ M h η₀ 0 i j)
    (hP_mem : ∀ t, 0 ≤ t → ∀ i j, P t i j ∈ Set.Icc (0 : ℝ) 1)
    (hP_deriv : ∀ t, 0 ≤ t → ∀ i j,
      HasDerivWithinAt (fun u ↦ P u i j) (proximityDrift μ M h (P t) i j) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : P t = moranProximityFlow μ M h η₀ t := by
  obtain ⟨_, hK⟩ := exists_lipschitzOnWith_of_contDiffOn_Icc hh
  exact eq_moranProximityFlow_of_hasDerivWithinAt hμ hM hK hh_nn hη₀ hP0 hP_mem hP_deriv ht

end FlowUnificationAndODEUniqueness

/-! ### 2. Deterministic Skorokhod Limit Trajectories and Theorem `thm:conv-L` -/

section MeanFieldPartitionConvergence

private lemma isCadlag_moranPartitionFlow {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1) :
    Continuous (fun t : ℝ≥0 ↦ moranPartitionFlow μ M h η₀ (t : ℝ)) := by
  obtain ⟨_, hLip⟩ := lipschitzOnWith_kolmogorovPartitionDrift μ M hh_lip
  simpa only [kolmogorovSimplexFlow_eq_moranPartitionFlow] using
    continuous_kolmogorovSimplexFlow_nnreal hμ hM hh_nn hLip hη₀

/-- Deterministic limiting partition-frequency trajectory
`t ↦ moranPartitionFlow μ M h η₀ t` viewed in `SkorokhodSpace`. -/
noncomputable def moranPartitionSkorokhod {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N)) :
    SkorokhodSpace (EuclideanSpace ℝ (AllelicPartition N)) := by
  classical
  exact if hcont : Continuous (fun t : ℝ≥0 ↦ moranPartitionFlow μ M h η₀ (t : ℝ)) then
    SkorokhodSpace.ofContinuous ⟨fun t : ℝ≥0 ↦ moranPartitionFlow μ M h η₀ (t : ℝ), hcont⟩
  else
    SkorokhodSpace.const η₀

/-- Time evaluation of `moranPartitionSkorokhod` under explicit continuity on `[0, ∞)`. -/
@[simp, grind =] theorem moranPartitionSkorokhod_apply_of_continuous {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {η₀ : EuclideanSpace ℝ (AllelicPartition N)}
    (hc : Continuous (fun t : ℝ≥0 ↦ moranPartitionFlow μ M h η₀ (t : ℝ))) (t : ℝ≥0) :
    moranPartitionSkorokhod μ M h η₀ t = moranPartitionFlow μ M h η₀ (t : ℝ) := by
  classical
  simp only [moranPartitionSkorokhod, dite_eq_left hc, SkorokhodSpace.ofContinuous_apply,
    ContinuousMap.coe_mk]

/-- Time evaluation of `moranPartitionSkorokhod` when `moranPartitionFlow` is continuous on `[0, ∞)`
(in particular for every Lipschitz/C¹ `h ≥ 0` on `[0, 1]` and simplex `η₀`). -/
theorem moranPartitionSkorokhod_apply {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    (t : ℝ≥0) :
    moranPartitionSkorokhod μ M h η₀ t = moranPartitionFlow μ M h η₀ (t : ℝ) :=
  moranPartitionSkorokhod_apply_of_continuous
    (isCadlag_moranPartitionFlow hμ hM hh_lip hh_nn hη₀) t

/-- `C¹` time evaluation of `moranPartitionSkorokhod` with zero auxiliary Lipschitz binder. -/
theorem moranPartitionSkorokhod_apply_of_contDiffOn {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh : ContDiffOn ℝ 1 h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    (t : ℝ≥0) :
    moranPartitionSkorokhod μ M h η₀ t = moranPartitionFlow μ M h η₀ (t : ℝ) := by
  obtain ⟨_, hK⟩ := exists_lipschitzOnWith_of_contDiffOn_Icc hh
  exact moranPartitionSkorokhod_apply hμ hM hK hh_nn hη₀ t

/-- Deterministic limiting genetic-proximity trajectory
`t ↦ moranProximityFlow μ M h η₀ t` in `SkorokhodSpace (Fin N → Fin N → ℝ)`, defined as the
continuous linear pushforward of `moranPartitionSkorokhod`. -/
noncomputable def moranProximitySkorokhod {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N)) :
    SkorokhodSpace (Fin N → Fin N → ℝ) :=
  SkorokhodSpace.mapCLM (blockProbCLM N) (moranPartitionSkorokhod μ M h η₀)

/-- Pushforward relation defining `moranProximitySkorokhod` in terms of
`moranPartitionSkorokhod`. -/
theorem moranProximitySkorokhod_eq_mapCLM {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N)) :
    moranProximitySkorokhod μ M h η₀ =
      SkorokhodSpace.mapCLM (blockProbCLM N) (moranPartitionSkorokhod μ M h η₀) := by
  rfl

/-- Coordinate time evaluation of `moranProximitySkorokhod` under explicit continuity of
`moranPartitionFlow`. -/
@[simp, grind =] theorem moranProximitySkorokhod_apply_of_continuous {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {η₀ : EuclideanSpace ℝ (AllelicPartition N)}
    (hc : Continuous (fun t : ℝ≥0 ↦ moranPartitionFlow μ M h η₀ (t : ℝ)))
    (t : ℝ≥0) (i j : Fin N) :
    moranProximitySkorokhod μ M h η₀ t i j = moranProximityFlow μ M h η₀ (t : ℝ) i j := by
  rw [moranProximitySkorokhod_eq_mapCLM, SkorokhodSpace.mapCLM_apply,
    moranPartitionSkorokhod_apply_of_continuous hc t, blockProbCLM_moranPartitionFlow]

/-- Coordinate time evaluation of `moranProximitySkorokhod`. -/
theorem moranProximitySkorokhod_apply {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    (t : ℝ≥0) (i j : Fin N) :
    moranProximitySkorokhod μ M h η₀ t i j = moranProximityFlow μ M h η₀ (t : ℝ) i j :=
  moranProximitySkorokhod_apply_of_continuous
    (isCadlag_moranPartitionFlow hμ hM hh_lip hh_nn hη₀) t i j

/-- `C¹` coordinate time evaluation of `moranProximitySkorokhod`. -/
theorem moranProximitySkorokhod_apply_of_contDiffOn {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh : ContDiffOn ℝ 1 h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    (t : ℝ≥0) (i j : Fin N) :
    moranProximitySkorokhod μ M h η₀ t i j = moranProximityFlow μ M h η₀ (t : ℝ) i j := by
  obtain ⟨_, hK⟩ := exists_lipschitzOnWith_of_contDiffOn_Icc hh
  exact moranProximitySkorokhod_apply hμ hM hK hh_nn hη₀ t i j

/-- Uniform-in-time convergence in probability on every compact interval `[0, T]` of the empirical
partition frequency process `X^L` to `moranPartitionFlow μ M h η₀` whenever `X^L_0 → η₀` in
probability. -/
theorem tendsto_measure_exists_dist_empiricalFreq_ge {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {K_h : ℝ≥0} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hh_lip : LipschitzOnWith K_h h (Set.Icc (0 : ℝ) 1))
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    (ν : (L : ℕ) → LocusPartitions N L → ℝ)
    (hν_nn : ∀ L σ, 0 ≤ ν L σ) (hν_sum : ∀ L, ∑ σ, ν L σ = 1)
    (h_init : ∀ ε : ℝ, 0 < ε → Tendsto (fun L : ℕ ↦
      locusMeasure (ν L) (hν_nn L) (hν_sum L) μ M h hμ hM hh_nn
        (bddAbove_abs_image_Icc_of_lipschitzOnWith hh_lip)
        {ω : LocusSample N L | ε ≤ dist (empiricalFreqProcess N L 0 ω) η₀})
      atTop (𝓝 0))
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L : ℕ ↦
      locusMeasure (ν L) (hν_nn L) (hν_sum L) μ M h hμ hM hh_nn
        (bddAbove_abs_image_Icc_of_lipschitzOnWith hh_lip)
        {ω : LocusSample N L | ∃ t ≤ T,
          ε ≤ dist (empiricalFreqProcess N L t ω) (moranPartitionFlow μ M h η₀ (t : ℝ))})
      atTop (𝓝 0) := by
  have hh_bdd := bddAbove_abs_image_Icc_of_lipschitzOnWith hh_lip
  let C_h : ℝ := sSup ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1)
  have hh : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ C_h := fun x hx ↦
    ⟨hh_nn x hx, (le_abs_self (h x)).trans (le_csSup hh_bdd ⟨x, hx, rfl⟩)⟩
  obtain ⟨L_drift, hLip⟩ := lipschitzOnWith_kolmogorovPartitionDrift μ M hh_lip
  let C_T : ℝ := Real.exp ((L_drift : ℝ) * (T : ℝ))
  have hCT_pos : 0 < C_T := Real.exp_pos _
  let δ : ℝ := ε / (2 * C_T)
  have hδ_pos : 0 < δ := by positivity
  let K2 : ℝ := (1 + (L_drift : ℝ) * (T : ℝ) * C_T) ^ 2 *
    (4 * (T : ℝ) * ((Nat.bell N : ℝ) ^ 2 *
      ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h)))
  let A_L : (L : ℕ) → ℝ≥0∞ := fun L ↦ ENNReal.ofReal (K2 / (L : ℝ) / (ε / 2) ^ 2) +
    locusMeasure (ν L) (hν_nn L) (hν_sum L) μ M h hμ hM hh_nn hh_bdd
      {ω : LocusSample N L | δ ≤ dist (empiricalFreqProcess N L 0 ω) η₀}
  have hA_tend : Tendsto A_L atTop (𝓝 0) := by
    have hK_real : Tendsto (fun L : ℕ ↦ K2 / (L : ℝ) / (ε / 2) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun L : ℕ ↦ (K2 / (ε / 2) ^ 2) * (L : ℝ)⁻¹) atTop
          (𝓝 ((K2 / (ε / 2) ^ 2) * 0)) :=
        (tendsto_const_nhds (x := K2 / (ε / 2) ^ 2)).mul
          ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop)
      rw [mul_zero] at h1
      refine h1.congr fun L ↦ ?_
      ring
    have hK_enn :
        Tendsto (fun L : ℕ ↦ ENNReal.ofReal (K2 / (L : ℝ) / (ε / 2) ^ 2)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hK_real
    simpa only [zero_add] using hK_enn.add (h_init δ hδ_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA_tend
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL_pos : 0 < L := hL
  let P := locusMeasure (ν L) (hν_nn L) (hν_sum L) μ M h hμ hM hh_nn hh_bdd
  have hsub : {ω : LocusSample N L | ∃ t ≤ T,
      ε ≤ dist (empiricalFreqProcess N L t ω) (moranPartitionFlow μ M h η₀ (t : ℝ))} ⊆
      {ω : LocusSample N L | ∃ t ≤ T, ε / 2 ≤ dist (empiricalFreqProcess N L t ω)
        (kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t : ℝ))} ∪
      {ω : LocusSample N L | δ ≤ dist (empiricalFreqProcess N L 0 ω) η₀} := by
    rintro ω ⟨t, ht, hdist⟩
    by_cases h1 : ∃ t' ≤ T, ε / 2 ≤ dist (empiricalFreqProcess N L t' ω)
        (kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t' : ℝ))
    · exact Or.inl h1
    · right
      push Not at h1
      have h_t1 : dist (empiricalFreqProcess N L t ω)
          (kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t : ℝ)) < ε / 2 := h1 t ht
      have h_t2 : ε / 2 ≤ dist (kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t : ℝ))
          (moranPartitionFlow μ M h η₀ (t : ℝ)) := by
        have htri := dist_triangle (empiricalFreqProcess N L t ω)
          (kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t : ℝ))
          (moranPartitionFlow μ M h η₀ (t : ℝ))
        linarith
      rw [← kolmogorovSimplexFlow_eq_moranPartitionFlow] at h_t2
      have hmem0 : (∀ π, 0 ≤ empiricalFreqProcess N L 0 ω π) ∧
          ∑ π, empiricalFreqProcess N L 0 ω π = 1 := by
        rw [empiricalFreqProcess_def]
        exact empiricalFreqVec_mem_simplex hL_pos (locusProcess N L 0 ω)
      have hflow := norm_kolmogorovSimplexFlow_sub_le hμ hM hh_nn hLip hmem0 hη₀ t.2
      rw [← dist_eq_norm, ← dist_eq_norm] at hflow
      have hexp : Real.exp ((L_drift : ℝ) * (t : ℝ)) ≤ C_T :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht)
          (NNReal.coe_nonneg L_drift))
      have hle_CT : dist (kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t : ℝ))
          (kolmogorovSimplexFlow μ M h η₀ (t : ℝ)) ≤
          dist (empiricalFreqProcess N L 0 ω) η₀ * C_T :=
        hflow.trans (mul_le_mul_of_nonneg_left hexp dist_nonneg)
      have hmul : ε / 2 ≤ dist (empiricalFreqProcess N L 0 ω) η₀ * C_T := h_t2.trans hle_CT
      change δ ≤ dist (empiricalFreqProcess N L 0 ω) η₀
      rw [show δ = ε / 2 / C_T by dsimp only [δ]; ring, div_le_iff₀ hCT_pos]
      exact hmul
  have htail : P {ω : LocusSample N L | ∃ t ≤ T, ε / 2 ≤ dist (empiricalFreqProcess N L t ω)
        (kolmogorovSimplexFlow μ M h (empiricalFreqProcess N L 0 ω) (t : ℝ))} ≤
      ENNReal.ofReal (K2 / (L : ℝ) / (ε / 2) ^ 2) := by
    have hK2_eq : (1 + (L_drift : ℝ) * (T : ℝ) * Real.exp ((L_drift : ℝ) * (T : ℝ))) ^ 2 *
        (4 * (T : ℝ) * ((Nat.bell N : ℝ) ^ 2 *
          ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * C_h)) / (L : ℝ)) / (ε / 2) ^ 2 =
        K2 / (L : ℝ) / (ε / 2) ^ 2 := by
      dsimp only [K2, C_T]; ring
    rw [← hK2_eq]
    exact measure_exists_dist_empiricalFreqProcess_flow_ge_le hL_pos (ν L) (hν_nn L) (hν_sum L)
      hμ hM hh hh_bdd hLip T (half_pos hε)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_left htail _))

/-- Deterministic Portmanteau helper: if `X_L → x₀` uniformly on `[0, T]` in probability for all
`T ≥ 0`, then `X_L → x₀` in distribution in `SkorokhodSpace E`. -/
private theorem tendstoInDistribution_skorokhod_of_tendsto_measure_exists_ge
    {E : Type*} [PseudoMetricSpace E] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (i : ι) → Ω i → SkorokhodSpace E} (hX : ∀ i, AEMeasurable (X i) (P i))
    (x₀ : SkorokhodSpace E)
    (happrox : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun i ↦ P i {ω | ∃ t ≤ T, ε ≤ dist (X i ω t) (x₀ t)}) l (𝓝 0)) :
    TendstoInDistribution X l (fun _ : Ω' ↦ x₀) P P' where
  forall_aemeasurable := hX
  aemeasurable_limit := aemeasurable_const
  tendsto := by
    refine tendsto_of_forall_isClosed_limsup_le' fun F hF ↦ ?_
    change limsup (fun i ↦ ((P i).map (X i)) F) l ≤ (P'.map (fun _ : Ω' ↦ x₀)) F
    by_cases hx₀ : x₀ ∈ F
    · have hdir : (P'.map (fun _ : Ω' ↦ x₀)) F = 1 := by
        rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_apply' x₀ hF.measurableSet,
          Set.indicator_of_mem hx₀, Pi.one_apply]
      rw [hdir]
      exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun i ↦ prob_le_one)
    · have hdir : (P'.map (fun _ : Ω' ↦ x₀)) F = 0 := by
        rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_apply' x₀ hF.measurableSet,
          Set.indicator_of_notMem hx₀]
      rw [hdir]
      obtain ⟨T, ε, hε_pos, hnhds⟩ :=
        SkorokhodSpace.mem_nhds_iff.mp (hF.isOpen_compl.mem_nhds hx₀)
      have hsub (i : ι) : X i ⁻¹' F ⊆ {ω | ∃ t ≤ T, ε / 2 ≤ dist (X i ω t) (x₀ t)} := by
        intro ω hω
        have hnot : ¬ ∃ γ : SkorokhodSpace.TimeChange,
            SkorokhodSpace.skorokhodCostAt x₀ (X i ω) T γ < ε :=
          fun h ↦ (hnhds h) hω
        by_contra hall
        rw [Set.mem_ofPred] at hall
        push Not at hall
        refine hnot ⟨OrderIso.refl ℝ≥0, ?_⟩
        rw [SkorokhodSpace.skorokhodCostAt_lt_iff]
        refine ⟨by rw [SkorokhodSpace.timeDistortion_refl]; exact hε_pos, ?_⟩
        have hsup_le : SkorokhodSpace.distSupAt x₀ (X i ω) (OrderIso.refl ℝ≥0) T ≤ ε / 2 :=
          SkorokhodSpace.distSupAt_le fun t ht ↦ by
            rw [OrderIso.refl_apply, dist_comm]
            exact (hall t ht).le
        exact hsup_le.trans_lt (half_lt_self hε_pos)
      have hle (i : ι) :
          (P i).map (X i) F ≤ P i {ω | ∃ t ≤ T, ε / 2 ≤ dist (X i ω t) (x₀ t)} := by
        rw [Measure.map_apply_of_aemeasurable (hX i) hF.measurableSet]
        exact measure_mono (hsub i)
      refine (limsup_le_limsup (Eventually.of_forall hle)).trans ?_
      by_cases hl : l = ⊥
      · subst hl; simp
      · have : l.NeBot := ⟨hl⟩
        exact (happrox T (ε / 2) (half_pos hε_pos)).limsup_eq.le

/-- **Mean-field limit of the empirical allelic partition frequency process**: weak convergence in
`SkorokhodSpace` of `(X^L)_{L ≥ 1}` to the deterministic Kolmogorov ODE solution
`moranPartitionSkorokhod μ M h η₀`, whenever the initial empirical partition frequencies converge in
probability to `η₀`. -/
theorem tendstoInDistribution_empiricalFreqSkorokhod {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {K_h : ℝ≥0} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hh_lip : LipschitzOnWith K_h h (Set.Icc (0 : ℝ) 1))
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    (ν : (L : ℕ) → LocusPartitions N L → ℝ)
    (hν_nn : ∀ L σ, 0 ≤ ν L σ) (hν_sum : ∀ L, ∑ σ, ν L σ = 1)
    (h_init : ∀ ε : ℝ, 0 < ε → Tendsto (fun L : ℕ ↦
      locusMeasure (ν L) (hν_nn L) (hν_sum L) μ M h hμ hM hh_nn
        (bddAbove_abs_image_Icc_of_lipschitzOnWith hh_lip)
        {ω : LocusSample N L | ε ≤ dist (empiricalFreqProcess N L 0 ω) η₀})
      atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] :
    TendstoInDistribution (fun L : ℕ ↦ empiricalFreqSkorokhod N L) atTop
      (fun _ : Ω' ↦ moranPartitionSkorokhod μ M h η₀)
      (fun L : ℕ ↦ locusMeasure (ν L) (hν_nn L) (hν_sum L) μ M h hμ hM hh_nn
        (bddAbove_abs_image_Icc_of_lipschitzOnWith hh_lip))
      P' := by
  have hh_bdd := bddAbove_abs_image_Icc_of_lipschitzOnWith hh_lip
  refine tendstoInDistribution_skorokhod_of_tendsto_measure_exists_ge
    (fun L ↦ aemeasurable_empiricalFreqSkorokhod (ν L) (hν_nn L) (hν_sum L) μ M h hμ hM hh_nn
      hh_bdd)
    (moranPartitionSkorokhod μ M h η₀) fun T ε hε ↦ ?_
  have heq : (fun L : ℕ ↦ locusMeasure (ν L) (hν_nn L) (hν_sum L) μ M h hμ hM hh_nn hh_bdd
      {ω : LocusSample N L | ∃ t ≤ T,
        ε ≤ dist (empiricalFreqSkorokhod N L ω t) (moranPartitionSkorokhod μ M h η₀ t)}) =
      (fun L : ℕ ↦ locusMeasure (ν L) (hν_nn L) (hν_sum L) μ M h hμ hM hh_nn hh_bdd
        {ω : LocusSample N L | ∃ t ≤ T,
          ε ≤ dist (empiricalFreqProcess N L t ω) (moranPartitionFlow μ M h η₀ (t : ℝ))}) := by
    funext L
    simp only [empiricalFreqSkorokhod_apply, moranPartitionSkorokhod_apply hμ hM hh_lip hh_nn hη₀]
  rw [heq]
  exact tendsto_measure_exists_dist_empiricalFreq_ge hμ hM hh_nn hh_lip hη₀ ν hν_nn hν_sum
    h_init T hε

/-- `C¹` (`ContDiffOn ℝ 1 h (Set.Icc 0 1)`) specialization of
`tendstoInDistribution_empiricalFreqSkorokhod` with zero auxiliary Lipschitz or uniformization
binders. -/
theorem tendstoInDistribution_empiricalFreqSkorokhod_of_contDiffOn {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh : ContDiffOn ℝ 1 h (Set.Icc (0 : ℝ) 1))
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    (ν : (L : ℕ) → LocusPartitions N L → ℝ)
    (hν_nn : ∀ L σ, 0 ≤ ν L σ) (hν_sum : ∀ L, ∑ σ, ν L σ = 1)
    (h_init : ∀ ε : ℝ, 0 < ε → Tendsto (fun L : ℕ ↦
      locusMeasure (ν L) (hν_nn L) (hν_sum L) μ M h hμ hM hh_nn
        (bddAbove_abs_image_Icc_of_continuousOn hh.continuousOn)
        {ω : LocusSample N L | ε ≤ dist (empiricalFreqProcess N L 0 ω) η₀})
      atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] :
    TendstoInDistribution (fun L : ℕ ↦ empiricalFreqSkorokhod N L) atTop
      (fun _ : Ω' ↦ moranPartitionSkorokhod μ M h η₀)
      (fun L : ℕ ↦ locusMeasure (ν L) (hν_nn L) (hν_sum L) μ M h hμ hM hh_nn
        (bddAbove_abs_image_Icc_of_continuousOn hh.continuousOn))
      P' := by
  obtain ⟨_, hK⟩ := exists_lipschitzOnWith_of_contDiffOn_Icc hh
  simpa only using tendstoInDistribution_empiricalFreqSkorokhod hμ hM hh_nn hK hη₀ ν hν_nn hν_sum
    h_init P'

end MeanFieldPartitionConvergence

/-! ### 3. Independent Identically Distributed Initial Loci and `thm:conv-L` Specialization -/

section IidInitialLoci

/-- Product probability distribution on `LocusPartitions N L` assigning independent identical law
`η₀` across all `L` loci: `iidLocusInit L η₀ σ = ∏ K : Fin L, η₀ (σ K)`. -/
def iidLocusInit {N : ℕ} (L : ℕ) (η₀ : EuclideanSpace ℝ (AllelicPartition N))
    (σ : LocusPartitions N L) : ℝ :=
  ∏ K : Fin L, η₀ (σ K)

/-- Definitional expansion of `iidLocusInit`. -/
theorem iidLocusInit_def {N : ℕ} (L : ℕ) (η₀ : EuclideanSpace ℝ (AllelicPartition N))
    (σ : LocusPartitions N L) : iidLocusInit L η₀ σ = ∏ K : Fin L, η₀ (σ K) := by rfl

/-- Nonnegativity of `iidLocusInit` when `η₀` has nonnegative entries. -/
theorem iidLocusInit_nonneg {N : ℕ} (L : ℕ) {η₀ : EuclideanSpace ℝ (AllelicPartition N)}
    (hη₀ : ∀ π, 0 ≤ η₀ π) (σ : LocusPartitions N L) : 0 ≤ iidLocusInit L η₀ σ :=
  Finset.prod_nonneg fun K _ ↦ hη₀ (σ K)

/-- Normalization `∑ σ, iidLocusInit L η₀ σ = 1` when `∑ π, η₀ π = 1`. -/
theorem sum_iidLocusInit {N : ℕ} (L : ℕ) {η₀ : EuclideanSpace ℝ (AllelicPartition N)}
    (hη₀ : ∑ π, η₀ π = 1) : ∑ σ : LocusPartitions N L, iidLocusInit L η₀ σ = 1 := by
  simp only [iidLocusInit_def, ← Fintype.prod_sum, hη₀, Finset.prod_const_one]

private lemma sum_iidLocusInit_eval {N L : ℕ} {η₀ : EuclideanSpace ℝ (AllelicPartition N)}
    (hη₀ : ∑ π, η₀ π = 1) (K : Fin L) (π : AllelicPartition N) :
    ∑ σ : LocusPartitions N L, iidLocusInit L η₀ σ * (if σ K = π then (1 : ℝ) else 0) = η₀ π := by
  classical
  let f : Fin L → AllelicPartition N → ℝ :=
    fun K' π' ↦ if K' = K then (if π' = π then η₀ π' else 0) else η₀ π'
  have hterm (σ : LocusPartitions N L) :
      iidLocusInit L η₀ σ * (if σ K = π then (1 : ℝ) else 0) = ∏ K' : Fin L, f K' (σ K') := by
    rw [iidLocusInit_def]
    by_cases hσ : σ K = π
    · simp only [hσ, ite_true, mul_one]
      refine Finset.prod_congr rfl fun K' _ ↦ ?_
      dsimp only [f]; split_ifs with hKK hπ'
      · rfl
      · exact absurd (hKK ▸ hσ) hπ'
      · rfl
    · simp only [hσ, ite_false, mul_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ K) (by simp [f, hσ])).symm
  simp_rw [hterm, ← Fintype.prod_sum]
  have hcol (K' : Fin L) : (∑ π' : AllelicPartition N, f K' π') = if K' = K then η₀ π else 1 := by
    dsimp only [f]; split_ifs
    · simp
    · exact hη₀
  simp_rw [hcol, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

private lemma sum_iidLocusInit_eval_pair {N L : ℕ} {η₀ : EuclideanSpace ℝ (AllelicPartition N)}
    (hη₀ : ∑ π, η₀ π = 1) {K₁ K₂ : Fin L} (hne : K₁ ≠ K₂) (π : AllelicPartition N) :
    ∑ σ : LocusPartitions N L, iidLocusInit L η₀ σ *
        ((if σ K₁ = π then (1 : ℝ) else 0) * (if σ K₂ = π then (1 : ℝ) else 0)) =
      η₀ π ^ 2 := by
  classical
  let f : Fin L → AllelicPartition N → ℝ := fun K' π' ↦
    if K' = K₁ ∨ K' = K₂ then (if π' = π then η₀ π' else 0) else η₀ π'
  have hterm (σ : LocusPartitions N L) :
      iidLocusInit L η₀ σ *
          ((if σ K₁ = π then (1 : ℝ) else 0) * (if σ K₂ = π then (1 : ℝ) else 0)) =
        ∏ K' : Fin L, f K' (σ K') := by
    rw [iidLocusInit_def]
    by_cases h1 : σ K₁ = π <;> by_cases h2 : σ K₂ = π
    · simp only [h1, h2, ite_true, mul_one]
      refine Finset.prod_congr rfl fun K' _ ↦ ?_
      dsimp only [f]; split_ifs with hK hπ'
      · rfl
      · rcases hK with rfl | rfl <;> contradiction
      · rfl
    · simp only [h1, h2, ite_true, ite_false, mul_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ K₂) (by simp [f, h2])).symm
    · simp only [h1, h2, ite_true, ite_false, zero_mul, mul_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ K₁) (by simp [f, h1])).symm
    · simp only [h1, h2, ite_false, mul_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ K₁) (by simp [f, h1])).symm
  simp_rw [hterm, ← Fintype.prod_sum]
  have hcol (K' : Fin L) :
      (∑ π' : AllelicPartition N, f K' π') = if K' = K₁ ∨ K' = K₂ then η₀ π else 1 := by
    dsimp only [f]; split_ifs
    · simp
    · exact hη₀
  simp_rw [hcol]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ K₁),
    ← Finset.mul_prod_erase (Finset.univ.erase K₁) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ K₂⟩)]
  have h1 : (if K₁ = K₁ ∨ K₁ = K₂ then η₀ π else 1) = η₀ π := by simp
  have h2 : (if K₂ = K₁ ∨ K₂ = K₂ then η₀ π else 1) = η₀ π := by simp
  have hrest : ∏ K' ∈ (Finset.univ.erase K₁).erase K₂,
      (if K' = K₁ ∨ K' = K₂ then η₀ π else 1) = 1 :=
    Finset.prod_eq_one fun K' hK' ↦ by
      have hk2 : K' ≠ K₂ := (Finset.mem_erase.mp hK').1
      have hk1 : K' ≠ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hK').2).1
      simp [hk1, hk2]
  rw [h1, h2, hrest, mul_one, sq]

private lemma locusMeasure_map_locusProcess_zero {N L : ℕ}
    (ν : LocusPartitions N L → ℝ) (hν_nn : ∀ σ, 0 ≤ ν σ) (hν_sum : ∑ σ, ν σ = 1)
    (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ) (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hh_bdd : BddAbove ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1)) :
    let _ : MeasurableSpace (LocusPartitions N L) := ⊤
    (locusMeasure ν hν_nn hν_sum μ M h hμ hM hh_nn hh_bdd).map (locusProcess N L 0) =
      ∑ σ : LocusPartitions N L, ENNReal.ofReal (ν σ) • Measure.dirac σ := by
  let _ : MeasurableSpace (LocusPartitions N L) := ⊤
  have hSing : MeasurableSingletonClass (LocusPartitions N L) := ⟨fun _ ↦ trivial⟩
  let P := locusMeasure ν hν_nn hν_sum μ M h hμ hM hh_nn hh_bdd
  let d := Fintype.card (LocusPartitions N L)
  let e := Fintype.equivFin (LocusPartitions N L)
  have hP_pos := canonicalLocusUnifRate_pos N L μ M h
  have hctmc : P =
      (markovChainLaw (finInitMeasure ν hν_nn hν_sum)
        (unifFinKernel (locusJumpRate μ M h)
          (hasNonnegOffDiag_locusJumpRate hμ hM hh_nn) hP_pos
          (sum_erase_locusJumpRate_le_canonicalLocusUnifRate hμ hM hh_nn hh_bdd))).prod
        (Measure.infinitePi fun _ : ℕ ↦
          ProbabilityTheory.expMeasure (canonicalLocusUnifRate N L μ M h)) := by
    exact locusMeasure_def ν hν_nn hν_sum μ M h hμ hM hh_nn hh_bdd
  have h_ae_zero : ∀ᵐ ω ∂P, ctmcCount 0 ω = 0 := by
    let P_pois : Measure (ℕ → ℝ) :=
      Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.expMeasure (canonicalLocusUnifRate N L μ M h)
    have : IsProbabilityMeasure
        (ProbabilityTheory.expMeasure (canonicalLocusUnifRate N L μ M h)) :=
      ProbabilityTheory.isProbabilityMeasure_expMeasure hP_pos
    have hT0 : ∀ᵐ ω ∂P, 0 < ctmcClock 0 ω := by
      have hev : HasLaw (fun w : ℕ → ℝ ↦ w 0)
          (ProbabilityTheory.expMeasure (canonicalLocusUnifRate N L μ M h)) P_pois :=
        ⟨(measurable_pi_apply 0).aemeasurable, Measure.infinitePi_map_eval _ 0⟩
      have h0 : P_pois {w : ℕ → ℝ | w 0 ≤ 0} = 0 := by
        simpa [ae_iff] using ae_pos_of_hasLaw_expMeasure hev
      have hsub : {ω : LocusSample N L | ctmcClock 0 ω ≤ 0} ⊆
          Prod.snd ⁻¹' {w : ℕ → ℝ | w 0 ≤ 0} := by
        intro ω hω
        rw [Set.mem_preimage, Set.mem_ofPred_eq]
        rw [Set.mem_ofPred_eq, ctmcClock_def] at hω
        exact Real.toNNReal_eq_zero.mp (le_antisymm hω zero_le)
      rw [ae_iff]
      refine measure_mono_null (fun ω hω ↦ hsub (by simpa using hω)) ?_
      have hpre : (Prod.snd ⁻¹' {w : ℕ → ℝ | w 0 ≤ 0} : Set (LocusSample N L)) =
          Set.univ ×ˢ {w : ℕ → ℝ | w 0 ≤ 0} := by ext ⟨y, w⟩; simp
      change P (Prod.snd ⁻¹' {w : ℕ → ℝ | w 0 ≤ 0}) = 0
      rw [hctmc, hpre, Measure.prod_prod, h0, mul_zero]
    exact hT0.mono fun ω hω ↦ by
      rw [ctmcCount_def]
      by_cases hlim : Tendsto (fun n ↦ arrival (ctmcClock (d := d)) n ω) atTop atTop
      · exact (renewalCountNat_eq_iff hlim).mpr
          ⟨by simp [arrival_zero], by simpa [arrival_succ, arrival_zero] using hω⟩
      · exact renewalCountNat_eq_zero_of_not_tendsto _ hlim 0
  have h_ev_eq : (locusProcess N L 0) =ᵐ[P] fun ω ↦ e.symm (ω.1 0) :=
    h_ae_zero.mono fun ω hω ↦ by simp [locusProcess_def, ctmcPath_def, hω, e]
  have h_map_fst : P.map (fun ω : LocusSample N L ↦ ω.1 0) =
      finInitMeasure ν hν_nn hν_sum := by
    have h1 : P.map Prod.fst =
        markovChainLaw (finInitMeasure ν hν_nn hν_sum)
          (unifFinKernel (locusJumpRate μ M h)
            (hasNonnegOffDiag_locusJumpRate hμ hM hh_nn) hP_pos
            (sum_erase_locusJumpRate_le_canonicalLocusUnifRate hμ hM hh_nn hh_bdd)) := by
      have : IsProbabilityMeasure
          (ProbabilityTheory.expMeasure (canonicalLocusUnifRate N L μ M h)) :=
        ProbabilityTheory.isProbabilityMeasure_expMeasure hP_pos
      change P.map Prod.fst = _
      rw [hctmc, Measure.map_fst_prod, measure_univ, one_smul]
    have hcomp : (fun ω : LocusSample N L ↦ ω.1 0) = (fun x : ℕ → Fin d ↦ x 0) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply 0) measurable_fst, h1]
    exact TauCeti.Probability.markovChainLaw_map_eval_zero _ _
  have h_map_sub : P.map (locusProcess N L 0) =
      (P.map (fun ω : LocusSample N L ↦ ω.1 0)).map e.symm := by
    rw [Measure.map_congr h_ev_eq,
      Measure.map_map (measurable_of_countable e.symm)
        ((measurable_pi_apply 0).comp measurable_fst)]
    rfl
  have hfin : finInitMeasure ν hν_nn hν_sum =
      (PMF.ofFintype (fun a : Fin d ↦ ENNReal.ofReal (ν (e.symm a))) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hν_nn (e.symm a)),
          Equiv.sum_comp e.symm ν, hν_sum, ENNReal.ofReal_one])).toMeasure := rfl
  change P.map (locusProcess N L 0) = _
  rw [h_map_sub, h_map_fst]
  ext s _
  have hs : MeasurableSet s := s.toFinite.measurableSet
  rw [Measure.map_apply (measurable_of_countable e.symm) hs, hfin,
    PMF.toMeasure_apply_fintype, sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  rw [← Equiv.sum_comp e.symm (fun σ ↦ ENNReal.ofReal (ν σ) * s.indicator 1 σ)]
  exact Finset.sum_congr rfl fun a _ ↦ by
    by_cases ha : e.symm a ∈ s <;> simp [Set.indicator, ha]

/-- Initial $L^2$ distance bound `𝔼[‖X^L_0 - η₀‖^2] ≤ 1 / L` under `iidLocusInit L η₀`. -/
theorem integral_sq_norm_empiricalFreqProcess_zero_sub_le {N L : ℕ} (hL : 0 < L)
    (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ) (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hh_bdd : BddAbove ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1))
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1) :
    ∫ ω, ‖empiricalFreqProcess N L 0 ω - η₀‖ ^ 2
        ∂(locusMeasure (iidLocusInit L η₀) (iidLocusInit_nonneg L hη₀.1)
          (sum_iidLocusInit L hη₀.2) μ M h hμ hM hh_nn hh_bdd) ≤
      1 / (L : ℝ) := by
  let ν := iidLocusInit L η₀
  have hν_nn := iidLocusInit_nonneg L hη₀.1
  have hν_sum := sum_iidLocusInit L hη₀.2
  let P := locusMeasure ν hν_nn hν_sum μ M h hμ hM hh_nn hh_bdd
  let F : LocusPartitions N L → ℝ := fun σ ↦ ‖empiricalFreqVec σ - η₀‖ ^ 2
  let _ : MeasurableSpace (LocusPartitions N L) := ⊤
  have hSing : MeasurableSingletonClass (LocusPartitions N L) := ⟨fun _ ↦ trivial⟩
  have hm0 : Measurable (locusProcess N L 0) := by
    rw [show locusProcess N L 0 = ctmcPath (LocusPartitions N L) 0 from
      funext (locusProcess_def N L 0)]
    exact measurable_ctmcPath 0
  have hint_F : Integrable F (P.map (locusProcess N L 0)) := Integrable.of_finite
  have hint_eq : ∫ ω, ‖empiricalFreqProcess N L 0 ω - η₀‖ ^ 2 ∂P =
      ∫ σ : LocusPartitions N L, F σ ∂(P.map (locusProcess N L 0)) := by
    rw [integral_map hm0.aemeasurable ((measurable_of_countable F).aestronglyMeasurable)]
    simp only [F, empiricalFreqProcess_def]
  have hmap := locusMeasure_map_locusProcess_zero ν hν_nn hν_sum μ M h hμ hM hh_nn hh_bdd
  have hsing_eval (σ : LocusPartitions N L) : (P.map (locusProcess N L 0)).real {σ} = ν σ := by
    rw [hmap, measureReal_def, sum_apply]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton σ)]
    rw [Finset.sum_eq_single σ (fun τ _ hτ ↦ by simp [Set.indicator, hτ])
      (fun h ↦ absurd (Finset.mem_univ σ) h)]
    simpa [Set.indicator] using ENNReal.toReal_ofReal (hν_nn σ)
  change ∫ ω, ‖empiricalFreqProcess N L 0 ω - η₀‖ ^ 2 ∂P ≤ 1 / (L : ℝ)
  rw [hint_eq, integral_fintype hint_F]
  simp_rw [hsing_eval, smul_eq_mul, F, EuclideanSpace.real_norm_sq_eq]
  rw [Finset.sum_congr rfl fun σ _ ↦ Finset.mul_sum _ _ _]
  rw [Finset.sum_comm]
  have hcoord (π : AllelicPartition N) :
      ∑ σ : LocusPartitions N L, ν σ * (empiricalFreqVec σ π - η₀ π) ^ 2 =
        η₀ π * (1 - η₀ π) / (L : ℝ) := by
    have hX_sq (σ : LocusPartitions N L) :
        (empiricalFreqVec σ π - η₀ π) ^ 2 =
          (empiricalPartitionFreq σ π) ^ 2 - 2 * η₀ π * empiricalPartitionFreq σ π +
            (η₀ π) ^ 2 := by
      rw [empiricalFreqVec_apply]; ring
    simp_rw [hX_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hE1 : ∑ σ : LocusPartitions N L, ν σ * empiricalPartitionFreq σ π = η₀ π := by
      simp_rw [empiricalPartitionFreq_eq_sum_ite, mul_div_assoc', ← Finset.sum_div,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      have hK (K : Fin L) :
          ∑ σ : LocusPartitions N L, ν σ * (if σ K = π then (1 : ℝ) else 0) = η₀ π :=
        sum_iidLocusInit_eval hη₀.2 K π
      simp_rw [hK, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [Nat.cast_ne_zero.mpr hL.ne']
    have hE2 : ∑ σ : LocusPartitions N L, ν σ * (empiricalPartitionFreq σ π) ^ 2 =
        η₀ π / (L : ℝ) + ((L : ℝ) - 1) / (L : ℝ) * (η₀ π) ^ 2 := by
      have hsq_exp (σ : LocusPartitions N L) :
          (empiricalPartitionFreq σ π) ^ 2 =
            ((∑ K : Fin L, (if σ K = π then (1 : ℝ) else 0)) ^ 2) / ((L : ℝ) ^ 2) := by
        rw [empiricalPartitionFreq_eq_sum_ite, div_pow]
      have hsum_sq (σ : LocusPartitions N L) :
          (∑ K : Fin L, (if σ K = π then (1 : ℝ) else 0)) ^ 2 =
            (∑ K : Fin L, (if σ K = π then (1 : ℝ) else 0)) +
              ∑ K₁ : Fin L, ∑ K₂ ∈ Finset.univ.erase K₁,
                ((if σ K₁ = π then (1 : ℝ) else 0) * (if σ K₂ = π then (1 : ℝ) else 0)) := by
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have hdiag (K₁ : Fin L) :
            ∑ K₂ : Fin L, (if σ K₁ = π then (1 : ℝ) else 0) * (if σ K₂ = π then (1 : ℝ) else 0) =
              (if σ K₁ = π then (1 : ℝ) else 0) +
                ∑ K₂ ∈ Finset.univ.erase K₁,
                  (if σ K₁ = π then (1 : ℝ) else 0) * (if σ K₂ = π then (1 : ℝ) else 0) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ K₁)]
          congr 1; split_ifs <;> ring
        simp_rw [hdiag, Finset.sum_add_distrib]
      simp_rw [hsq_exp, mul_div_assoc', ← Finset.sum_div, hsum_sq, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      have hA : ∑ σ : LocusPartitions N L, ∑ K : Fin L, ν σ * (if σ K = π then (1 : ℝ) else 0) =
          (L : ℝ) * η₀ π := by
        rw [Finset.sum_comm]
        have hK (K : Fin L) :
            ∑ σ : LocusPartitions N L, ν σ * (if σ K = π then (1 : ℝ) else 0) = η₀ π :=
          sum_iidLocusInit_eval hη₀.2 K π
        simp_rw [hK, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hB : ∑ σ : LocusPartitions N L, ∑ K₁ : Fin L, ∑ K₂ ∈ Finset.univ.erase K₁,
          ν σ * ((if σ K₁ = π then (1 : ℝ) else 0) * (if σ K₂ = π then (1 : ℝ) else 0)) =
          (L : ℝ) * ((L : ℝ) - 1) * (η₀ π) ^ 2 := by
        rw [Finset.sum_comm]
        have hinner (K₁ : Fin L) :
            (∑ σ : LocusPartitions N L, ∑ K₂ ∈ Finset.univ.erase K₁,
              ν σ * ((if σ K₁ = π then (1 : ℝ) else 0) * (if σ K₂ = π then (1 : ℝ) else 0))) =
              ((L : ℝ) - 1) * (η₀ π) ^ 2 := by
          rw [Finset.sum_comm]
          have hpair (K₂ : Fin L) (hK₂ : K₂ ∈ Finset.univ.erase K₁) :
              ∑ σ : LocusPartitions N L,
                ν σ * ((if σ K₁ = π then (1 : ℝ) else 0) * (if σ K₂ = π then (1 : ℝ) else 0)) =
              (η₀ π) ^ 2 :=
            sum_iidLocusInit_eval_pair hη₀.2 (Finset.ne_of_mem_erase hK₂).symm π
          rw [Finset.sum_congr rfl hpair, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ K₁), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_sub hL]
          simp
        rw [Finset.sum_congr rfl fun K₁ _ ↦ hinner K₁, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hA, hB]
      field_simp [Nat.cast_ne_zero.mpr hL.ne']
    have hE0 : ∑ σ : LocusPartitions N L, ν σ * (η₀ π) ^ 2 = (η₀ π) ^ 2 := by
      rw [← Finset.sum_mul, hν_sum, one_mul]
    have hE1' : ∑ σ : LocusPartitions N L, ν σ * (2 * η₀ π * empiricalPartitionFreq σ π) =
        2 * (η₀ π) ^ 2 := by
      have hfac (σ : LocusPartitions N L) :
          ν σ * (2 * η₀ π * empiricalPartitionFreq σ π) =
            (2 * η₀ π) * (ν σ * empiricalPartitionFreq σ π) := by ring
      simp_rw [hfac, ← Finset.mul_sum, hE1]; ring
    rw [hE2, hE1', hE0]
    field_simp [Nat.cast_ne_zero.mpr hL.ne']
    ring
  simp_rw [PiLp.sub_apply, hcoord, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg L)
  have hle_sum : ∑ π : AllelicPartition N, η₀ π * (1 - η₀ π) ≤ ∑ π : AllelicPartition N, η₀ π :=
    Finset.sum_le_sum fun π _ ↦ by
      have hπ1 : η₀ π ≤ 1 := hη₀.2 ▸ Finset.single_le_sum (fun π' _ ↦ hη₀.1 π') (Finset.mem_univ π)
      nlinarith [hη₀.1 π]
  exact hle_sum.trans_eq hη₀.2

/-- Convergence in probability at time `0` for i.i.d. initial loci `iidLocusInit L η₀`. -/
theorem tendsto_measure_empiricalFreqProcess_zero_sub_ge_iid {N : ℕ} (μ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ) (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hh_bdd : BddAbove ((fun x ↦ |h x|) '' Set.Icc (0 : ℝ) 1))
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L : ℕ ↦
      locusMeasure (iidLocusInit L η₀) (iidLocusInit_nonneg L hη₀.1) (sum_iidLocusInit L hη₀.2)
        μ M h hμ hM hh_nn hh_bdd
        {ω : LocusSample N L | ε ≤ dist (empiricalFreqProcess N L 0 ω) η₀})
      atTop (𝓝 0) := by
  have htend_real : Tendsto (fun L : ℕ ↦ (1 / (L : ℝ)) / ε ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℕ ↦ (1 / ε ^ 2) * (L : ℝ)⁻¹) atTop (𝓝 ((1 / ε ^ 2) * 0)) :=
      (tendsto_const_nhds (x := 1 / ε ^ 2)).mul
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h1
    refine h1.congr fun L ↦ ?_
    ring
  have htend : Tendsto (fun L : ℕ ↦ ENNReal.ofReal ((1 / (L : ℝ)) / ε ^ 2)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  let P := locusMeasure (iidLocusInit L η₀) (iidLocusInit_nonneg L hη₀.1)
    (sum_iidLocusInit L hη₀.2) μ M h hμ hM hh_nn hh_bdd
  let _ : MeasurableSpace (LocusPartitions N L) := ⊤
  have hSing : MeasurableSingletonClass (LocusPartitions N L) := ⟨fun _ ↦ trivial⟩
  let g : LocusPartitions N L → ℝ := fun σ ↦ ‖empiricalFreqVec σ - η₀‖ ^ 2
  have hm0 : Measurable (locusProcess N L 0) := by
    rw [show locusProcess N L 0 = ctmcPath (LocusPartitions N L) 0 from
      funext (locusProcess_def N L 0)]
    exact measurable_ctmcPath 0
  have hg_eq : (fun ω : LocusSample N L ↦ ‖empiricalFreqProcess N L 0 ω - η₀‖ ^ 2) =
      g ∘ locusProcess N L 0 := by
    funext ω; simp only [g, Function.comp_apply, empiricalFreqProcess_def]
  have hg_meas : Measurable (fun ω : LocusSample N L ↦ ‖empiricalFreqProcess N L 0 ω - η₀‖ ^ 2) :=
    hg_eq ▸ (measurable_of_countable g).comp hm0
  have hg_int : Integrable (fun ω : LocusSample N L ↦ ‖empiricalFreqProcess N L 0 ω - η₀‖ ^ 2) P :=
    (integrable_const (4 : ℝ)).mono' hg_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : ‖empiricalFreqProcess N L 0 ω‖ ≤ 1 := by
          rw [empiricalFreqProcess_def]
          exact norm_le_one_of_mem_simplex (empiricalFreqVec_mem_simplex hL (locusProcess N L 0 ω))
        have h2 : ‖η₀‖ ≤ 1 := norm_le_one_of_mem_simplex hη₀
        have hle2 : ‖empiricalFreqProcess N L 0 ω - η₀‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith)
        exact (pow_le_pow_left₀ (norm_nonneg _) hle2 2).trans_eq (by norm_num))
  have hsub : {ω : LocusSample N L | ε ≤ dist (empiricalFreqProcess N L 0 ω) η₀} ⊆
      {ω : LocusSample N L | ε ^ 2 ≤ ‖empiricalFreqProcess N L 0 ω - η₀‖ ^ 2} := fun ω hω ↦ by
    rw [Set.mem_ofPred, dist_eq_norm] at hω
    rw [Set.mem_ofPred]
    exact pow_le_pow_left₀ hε.le hω 2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hg_int (ε ^ 2)
  have hreal_le : P.real {ω : LocusSample N L | ε ^ 2 ≤ ‖empiricalFreqProcess N L 0 ω - η₀‖ ^ 2} ≤
      (1 / (L : ℝ)) / ε ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε), mul_comm]
    exact hmarkov.trans (integral_sq_norm_empiricalFreqProcess_zero_sub_le hL μ M h hμ hM hh_nn
      hh_bdd hη₀)
  calc P {ω : LocusSample N L | ε ≤ dist (empiricalFreqProcess N L 0 ω) η₀}
      ≤ P {ω : LocusSample N L | ε ^ 2 ≤ ‖empiricalFreqProcess N L 0 ω - η₀‖ ^ 2} :=
        measure_mono hsub
    _ = ENNReal.ofReal (P.real
          {ω : LocusSample N L | ε ^ 2 ≤ ‖empiricalFreqProcess N L 0 ω - η₀‖ ^ 2}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal ((1 / (L : ℝ)) / ε ^ 2) := ENNReal.ofReal_le_ofReal hreal_le

/-- **Mean-field limit of the empirical allelic partition frequency process for i.i.d. initial
loci**: under `iidLocusInit L η₀`, `(X^L)_{L ≥ 1}` converges in distribution in `SkorokhodSpace` to
`moranPartitionSkorokhod μ M h η₀`. -/
theorem tendstoInDistribution_empiricalFreqSkorokhod_iid {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {K_h : ℝ≥0} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hh_lip : LipschitzOnWith K_h h (Set.Icc (0 : ℝ) 1))
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] :
    TendstoInDistribution (fun L : ℕ ↦ empiricalFreqSkorokhod N L) atTop
      (fun _ : Ω' ↦ moranPartitionSkorokhod μ M h η₀)
      (fun L : ℕ ↦ locusMeasure (iidLocusInit L η₀) (iidLocusInit_nonneg L hη₀.1)
        (sum_iidLocusInit L hη₀.2) μ M h hμ hM hh_nn
        (bddAbove_abs_image_Icc_of_lipschitzOnWith hh_lip))
      P' :=
  tendstoInDistribution_empiricalFreqSkorokhod hμ hM hh_nn hh_lip hη₀
    (fun L ↦ iidLocusInit L η₀) (fun L ↦ iidLocusInit_nonneg L hη₀.1)
    (fun L ↦ sum_iidLocusInit L hη₀.2)
    (fun _ hε ↦ tendsto_measure_empiricalFreqProcess_zero_sub_ge_iid μ M h hμ hM hh_nn
      (bddAbove_abs_image_Icc_of_lipschitzOnWith hh_lip) hη₀ hε)
    P'

/-- `C¹` (`ContDiffOn ℝ 1 h (Set.Icc 0 1)`) specialization of
`tendstoInDistribution_empiricalFreqSkorokhod_iid` for i.i.d. initial loci `iidLocusInit L η₀` with
zero auxiliary Lipschitz or uniformization binders. -/
theorem tendstoInDistribution_empiricalFreqSkorokhod_iid_of_contDiffOn {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh : ContDiffOn ℝ 1 h (Set.Icc (0 : ℝ) 1))
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] :
    TendstoInDistribution (fun L : ℕ ↦ empiricalFreqSkorokhod N L) atTop
      (fun _ : Ω' ↦ moranPartitionSkorokhod μ M h η₀)
      (fun L : ℕ ↦ locusMeasure (iidLocusInit L η₀) (iidLocusInit_nonneg L hη₀.1)
        (sum_iidLocusInit L hη₀.2) μ M h hμ hM hh_nn
        (bddAbove_abs_image_Icc_of_continuousOn hh.continuousOn))
      P' := by
  obtain ⟨_, hK⟩ := exists_lipschitzOnWith_of_contDiffOn_Icc hh
  simpa only using tendstoInDistribution_empiricalFreqSkorokhod_iid hμ hM hh_nn hK hη₀ P'

end IidInitialLoci

/-! ### 4. Master Genetic Proximity Mean-Field Limit (Theorem `thm:mast_eq`) -/

section MasterProximityConvergence

/-- **Master proximity mean-field limit**: weak convergence in `SkorokhodSpace (Fin N → Fin N → ℝ)`
of the empirical genetic proximity process `(P^L)_{L ≥ 1}` to the deterministic genetic proximity
flow `moranProximitySkorokhod μ M h η₀` (which uniquely solves the master proximity ODE by
`eq_moranProximityFlow_of_hasDerivWithinAt`), whenever the initial empirical partition frequencies
converge in probability to `η₀`. -/
theorem tendstoInDistribution_empiricalProximitySkorokhod {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {K_h : ℝ≥0} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hh_lip : LipschitzOnWith K_h h (Set.Icc (0 : ℝ) 1))
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    (ν : (L : ℕ) → LocusPartitions N L → ℝ)
    (hν_nn : ∀ L σ, 0 ≤ ν L σ) (hν_sum : ∀ L, ∑ σ, ν L σ = 1)
    (h_init : ∀ ε : ℝ, 0 < ε → Tendsto (fun L : ℕ ↦
      locusMeasure (ν L) (hν_nn L) (hν_sum L) μ M h hμ hM hh_nn
        (bddAbove_abs_image_Icc_of_lipschitzOnWith hh_lip)
        {ω : LocusSample N L | ε ≤ dist (empiricalFreqProcess N L 0 ω) η₀})
      atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] :
    TendstoInDistribution (fun L : ℕ ↦ empiricalProximitySkorokhod N L) atTop
      (fun _ : Ω' ↦ moranProximitySkorokhod μ M h η₀)
      (fun L : ℕ ↦ locusMeasure (ν L) (hν_nn L) (hν_sum L) μ M h hμ hM hh_nn
        (bddAbove_abs_image_Icc_of_lipschitzOnWith hh_lip))
      P' := by
  have hmap := (tendstoInDistribution_empiricalFreqSkorokhod hμ hM hh_nn hh_lip hη₀ ν hν_nn hν_sum
    h_init P').skorokhodMapCLM (blockProbCLM N)
  have hcomp (L : ℕ) :
      SkorokhodSpace.mapCLM (blockProbCLM N) ∘ empiricalFreqSkorokhod N L =
        empiricalProximitySkorokhod N L :=
    funext fun ω ↦ (empiricalProximitySkorokhod_eq_mapCLM N L ω).symm
  simpa only [hcomp, Function.comp_def, moranProximitySkorokhod_eq_mapCLM] using hmap

/-- `C¹` (`ContDiffOn ℝ 1 h (Set.Icc 0 1)`) specialization of
`tendstoInDistribution_empiricalProximitySkorokhod` with zero auxiliary Lipschitz or uniformization
binders. -/
theorem tendstoInDistribution_empiricalProximitySkorokhod_of_contDiffOn {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh : ContDiffOn ℝ 1 h (Set.Icc (0 : ℝ) 1))
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    (ν : (L : ℕ) → LocusPartitions N L → ℝ)
    (hν_nn : ∀ L σ, 0 ≤ ν L σ) (hν_sum : ∀ L, ∑ σ, ν L σ = 1)
    (h_init : ∀ ε : ℝ, 0 < ε → Tendsto (fun L : ℕ ↦
      locusMeasure (ν L) (hν_nn L) (hν_sum L) μ M h hμ hM hh_nn
        (bddAbove_abs_image_Icc_of_continuousOn hh.continuousOn)
        {ω : LocusSample N L | ε ≤ dist (empiricalFreqProcess N L 0 ω) η₀})
      atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] :
    TendstoInDistribution (fun L : ℕ ↦ empiricalProximitySkorokhod N L) atTop
      (fun _ : Ω' ↦ moranProximitySkorokhod μ M h η₀)
      (fun L : ℕ ↦ locusMeasure (ν L) (hν_nn L) (hν_sum L) μ M h hμ hM hh_nn
        (bddAbove_abs_image_Icc_of_continuousOn hh.continuousOn))
      P' := by
  obtain ⟨_, hK⟩ := exists_lipschitzOnWith_of_contDiffOn_Icc hh
  simpa only using tendstoInDistribution_empiricalProximitySkorokhod hμ hM hh_nn hK hη₀ ν hν_nn
    hν_sum h_init P'

/-- **Master proximity mean-field limit for i.i.d. initial loci**: under `iidLocusInit L η₀`,
the empirical genetic proximity process `(P^L)_{L ≥ 1}` converges in distribution in
`SkorokhodSpace (Fin N → Fin N → ℝ)` to `moranProximitySkorokhod μ M h η₀`. -/
theorem tendstoInDistribution_empiricalProximitySkorokhod_iid {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {K_h : ℝ≥0} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hh_lip : LipschitzOnWith K_h h (Set.Icc (0 : ℝ) 1))
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] :
    TendstoInDistribution (fun L : ℕ ↦ empiricalProximitySkorokhod N L) atTop
      (fun _ : Ω' ↦ moranProximitySkorokhod μ M h η₀)
      (fun L : ℕ ↦ locusMeasure (iidLocusInit L η₀) (iidLocusInit_nonneg L hη₀.1)
        (sum_iidLocusInit L hη₀.2) μ M h hμ hM hh_nn
        (bddAbove_abs_image_Icc_of_lipschitzOnWith hh_lip))
      P' :=
  tendstoInDistribution_empiricalProximitySkorokhod hμ hM hh_nn hh_lip hη₀
    (fun L ↦ iidLocusInit L η₀) (fun L ↦ iidLocusInit_nonneg L hη₀.1)
    (fun L ↦ sum_iidLocusInit L hη₀.2)
    (fun _ hε ↦ tendsto_measure_empiricalFreqProcess_zero_sub_ge_iid μ M h hμ hM hh_nn
      (bddAbove_abs_image_Icc_of_lipschitzOnWith hh_lip) hη₀ hε)
    P'

/-- `C¹` (`ContDiffOn ℝ 1 h (Set.Icc 0 1)`) specialization of
`tendstoInDistribution_empiricalProximitySkorokhod_iid` for i.i.d. initial loci
`iidLocusInit L η₀` with zero auxiliary Lipschitz or uniformization binders. -/
theorem tendstoInDistribution_empiricalProximitySkorokhod_iid_of_contDiffOn {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh : ContDiffOn ℝ 1 h (Set.Icc (0 : ℝ) 1))
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] :
    TendstoInDistribution (fun L : ℕ ↦ empiricalProximitySkorokhod N L) atTop
      (fun _ : Ω' ↦ moranProximitySkorokhod μ M h η₀)
      (fun L : ℕ ↦ locusMeasure (iidLocusInit L η₀) (iidLocusInit_nonneg L hη₀.1)
        (sum_iidLocusInit L hη₀.2) μ M h hμ hM hh_nn
        (bddAbove_abs_image_Icc_of_continuousOn hh.continuousOn))
      P' := by
  obtain ⟨_, hK⟩ := exists_lipschitzOnWith_of_contDiffOn_Icc hh
  simpa only using tendstoInDistribution_empiricalProximitySkorokhod_iid hμ hM hh_nn hK hη₀ P'

end MasterProximityConvergence

end Papers.arxiv_2503_22784
