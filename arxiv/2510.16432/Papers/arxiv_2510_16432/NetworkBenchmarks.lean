module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Mobini, Ahmet Hasim Gokceoglu, Li
   Wang, Gunnar Peters, Hyundong Shin, Hien Quoc Ngo, "Cluster-wise processing in
   fronthaul-aware cell-free massive MIMO systems", arXiv:2510.16432 (v1),
   https://arxiv.org/abs/2510.16432v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16432.Defs
public import Papers.arxiv_2510_16432.SystemModel
public import Papers.arxiv_2510_16432.InstantaneousWMMSE
public import Papers.arxiv_2510_16432.StatisticalWMMSE

/-!
# Numerical Setup, Cluster Selection, Benchmarks, and Joint Network Witness
Formalizes Section V (`Final_Submission.tex` lines 1055–1325) of Mobini et al.
(`arXiv:2510.16432v1`) and a Sections II–V non-vacuity witness under standard Lean axioms.

## Main declarations
* `clusterBetaSum`, `selectClusterMaxBeta*`, `clusterPartitionOfBeta*`: Max-`β` selection.
* `benchmarkEpaDenom`, `benchmarkEpaPower`, `benchmarkEpa_*`: Equal-power allocation benchmark.
* `table1Alpha1*`, `table1Alpha2*`, `table1_fronthaul_*`, `table1_modulationRateUpperBound_le`.
* `joint_multiCluster_nonvacuity`: Unified Sections II–V multi-cluster witness.

## Source correspondence
* `Sec:numerical` (1057–1063), `tab:FronthaulParameter` (1077–1132, 1223, 1275),
  `EPA:Benchmark` (1140–1152) of `Final_Submission.tex`.

## Formalization Notes
None in Section V; equal-power allocation uses unit numerator (`1 ≤ Pmax`).
-/
public section
namespace Papers.arxiv_2510_16432
open MeasureTheory Complex
open scoped BigOperators InnerProductSpace Matrix

/-! ### Cluster selection strategy -/
section ClusterSelection
section
variable {M K S : ℕ} (P : ClusterPartition M K S) (β : Fin M → Fin K → ℝ) (k : Fin K)
/-- Sum of large-scale fading coefficients `\sum_{m \in \mathcal{C}_s} \beta_{mk}`. -/
noncomputable def clusterBetaSum (s : Fin S) : ℝ := ∑ m ∈ P.cluster s, β m k
/-- Equational lemma for `clusterBetaSum`. -/
theorem clusterBetaSum_def (s : Fin S) :
    clusterBetaSum P β k s = ∑ m ∈ P.cluster s, β m k := by rw [clusterBetaSum]
variable [NeZero S]
/-- Processing cluster index maximizing `clusterBetaSum` for user `k`. -/
noncomputable def selectClusterMaxBeta : Fin S := (Finset.exists_max_image Finset.univ
  (fun s ↦ ∑ m ∈ P.cluster s, β m k) ⟨0, Finset.mem_univ _⟩).choose
/-- Optimality of `selectClusterMaxBeta` over all processing clusters `t`. -/
theorem selectClusterMaxBeta_spec (t : Fin S) :
    clusterBetaSum P β k t ≤ clusterBetaSum P β k (selectClusterMaxBeta P β k) := by
  rw [clusterBetaSum_def, clusterBetaSum_def, selectClusterMaxBeta]
  exact (Finset.exists_max_image Finset.univ (fun s ↦ ∑ m ∈ P.cluster s, β m k)
    ⟨0, Finset.mem_univ _⟩).choose_spec.2 t (Finset.mem_univ t)
/-- Uniqueness of `selectClusterMaxBeta` when cluster `s₀` strictly dominates all others. -/
theorem selectClusterMaxBeta_eq_of_strict {s₀ : Fin S}
    (hStrict : ∀ t : Fin S, t ≠ s₀ → clusterBetaSum P β k t < clusterBetaSum P β k s₀) :
    selectClusterMaxBeta P β k = s₀ := by
  by_contra hne; exact (hStrict _ hne).not_ge (selectClusterMaxBeta_spec P β k s₀)
end
section
variable {M K S : ℕ} [NeZero S] (cluster : Fin S → Finset (Fin M))
  (pairwise_disjoint : Pairwise fun s₁ s₂ ↦ Disjoint (cluster s₁) (cluster s₂))
  (cover : Finset.univ.biUnion cluster = Finset.univ)
/-- Constructs a `ClusterPartition` assigning each user via max-sum large-scale fading. -/
noncomputable def clusterPartitionOfBeta (β : Fin M → Fin K → ℝ) : ClusterPartition M K S where
  cluster := cluster; pairwise_disjoint := pairwise_disjoint; cover := cover
  userCluster k := (Finset.exists_max_image Finset.univ (fun s ↦ ∑ m ∈ cluster s, β m k)
    ⟨0, Finset.mem_univ _⟩).choose
/-- Cluster-field simplification for `clusterPartitionOfBeta`. -/
@[simp] theorem clusterPartitionOfBeta_cluster (β : Fin M → Fin K → ℝ) (s : Fin S) :
    (clusterPartitionOfBeta cluster pairwise_disjoint cover β).cluster s = cluster s := by
  rw [clusterPartitionOfBeta]
/-- The user assignment of `clusterPartitionOfBeta` coincides with `selectClusterMaxBeta`. -/
theorem clusterPartitionOfBeta_userCluster_eq (β : Fin M → Fin K → ℝ) (k : Fin K) :
    (clusterPartitionOfBeta cluster pairwise_disjoint cover β).userCluster k =
      selectClusterMaxBeta (clusterPartitionOfBeta cluster pairwise_disjoint cover β) β k := by
  rw [clusterPartitionOfBeta, selectClusterMaxBeta]
/-- Every user in `clusterPartitionOfBeta` achieves the maximum `clusterBetaSum`. -/
theorem clusterPartitionOfBeta_spec (β : Fin M → Fin K → ℝ) (k : Fin K) (t : Fin S) :
    clusterBetaSum (clusterPartitionOfBeta cluster pairwise_disjoint cover β) β k t ≤
      clusterBetaSum (clusterPartitionOfBeta cluster pairwise_disjoint cover β) β k
        ((clusterPartitionOfBeta cluster pairwise_disjoint cover β).userCluster k) := by
  rw [clusterPartitionOfBeta_userCluster_eq]; exact selectClusterMaxBeta_spec _ β k t
end
end ClusterSelection

/-! ### Benchmark equal-power allocation (EPA) -/
section BenchmarkEPA
section
variable {M K : ℕ} [NeZero M]
/-- Maximum per-AP total user load `\max_m (\sum_k a_{mk})` across all access points. -/
noncomputable def benchmarkEpaDenom (a : Fin M → Fin K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun m ↦ ∑ k, a m k)
/-- Equational lemma for `benchmarkEpaDenom`. -/
theorem benchmarkEpaDenom_def (a : Fin M → Fin K → ℝ) : benchmarkEpaDenom a =
    Finset.univ.sup' Finset.univ_nonempty (fun m ↦ ∑ k, a m k) := by rw [benchmarkEpaDenom]
/-- For a binary association matrix, `benchmarkEpaDenom` is nonnegative. -/
theorem benchmarkEpaDenom_nonneg {a : Fin M → Fin K → ℝ} (ha : IsBinaryAssociation a) :
    0 ≤ benchmarkEpaDenom a := by
  rw [benchmarkEpaDenom_def]; exact le_trans (Finset.sum_nonneg fun k _ ↦ ha.nonneg 0 k)
    (Finset.le_sup' (fun m ↦ ∑ k, a m k) (Finset.mem_univ (0 : Fin M)))
/-- Equal-power coefficient `\eta_{mk} = 1 / \max_m (\sum_k a_{mk})`, guarded at zero load. -/
noncomputable def benchmarkEpaPower (a : Fin M → Fin K → ℝ) (_m : Fin M) (_k : Fin K) : ℝ :=
  if benchmarkEpaDenom a = 0 then 0 else (benchmarkEpaDenom a)⁻¹
/-- Equational lemma for `benchmarkEpaPower`. -/
theorem benchmarkEpaPower_def (a : Fin M → Fin K → ℝ) : benchmarkEpaPower a =
    fun _ _ ↦ if benchmarkEpaDenom a = 0 then 0 else (benchmarkEpaDenom a)⁻¹ := by
  ext m k; rw [benchmarkEpaPower]
/-- Pointwise evaluation of `benchmarkEpaPower`. -/
@[simp] theorem benchmarkEpaPower_apply (a : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K) :
    benchmarkEpaPower a m k =
      if benchmarkEpaDenom a = 0 then 0 else (benchmarkEpaDenom a)⁻¹ := by rw [benchmarkEpaPower]
/-- For a binary association matrix, `benchmarkEpaPower` is nonnegative. -/
theorem benchmarkEpaPower_nonneg {a : Fin M → Fin K → ℝ} (ha : IsBinaryAssociation a) (m : Fin M)
    (k : Fin K) : 0 ≤ benchmarkEpaPower a m k := by
  rw [benchmarkEpaPower_apply]; split_ifs
  exacts [le_rfl, inv_nonneg.mpr (benchmarkEpaDenom_nonneg ha)]
end
/-- Under cluster consistency, within-cluster user load equals network-wide user load. -/
theorem sum_usersIn_eq_sum_univ_of_clusterConsistent {M K S : ℕ} (P : ClusterPartition M K S)
    {a : Fin M → Fin K → ℝ} (hCons : IsClusterConsistent P a) (s : Fin S) {m : Fin M}
    (hm : m ∈ P.cluster s) : ∑ k ∈ P.usersIn s, a m k = ∑ k : Fin K, a m k := by
  rw [isClusterConsistent_iff] at hCons
  exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ hCons s m hm k hk
/-- Under binary association, precoder norms `≤ 1`, and `1 ≤ Pmax`, EPA satisfies per-AP power. -/
theorem benchmarkEpa_feasible {M K S L : ℕ} [NeZero M] (P : ClusterPartition M K S) (s : Fin S)
    {a : Fin M → Fin K → ℝ} (ha : IsBinaryAssociation a)
    {q : Fin M → Fin K → EuclideanSpace ℂ (Fin L)}
    (hq : ∀ m ∈ P.cluster s, ∀ k ∈ P.usersIn s, ‖q m k‖ ≤ 1) {Pmax : ℝ} (hP : 1 ≤ Pmax)
    {m : Fin M} (hm : m ∈ P.cluster s) : apTransmitPower P s a (benchmarkEpaPower a) q m ≤ 1 ∧
      apTransmitPower P s a (benchmarkEpaPower a) q m ≤ Pmax := by
  have h1 : apTransmitPower P s a (benchmarkEpaPower a) q m ≤ 1 := by
    rw [apTransmitPower_def]; refine (Finset.sum_le_sum (g := fun k ↦
        a m k * benchmarkEpaPower a m k) fun k hk ↦ ?_).trans ?_
    · have hη := benchmarkEpaPower_nonneg ha m k
      have hq2 : ‖q m k‖ ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hq m hm k hk) 2
      rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ha.sq_eq,
        Real.sq_sqrt hη]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hq2 (mul_nonneg (ha.nonneg m k) hη)
    · by_cases h0 : benchmarkEpaDenom a = 0
      · simp [benchmarkEpaPower_apply, h0]
      · simp only [benchmarkEpaPower_apply, h0, ↓reduceIte, ← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right ((Finset.sum_le_univ_sum_of_nonneg fun k ↦
            ha.nonneg m k).trans (Finset.le_sup' (fun m' ↦ ∑ k, a m' k) (Finset.mem_univ m)))
          (inv_nonneg.mpr (benchmarkEpaDenom_nonneg ha))).trans_eq (mul_inv_cancel₀ h0)
  exact ⟨h1, h1.trans hP⟩
/-- Mixed-integer feasibility `(a, benchmarkEpaPower a, q)` when per-AP user count is `≤ Kmax`. -/
theorem benchmarkEpa_isFeasibleProb19 {M K S L : ℕ} [NeZero M] (P : ClusterPartition M K S)
    (s : Fin S) {Pmax Kmax : ℝ} (hP : 1 ≤ Pmax) {a : Fin M → Fin K → ℝ}
    (ha : IsBinaryAssociation a) (hK : ∀ m ∈ P.cluster s, ∑ k ∈ P.usersIn s, a m k ≤ Kmax)
    {q : Fin M → Fin K → EuclideanSpace ℂ (Fin L)}
    (hq : ∀ m ∈ P.cluster s, ∀ k ∈ P.usersIn s, ‖q m k‖ ≤ 1) :
    IsFeasibleProb19 P s Pmax Kmax a (benchmarkEpaPower a) q := by
  rw [isFeasibleProb19_iff]; exact ⟨ha, fun m _ k _ ↦ benchmarkEpaPower_nonneg ha m k, hK,
    fun m hm ↦ by simpa only [qBarOf_def, ← apTransmitPower_def] using
      (benchmarkEpa_feasible P s ha hq hP hm).2⟩
end BenchmarkEPA

/-! ### Fronthaul parameter verification -/
section TableI
/-- Numerical setup data-rate fronthaul scaling constant `\alpha_1`. -/
noncomputable def table1Alpha1 : ℝ := fronthaulAlpha1 3264 14 (85 / 100) (5 / 10000)
/-- Numerical setup precoding fronthaul scaling constant `\alpha_2` for `L = 24`. -/
noncomputable def table1Alpha2 : ℝ := fronthaulAlpha2 24 16 136 (85 / 100) (2 / 10000)
/-- Exact evaluation `\alpha_1 = 107{,}520{,}000` bps. -/
theorem table1Alpha1_eq : table1Alpha1 = 107520000 := by
  rw [table1Alpha1, fronthaulAlpha1_def]; norm_num
/-- Exact evaluation `\alpha_2 = 614{,}400{,}000` bps for `L = 24`. -/
theorem table1Alpha2_eq : table1Alpha2 = 614400000 := by
  rw [table1Alpha2, fronthaulAlpha2_def]; norm_num
private lemma logb_two_thirtyTwo : Real.logb 2 32 = 5 := by
  rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) by norm_num, Real.logb_rpow zero_lt_two (by norm_num)]
/-- Exact verification that `L = 24`, `M_mo = 32`, and `FH_max = 10` Gbps yield `Kmax = 8`. -/
theorem table1_fronthaul_kMax_eq :
    fronthaulKMax (10 * 10 ^ 9) table1Alpha1 32 table1Alpha2 = 8 := by
  rw [fronthaulKMax_def, table1Alpha1_eq, table1Alpha2_eq, logb_two_thirtyTwo, Int.floor_eq_iff]
  norm_num
/-- Exact verification that `L = 24`, `M_mo = 32`, and `FH_max = 6` Gbps yield `Kmax = 5`. -/
theorem table1_fronthaul_kMax_6Gbps_eq :
    fronthaulKMax (6 * 10 ^ 9) table1Alpha1 32 table1Alpha2 = 5 := by
  rw [fronthaulKMax_def, table1Alpha1_eq, table1Alpha2_eq, logb_two_thirtyTwo, Int.floor_eq_iff]
  norm_num
/-- Positivity of `Kmax` at `10` Gbps for the numerical fronthaul configuration. -/
theorem table1_fronthaul_kMax_pos :
    0 < fronthaulKMax (10 * 10 ^ 9) table1Alpha1 32 table1Alpha2 := by
  rw [table1_fronthaul_kMax_eq]; norm_num
/-- At `10` Gbps, the eCPRI fronthaul bound reduces to at most `8` users per AP. -/
theorem table1_fronthaul_equiv_eight {M K S : ℕ} (P : ClusterPartition M K S) (s : Fin S)
    {a : Fin M → Fin K → ℝ} (ha : IsBinaryAssociation a) (m : Fin M) :
    fronthaulData P s 32 3264 14 (85 / 100) (5 / 10000) a m +
        fronthaulPrecoding P s 24 16 136 (85 / 100) (2 / 10000) a m ≤ 10 * 10 ^ 9 ↔
      ∑ k ∈ P.usersIn s, a m k ≤ 8 := by
  rw [fronthaul_constraint_iff_sum_le_kMax P s 24 (Mmo := 32) (Nsub := 3264) (No := 14)
    (Nbits := 16) (NGran := 136) (εcp := 85 / 100) (δda := 5 / 10000) (δpr := 2 / 10000)
    (FHmax := 10 * 10 ^ 9) (by norm_num) (by norm_num) (by norm_num)
    (by rw [← table1Alpha1, ← table1Alpha2, table1Alpha1_eq, table1Alpha2_eq,
      logb_two_thirtyTwo]; norm_num) ha m, ← table1Alpha1, ← table1Alpha2,
    table1_fronthaul_kMax_eq]; norm_num
/-- For `M_{\mathrm{mo}} = 32`, `modulationRateUpperBound cBar 32` is capped at `5` bits/s/Hz. -/
theorem table1_modulationRateUpperBound_le (cBar : ℝ) : modulationRateUpperBound cBar 32 ≤ 5 := by
  rw [modulationRateUpperBound_def, ← logb_two_thirtyTwo]; exact min_le_right _ _
end TableI

/-! ### Unified multi-cluster intended-domain non-vacuity witness -/
section JointWitness
private lemma mem_cl {s : Fin 2} {m : Fin 4} : m ∈ multiApClusterPartition.cluster s ↔
    (m.val < 2 ↔ s = 0) := by fin_cases s <;> fin_cases m <;> simp
private lemma mem_in {s : Fin 2} {k : Fin 4} : k ∈ multiApClusterPartition.usersIn s ↔
    (k.val < 2 ↔ s = 0) := by
  rw [ClusterPartition.mem_usersIn_iff, multiApClusterPartition_userCluster]
  fin_cases s <;> fin_cases k <;> simp
private lemma mem_cl_in {s : Fin 2} {m k : Fin 4} (hm : m ∈ multiApClusterPartition.cluster s)
    (hk : k ∈ multiApClusterPartition.usersIn s) : m.val < 2 ↔ k.val < 2 :=
  (mem_cl.mp hm).trans (mem_in.mp hk).symm
private lemma wCard (s : Fin 2) : (multiApClusterPartition.cluster s).card = 2 := by
  by_cases hs : s = 0 <;> [subst hs; (obtain rfl : s = 1 := by omega)] <;> simp
private lemma sum_in {α : Type*} [AddCommMonoid α] (s : Fin 2) (f : Fin 4 → α) :
    ∑ k ∈ multiApClusterPartition.usersIn s, f k = if s = 0 then f 0 + f 1 else f 2 + f 3 := by
  by_cases hs : s = 0 <;> [subst hs; (obtain rfl : s = 1 := by omega)] <;>
    [rw [show multiApClusterPartition.usersIn 0 = {0, 1} by ext k; fin_cases k <;> simp];
     rw [show multiApClusterPartition.usersIn 1 = {2, 3} by ext k; fin_cases k <;> simp]] <;>
    simp
private lemma sum_out {α : Type*} [AddCommMonoid α] (s : Fin 2) (f : Fin 4 → α) :
    ∑ k ∈ multiApClusterPartition.usersOut s, f k = if s = 0 then f 2 + f 3 else f 0 + f 1 := by
  by_cases hs : s = 0 <;> [subst hs; (obtain rfl : s = 1 := by omega)] <;>
    [rw [show multiApClusterPartition.usersOut 0 = {2, 3} by ext k; fin_cases k <;> simp];
     rw [show multiApClusterPartition.usersOut 1 = {0, 1} by ext k; fin_cases k <;> simp]] <;>
    simp
private noncomputable def wMu : Measure (Fin 2) :=
  (1 / 2 : ENNReal) • Measure.dirac 0 + (1 / 2 : ENNReal) • Measure.dirac 1
private lemma wMu_p : IsProbabilityMeasure wMu :=
  ⟨by rw [wMu]; simp [ENNReal.inv_two_add_inv_two]⟩
private lemma wMu_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Fin 2 → E) : ∫ ω, f ω ∂wMu = (1 / 2 : ℝ) • f 0 + (1 / 2 : ℝ) • f 1 := by
  rw [wMu, integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure (by simp))
    ((integrable_dirac eNorm_lt_top).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]; norm_num
private noncomputable def wBeta (m k : Fin 4) : ℝ := if (m.val < 2 ↔ k.val < 2) then 1 else 1 / 4
private noncomputable def wH (k : Fin 4) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (if k.val % 2 = 0 then ![1, Complex.I] else ![1, 1])
private noncomputable def wG (m k : Fin 4) := channelVec (wBeta m k) (wH k)
private def wAssoc (m k : Fin 4) : ℝ := if (m.val < 2 ↔ k.val < 2) then 1 else 0
private noncomputable def wQ (_m k : Fin 4) : EuclideanSpace ℂ (Fin 2) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • wH k
private noncomputable def wQBar1 := qBarOf wAssoc (benchmarkEpaPower wAssoc) wQ
private noncomputable def wGStat (ω : Fin 2) (m k : Fin 4) : EuclideanSpace ℂ (Fin 2) :=
  (((if ω = 0 then (3 / 2 : ℝ) else 1 / 2) : ℝ) : ℂ) • wG m k
private noncomputable def wPStat (c : ℝ) (s : Fin 2) (k : Fin 4)
    (m : ↥(multiApClusterPartition.cluster s)) : ℝ :=
  c * statP multiApClusterPartition s wAssoc (benchmarkEpaPower wAssoc) k m
private lemma wBeta_pos (m k : Fin 4) : 0 < wBeta m k := by dsimp [wBeta]; split_ifs <;> norm_num
private lemma wH_norm_sq (k : Fin 4) : ‖wH k‖ ^ 2 = 2 := by
  rw [EuclideanSpace.norm_sq_eq]; dsimp [wH]; split_ifs <;> simp [Fin.sum_univ_two] <;> norm_num
private lemma wQ_norm (m k : Fin 4) : ‖wQ m k‖ = 1 := by
  rw [wQ, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
    ← Real.sqrt_sq (norm_nonneg (wH k)), wH_norm_sq, inv_mul_cancel₀ (by positivity)]
private lemma wH_in (k₁ k₂ : Fin 4) : ⟪wH k₁, wH k₂⟫_ℂ =
    if (k₁.val % 2 = 0) ↔ (k₂.val % 2 = 0) then (2 : ℂ)
    else if k₁.val % 2 = 0 then (1 - Complex.I) else (1 + Complex.I) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; by_cases h1 : k₁.val % 2 = 0 <;>
    by_cases h2 : k₂.val % 2 = 0 <;> simp [wH, RCLike.inner_apply, h1, h2] <;> ring
private lemma wH_in2 (k₁ k₂ : Fin 4) :
    ‖⟪wH k₁, wH k₂⟫_ℂ‖ ^ 2 = if (k₁.val % 2 = 0) ↔ (k₂.val % 2 = 0) then 4 else 2 := by
  rw [wH_in]; split_ifs <;> simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] <;> norm_num
private lemma wG_in_H (m k₁ k₂ : Fin 4) : ⟪wG m k₁, wH k₂⟫_ℂ =
    (if (m.val < 2 ↔ k₁.val < 2) then (1 : ℂ) else (1 / 2 : ℂ)) * ⟪wH k₁, wH k₂⟫_ℂ := by
  have hB : Real.sqrt (wBeta m k₁) = if (m.val < 2 ↔ k₁.val < 2) then 1 else 1 / 2 := by
    dsimp [wBeta]; split_ifs <;> [exact Real.sqrt_one;
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [wG, channelVec_def, inner_smul_left, hB, Complex.conj_ofReal]; split_ifs <;> simp
private lemma wG_ne (m k₁ k₂ : Fin 4) : ⟪wG m k₁, wG m k₂⟫_ℂ ≠ 0 := by
  rw [show wG m k₂ = ((Real.sqrt (wBeta m k₂) : ℝ) : ℂ) • wH k₂ from channelVec_def _ _,
    inner_smul_right, wG_in_H]
  have hI : ⟪wH k₁, wH k₂⟫_ℂ ≠ 0 := by
    rw [wH_in]; split_ifs <;> intro h <;> have r := congrArg Complex.re h <;> norm_num at r
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (wBeta_pos m k₂)).ne')
    (mul_ne_zero (by split_ifs <;> norm_num) hI)
private lemma wA_bin : IsBinaryAssociation wAssoc := by
  rw [isBinaryAssociation_iff]; intro m k; dsimp [wAssoc]; split_ifs <;> [right; left] <;> rfl
private lemma wA_cons : IsClusterConsistent multiApClusterPartition wAssoc := by
  rw [isClusterConsistent_iff]; intro s m hm k hk; dsimp [wAssoc]
  exact ite_eq_right_iff.mpr fun h ↦ (hk (mem_in.mpr (h.symm.trans (mem_cl.mp hm)))).elim
private lemma wEpa_eq (m k : Fin 4) : benchmarkEpaPower wAssoc m k = 1 / 2 := by
  have hD : benchmarkEpaDenom wAssoc = 2 := by
    rw [benchmarkEpaDenom_def]; refine le_antisymm (Finset.sup'_le _ _ fun m' _ ↦ by
      fin_cases m' <;> (rw [Fin.sum_univ_four]; simp [wAssoc]; norm_num))
      ((show ∑ k' : Fin 4, wAssoc 0 k' = 2 by rw [Fin.sum_univ_four]; simp [wAssoc]; norm_num) ▸
        Finset.le_sup' (fun m' : Fin 4 ↦ ∑ k' : Fin 4, wAssoc m' k') (Finset.mem_univ 0))
  rw [benchmarkEpaPower_apply, hD]; norm_num
private lemma wQB_eq (m k : Fin 4) :
    wQBar1 m k = if (m.val < 2 ↔ k.val < 2) then ((1 / 2 : ℝ) : ℂ) • wH k else 0 := by
  rw [wQBar1, qBarOf_def, wEpa_eq, wQ, smul_smul]; dsimp [wAssoc]; split_ifs
  · congr 1; rw [← Complex.ofReal_mul, one_mul, one_div, Real.sqrt_inv, ← mul_inv,
      Real.mul_self_sqrt zero_le_two]; norm_num
  · simp
private lemma wPS_sq (c : ℝ) {s : Fin 2} {k : Fin 4}
    (hk : k ∈ multiApClusterPartition.usersIn s)
    (m : ↥(multiApClusterPartition.cluster s)) : wPStat c s k m ^ 2 = c ^ 2 / 2 := by
  dsimp [wPStat]; rw [statP_def, wEpa_eq, show wAssoc m.1 k = 1 by simp [wAssoc, mem_cl_in m.2 hk],
    one_mul, mul_pow, Real.sq_sqrt (by norm_num)]; ring
section
variable {M K S L : ℕ} (P : ClusterPartition M K S) (s : Fin S)
  (g qB : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
private lemma ci_smul (c : ℂ) (k₁ k₂ : Fin K) :
    clusterInner P g (fun m k ↦ c • qB m k) s k₁ k₂ = c * clusterInner P g qB s k₁ k₂ := by
  rw [clusterInner_def, clusterInner_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ inner_smul_right _ _ _
private lemma ci_des (k : Fin K) : desiredStrengthQBar P s g qB k =
    ‖clusterInner P g qB s k k‖ ^ 2 := by rw [desiredStrengthQBar_def, clusterInner_def]
private lemma ci_int (k : Fin K) : intraClusterInterfQBar P s g qB k =
    ∑ j ∈ (P.usersIn s).erase k, ‖clusterInner P g qB s k j‖ ^ 2 := by
  rw [intraClusterInterfQBar_def]; simp_rw [clusterInner_def]
private lemma ci_lk (k : Fin K) : leakageInterfQBar P s (fun _ ↦ 1) g qB k =
    ∑ j ∈ P.usersOut s, ‖clusterInner P g qB s j k‖ ^ 2 := by
  rw [leakageInterfQBar_def]; simp_rw [Real.sqrt_one, Complex.ofReal_one, one_mul, clusterInner_def]
end
private lemma wCI_qB (s : Fin 2) (k₁ : Fin 4) {k₂ : Fin 4}
    (hk₂ : k₂ ∈ multiApClusterPartition.usersIn s) :
    clusterInner multiApClusterPartition wG wQBar1 s k₁ k₂ =
      (if (k₁.val < 2 ↔ s = 0) then (1 : ℂ) else 1 / 2) * ⟪wH k₁, wH k₂⟫_ℂ := by
  rw [clusterInner_def, Finset.sum_congr rfl (g := fun _ ↦ ((1 / 2 : ℝ) : ℂ) *
      ((if (k₁.val < 2 ↔ s = 0) then (1 : ℂ) else 1 / 2) * ⟪wH k₁, wH k₂⟫_ℂ)) fun m hm ↦ by
    have hms : (m.val < 2 ↔ k₁.val < 2) ↔ (k₁.val < 2 ↔ s = 0) := by rw [mem_cl.mp hm]; tauto
    rw [wQB_eq]; simp only [mem_cl_in hm hk₂, ↓reduceIte]; rw [inner_smul_right, wG_in_H]
    simp only [hms], Finset.sum_const, nsmul_eq_mul, wCard]; push_cast; ring
private lemma wSlinr_m (s : Fin 2) {k : Fin 4} (hk : k ∈ multiApClusterPartition.usersIn s) :
    let P := multiApClusterPartition
    desiredStrengthQBar P s wG wQBar1 k = 4 ∧ intraClusterInterfQBar P s wG wQBar1 k = 2 ∧
      ∑ j ∈ P.usersIn s, ‖clusterInner P wG wQBar1 s j k‖ ^ 2 = 6 ∧
      ∑ j ∈ P.usersIn s, ‖clusterInner P wG wQBar1 s k j‖ ^ 2 = 6 ∧
      ∑ j ∈ P.usersOut s, ‖clusterInner P wG wQBar1 s j k‖ ^ 2 = 3 / 2 := by
  intro P; have hD : desiredStrengthQBar P s wG wQBar1 k = 4 := by
    rw [ci_des, wCI_qB s k hk, wH_in]; simp [mem_in.mp hk]; norm_num
  have hN (a b : Fin 4) (hb : b ∈ P.usersIn s) : ‖clusterInner P wG wQBar1 s a b‖ ^ 2 =
      (if (a.val < 2 ↔ s = 0) then (1 : ℝ) else 1 / 4) *
        (if (a.val % 2 = 0) ↔ (b.val % 2 = 0) then 4 else 2) := by
    rw [wCI_qB s a hb, norm_mul, mul_pow, wH_in2]; split_ifs <;> norm_num
  have hI1 : ∑ j ∈ P.usersIn s, ‖clusterInner P wG wQBar1 s k j‖ ^ 2 = 6 := by
    rw [Finset.sum_congr rfl fun j hj ↦ hN k j hj, sum_in]; fin_cases s <;> fin_cases k <;>
      simp_all <;> norm_num
  have hsp := Finset.add_sum_erase (P.usersIn s)
    (fun j ↦ ‖clusterInner P wG wQBar1 s k j‖ ^ 2) hk
  rw [← ci_des, ← ci_int] at hsp
  have hI2 : ∑ j ∈ P.usersIn s, ‖clusterInner P wG wQBar1 s j k‖ ^ 2 = 6 := by
    rw [Finset.sum_congr rfl fun j _ ↦ hN j k hk, sum_in]; fin_cases s <;> fin_cases k <;>
      simp_all <;> norm_num
  have hO : ∑ j ∈ P.usersOut s, ‖clusterInner P wG wQBar1 s j k‖ ^ 2 = 3 / 2 := by
    rw [Finset.sum_congr rfl fun j _ ↦ hN j k hk, sum_out]; fin_cases s <;> fin_cases k <;>
      simp_all <;> norm_num
  exact ⟨hD, by linarith, hI2, hI1, hO⟩
private lemma wInst_lt (s : Fin 2) :
    let P := multiApClusterPartition; let qBar₀ := fun m k ↦ ((1 / 2 : ℝ) : ℂ) • wQBar1 m k
    let u₁ := uOpt P s (fun _ ↦ 1) wG qBar₀ 1; let ρ₁ := rhoOpt P s (fun _ ↦ 1) wG qBar₀ 1 u₁
    qcqpObj P s (fun _ ↦ 1) wG wQBar1 (fun _ ↦ 1) ρ₁ u₁ <
      qcqpObj P s (fun _ ↦ 1) wG qBar₀ (fun _ ↦ 1) ρ₁ u₁ := by
  intro P qBar₀ u₁ ρ₁
  have hci {k : Fin 4} (hk : k ∈ P.usersIn s) : clusterInner P wG wQBar1 s k k = 2 := by
    rw [wCI_qB s k hk, wH_in]; simp [mem_in.mp hk]
  have hsc (c : ℝ) (a b : Fin 4) : ‖clusterInner P wG (fun m k ↦ (c : ℂ) • wQBar1 m k) s a b‖
      ^ 2 = c ^ 2 * ‖clusterInner P wG wQBar1 s a b‖ ^ 2 := by
    rw [ci_smul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have huρ {k : Fin 4} (hk : k ∈ P.usersIn s) : u₁ k = (8 / 23 : ℂ) ∧ ρ₁ k = 23 / 15 := by
    rcases wSlinr_m s hk with ⟨_, hI, _, _, hO⟩
    have hD : desiredStrengthQBar P s wG qBar₀ k = 1 := by
      rw [ci_des]; dsimp only [qBar₀]; rw [hsc (1 / 2), hci hk]; norm_num
    have hI0 : intraClusterInterfQBar P s wG qBar₀ k = 1 / 2 := by
      rw [ci_int, Finset.sum_congr rfl fun j _ ↦ hsc (1 / 2) k j, ← Finset.mul_sum,
        ← ci_int, hI]; norm_num
    have hL0 : leakageInterfQBar P s (fun _ ↦ 1) wG qBar₀ k = 3 / 8 := by
      rw [ci_lk, Finset.sum_congr rfl fun j _ ↦ hsc (1 / 2) j k, ← Finset.mul_sum, hO]; norm_num
    refine ⟨?_, ?_⟩
    · dsimp only [u₁]; rw [uOpt_def, hD, hI0, hL0]; dsimp only [qBar₀]; rw [ci_smul, hci hk]
      norm_num
    · dsimp only [ρ₁]; rw [rhoOpt_def, pseudoMse_uOpt_eq _ _ _ _ _ (by norm_num), slinrQBar_def,
        hD, hI0, hL0]; norm_num
  have hE (c : ℝ) : qcqpObj P s (fun _ ↦ 1) wG (fun m k ↦ (c : ℂ) • wQBar1 m k) (fun _ ↦ 1)
      ρ₁ u₁ = 2 * ((32 / 23 : ℝ) * c ^ 2 - (32 / 15 : ℝ) * c) := by
    rw [qcqpObj_def, Finset.sum_congr rfl (g := fun _ ↦ (32 / 23 : ℝ) * c ^ 2) fun k hk ↦ by
        rcases wSlinr_m s hk with ⟨_, _, hIn, _, hO⟩
        simp_rw [Real.sqrt_one, Complex.ofReal_one, one_mul, hsc c]
        rw [Finset.sum_congr rfl fun j hj ↦ by rw [(huρ hj).2, (huρ hj).1], ← Finset.mul_sum,
          ← Finset.mul_sum, hIn, ← Finset.mul_sum, hO, (huρ hk).2, (huρ hk).1]; norm_num; ring,
      sum_in, Finset.sum_congr rfl (g := fun _ ↦ (16 / 15 : ℝ) * c) fun k hk ↦ by
        rw [(huρ hk).2, (huρ hk).1, ci_smul, hci hk]; simp; ring, sum_in]; split_ifs <;> ring
  have h1 := hE 1; simp only [Complex.ofReal_one, one_smul] at h1
  rw [h1]; dsimp only [qBar₀]; rw [hE (1 / 2)]; norm_num
private lemma wStat_v (s : Fin 2) (c : ℝ) : let P := multiApClusterPartition
    ∀ k ∈ P.usersIn s, IsPhaseAligned wMu P wGStat (fun _ ↦ wQ) s k ∧
      statD wMu P wGStat (fun _ ↦ wQ) s k ⬝ᵥ wPStat c s k = 2 * c ∧
      ∑ j ∈ P.usersIn s, wPStat c s j ⬝ᵥ (statB wMu P wGStat (fun _ ↦ wQ) s k j *ᵥ wPStat c s j) +
        ∑ j ∈ P.usersOut s, wPStat c s k ⬝ᵥ
          (statF wMu P wGStat (fun _ ↦ wQ) s k j *ᵥ wPStat c s k) = (75 / 8 : ℝ) * c ^ 2 := by
  intro P; have : IsProbabilityMeasure wMu := wMu_p
  have h1 (m k₁ k₂ : Fin 4) : ∫ ω, ⟪wGStat ω m k₁, wQ m k₂⟫_ℂ ∂wMu = ⟪wG m k₁, wQ m k₂⟫_ℂ := by
    simp_rw [wGStat, inner_smul_left, Complex.conj_ofReal]; rw [wMu_int]
    simp only [Complex.real_smul, ↓reduceIte, Fin.isValue, one_ne_zero]; norm_num; ring
  have hGQ {m k : Fin 4} (hmk : m.val < 2 ↔ k.val < 2) :
      ⟪wG m k, wQ m k⟫_ℂ = ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [wQ, inner_smul_right, wG_in_H]; simp only [hmk, ↓reduceIte, wH_in, one_mul]
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]; congr 1
    rw [inv_mul_eq_iff_eq_mul₀ (by positivity), Real.mul_self_sqrt zero_le_two]
  have hp_in {k : Fin 4} (hk : k ∈ P.usersIn s) (m : ↥(P.cluster s)) :
      wPStat c s k m = c * (Real.sqrt 2)⁻¹ := by
    rw [wPStat, statP_def, wEpa_eq, show wAssoc m.1 k = 1 by simp [wAssoc, mem_cl_in m.2 hk]]
    simp [Real.sqrt_inv]
  have hQ (k₁ k₂ : Fin 4) (hk₂ : k₂ ∈ P.usersIn s) : ∫ ω, ‖∑ ℓ : ↥(P.cluster s),
      (wPStat c s k₂ ℓ : ℂ) * ⟪wGStat ω ℓ.1 k₁, wQ ℓ.1 k₂⟫_ℂ‖ ^ 2 ∂wMu =
      (5 / 4 : ℝ) * c ^ 2 * ‖clusterInner P wG wQBar1 s k₁ k₂‖ ^ 2 := by
    have hsum (ω : Fin 2) : ∑ ℓ : ↥(P.cluster s), (wPStat c s k₂ ℓ : ℂ) *
        ⟪wGStat ω ℓ.1 k₁, wQ ℓ.1 k₂⟫_ℂ = (((if ω = 0 then (3 / 2 : ℝ) else 1 / 2) : ℝ) : ℂ) *
          c * clusterInner P wG wQBar1 s k₁ k₂ := by
      rw [clusterInner_def, ← Finset.sum_coe_sort (P.cluster s), Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [hp_in hk₂, wQB_eq]; simp only [mem_cl_in ℓ.2 hk₂, ↓reduceIte]
      rw [wGStat, inner_smul_left, Complex.conj_ofReal, wQ, inner_smul_right, inner_smul_right]
      push_cast; rw [← show ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num]; ring
    simp_rw [hsum, norm_mul, mul_pow]; rw [wMu_int]
    simp only [smul_eq_mul, ↓reduceIte, Fin.isValue, one_ne_zero, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]; norm_num; ring
  intro k hk; refine ⟨?_, ?_, ?_⟩
  · rw [isPhaseAligned_iff]; intro m hm; rw [h1, hGQ (mem_cl_in hm hk)]
    exact ⟨Complex.ofReal_im _, Real.sqrt_nonneg 2⟩
  · simp only [dotProduct, statD_def, h1, hp_in hk]
    rw [Finset.sum_congr rfl (g := fun _ ↦ c) fun m _ ↦ by
        rw [hGQ (mem_cl_in m.2 hk), Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
          mul_left_comm, mul_inv_cancel₀ (by positivity), mul_one],
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, wCard]; norm_num
  · rcases wSlinr_m s hk with ⟨_, _, _, hIn, hOut⟩
    rw [Finset.sum_congr rfl fun j hj ↦ (statB_quadForm_eq wMu P wGStat (fun _ ↦ wQ) s k j
        (wPStat c s j) (fun _ _ ↦ .of_finite)).trans (hQ k j hj),
      Finset.sum_congr rfl fun j _ ↦ (statF_quadForm_eq wMu P wGStat (fun _ ↦ wQ) s k j
        (wPStat c s k) (fun _ _ ↦ .of_finite)).trans (hQ j k hk),
      ← Finset.mul_sum, ← Finset.mul_sum, hIn, hOut]; ring
private lemma wStat_lt (s : Fin 2) : let P := multiApClusterPartition
    let u₁ := fun k ↦ statUOpt wMu P wGStat (fun _ ↦ wQ) s 1 (wPStat (1 / 2) s) k
    let ρ₁ := fun k ↦ statRhoOpt wMu P wGStat (fun _ ↦ wQ) s 1 (u₁ k) (wPStat (1 / 2) s) k
    statQcqpObj wMu P wGStat (fun _ ↦ wQ) s 1 (fun _ ↦ 1) ρ₁ u₁ (wPStat (3 / 4) s) <
      statQcqpObj wMu P wGStat (fun _ ↦ wQ) s 1 (fun _ ↦ 1) ρ₁ u₁ (wPStat (1 / 2) s) := by
  intro P u₁ ρ₁; have : IsProbabilityMeasure wMu := wMu_p
  have huρ {k : Fin 4} (hk : k ∈ P.usersIn s) : u₁ k = 32 / 107 ∧ ρ₁ k = 107 / 75 := by
    obtain ⟨hA, hd, hQ⟩ := wStat_v s (1 / 2) k hk
    exact ⟨by dsimp [u₁]; rw [statUOpt_def, hd, hQ]; norm_num, by
      dsimp [ρ₁]; rw [statRhoOpt_def, statMse_uOpt_eq wMu P wGStat (fun _ ↦ wQ) s hk (by norm_num)
        (wPStat (1 / 2) s) hA (fun _ ↦ .of_finite) (fun _ _ _ _ ↦ .of_finite)
        (fun _ _ _ _ ↦ .of_finite), statSlinr_def, statSlinrDenom_def, hd, hQ]; norm_num⟩
  have hE (c : ℝ) : statQcqpObj wMu P wGStat (fun _ ↦ wQ) s 1 (fun _ ↦ 1) ρ₁ u₁ (wPStat c s) =
      2 * ((107 / 75 : ℝ) * (32 / 107) ^ 2 * ((75 / 8) * c ^ 2 + 1) -
        2 * (107 / 75) * (32 / 107) * (2 * c)) := by
    rw [statQcqpObj_def, Finset.sum_congr rfl fun k hk ↦ by
      obtain ⟨_, hd, hQ⟩ := wStat_v s c k hk
      rw [(huρ hk).2, (huρ hk).1, hd, one_mul, mul_one, hQ], sum_in]; split_ifs <;> ring
  rw [hE (1 / 2), hE (3 / 4)]; norm_num
/-- Joint intended-domain multi-cluster non-vacuity witness on `multiApClusterPartition`,
simultaneously inhabiting max-`β` selection, EPA feasibility, mixed-integer/continuous
feasibility, positive instantaneous and statistical SLINR with nonzero inter-cluster leakage,
modulation rate capping, phase alignment, and strict WMMSE BCD monotonicity steps. -/
theorem joint_multiCluster_nonvacuity :
    ∃ (β a η : Fin 4 → Fin 4 → ℝ) (g q qBar₀ qBar₁ : Fin 4 → Fin 4 → EuclideanSpace ℂ (Fin 2))
      (σ2 Pmax Kmax Mmo ε : ℝ) (t w ρ₀ : Fin 4 → ℝ) (u₀ : Fin 4 → ℂ) (μ : Measure (Fin 2))
      (gStat qStat : Fin 2 → Fin 4 → Fin 4 → EuclideanSpace ℂ (Fin 2)) (ρ₀Stat u₀Stat : Fin 4 → ℝ)
      (p₀Stat p₁Stat : ∀ s : Fin 2, Fin 4 → ↥(multiApClusterPartition.cluster s) → ℝ),
      let P := multiApClusterPartition
      (0 < σ2 ∧ 1 ≤ Pmax ∧ 0 < Kmax ∧ 1 < Mmo ∧ 0 < ε) ∧ (∀ m k, 0 < β m k) ∧ (∀ k, 0 < w k) ∧
      (∀ k, 0 < ρ₀ k) ∧ (∀ k, 0 < ρ₀Stat k) ∧ (∀ s, (P.cluster s).card = 2) ∧
      (∀ m k₁ k₂, ⟪g m k₁, g m k₂⟫_ℂ ≠ 0) ∧ qBar₀ ≠ qBar₁ ∧ gStat 0 ≠ gStat 1 ∧
      (∀ s, p₀Stat s ≠ p₁Stat s) ∧ (∀ k, selectClusterMaxBeta P β k = P.userCluster k) ∧
      IsBinaryAssociation a ∧ IsClusterConsistent P a ∧ η = benchmarkEpaPower a ∧
      (∀ m k, ‖q m k‖ = 1) ∧ (∀ s : Fin 2, IsFeasibleProb19 P s Pmax Kmax a η q ∧
        IsFeasibleProb25 P s Pmax Kmax qBar₀ ∧ IsFeasibleProb25 P s Pmax Kmax qBar₁ ∧
        IsFeasibleProb29 P s Pmax Kmax (fun m k ↦ reweightedWeight ε (qBar₁ m k)) qBar₁ ∧
        (∀ m ∈ P.cluster s, ∀ k ∈ P.usersIn s, qBar₁ m k ≠ 0) ∧
        (∀ k ∈ P.usersIn s, 0 < desiredStrengthQBar P s g qBar₁ k ∧
          0 < intraClusterInterfQBar P s g qBar₁ k ∧ 0 < leakageInterfQBar P s t g qBar₁ k ∧
          0 < slinrQBar P s t g qBar₁ σ2 k ∧
          0 < postProcessRate (pseudoSEQBar P s t g qBar₁ σ2 k) Mmo ∧
          postProcessRate (pseudoSEQBar P s t g qBar₁ σ2 k) Mmo ≤ Real.logb 2 Mmo) ∧
        (let u₁ := uOpt P s t g qBar₀ σ2; let ρ₁ := rhoOpt P s t g qBar₀ σ2 u₁
         qcqpObj P s t g qBar₁ w ρ₁ u₁ < qcqpObj P s t g qBar₀ w ρ₁ u₁ ∧
         wmmseObj P s t g qBar₁ σ2 w ρ₁ u₁ ≤ wmmseObj P s t g qBar₀ σ2 w ρ₀ u₀ ∧
         weightedSumPseudoSEQBar P s t g qBar₀ σ2 w ≤
           weightedSumPseudoSEQBar P s t g qBar₁ σ2 w)) ∧
      IsProbabilityMeasure μ ∧ (∀ s : Fin 2, ∀ k ∈ P.usersIn s,
        IsPhaseAligned μ P gStat qStat s k ∧ 0 < statSlinr μ P gStat qStat s σ2 (p₁Stat s) k) ∧
      (∀ s : Fin 2, (∀ k ∈ P.usersIn s, ∀ m, 0 ≤ p₀Stat s k m ∧ 0 ≤ p₁Stat s k m) ∧
        (∀ m, ∑ k ∈ P.usersIn s, p₁Stat s k m ^ 2 ≤ Pmax) ∧
        let u₁ := fun k ↦ statUOpt μ P gStat qStat s σ2 (p₀Stat s) k
        let ρ₁ := fun k ↦ statRhoOpt μ P gStat qStat s σ2 (u₁ k) (p₀Stat s) k
        statQcqpObj μ P gStat qStat s σ2 w ρ₁ u₁ (p₁Stat s) <
          statQcqpObj μ P gStat qStat s σ2 w ρ₁ u₁ (p₀Stat s) ∧
        statWmmseObj μ P gStat qStat s σ2 w ρ₁ u₁ (p₁Stat s) ≤
          statWmmseObj μ P gStat qStat s σ2 w ρ₀Stat u₀Stat (p₀Stat s) ∧
        ∑ k ∈ P.usersIn s, w k * statPseudoSE μ P gStat qStat s σ2 (p₀Stat s) k ≤
          ∑ k ∈ P.usersIn s, w k * statPseudoSE μ P gStat qStat s σ2 (p₁Stat s) k) := by
  let P := multiApClusterPartition
  let qBar₀ : Fin 4 → Fin 4 → EuclideanSpace ℂ (Fin 2) := fun m k ↦ ((1 / 2 : ℝ) : ℂ) • wQBar1 m k
  refine ⟨wBeta, wAssoc, benchmarkEpaPower wAssoc, wG, wQ, qBar₀, wQBar1, 1, 1, 2, 32, 1 / 2,
    (fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 0), wMu, wGStat, (fun _ ↦ wQ),
    (fun _ ↦ 1), (fun _ ↦ 0), wPStat (1 / 2), wPStat (3 / 4), ?_⟩
  have : IsProbabilityMeasure wMu := wMu_p
  have hF19 (s : Fin 2) : IsFeasibleProb19 P s 1 2 wAssoc (benchmarkEpaPower wAssoc) wQ :=
    benchmarkEpa_isFeasibleProb19 P s le_rfl wA_bin (fun m _ ↦ by
      rw [sum_in]; split_ifs <;> fin_cases m <;> simp [wAssoc] <;> norm_num)
      fun m _ k _ ↦ (wQ_norm m k).le
  have hgStat_ne : wGStat 0 ≠ wGStat 1 := fun hEq ↦ wG_ne 0 0 0 (by
    have h : (((3 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ)) • wG 0 0 = 0 := by
      rw [sub_smul, sub_eq_zero]; exact congrArg (· 0 0) hEq
    rw [show (((3 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ)) = 1 by norm_num, one_smul] at h; simp [h])
  have hpStat_ne (s : Fin 2) : wPStat (1 / 2) s ≠ wPStat (3 / 4) s := fun hEq ↦ by
    fin_cases s <;> [have h := congrArg (fun f ↦ f 0 ⟨0, by simp⟩ ^ 2) hEq;
      have h := congrArg (fun f ↦ f 2 ⟨2, by simp⟩ ^ 2) hEq] <;>
      rw [wPS_sq (1 / 2) (by simp), wPS_sq (3 / 4) (by simp)] at h <;> norm_num at h
  have hSel (k : Fin 4) : selectClusterMaxBeta P wBeta k = P.userCluster k :=
    selectClusterMaxBeta_eq_of_strict _ _ _ fun t ht ↦ by
      rw [clusterBetaSum_def, clusterBetaSum_def]
      fin_cases t <;> fin_cases k <;> simp_all [P, wBeta, Finset.sum_pair (by decide :
        (0 : Fin 4) ≠ 1), Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)] <;> norm_num
  have hAct (s : Fin 2) : ∀ m ∈ P.cluster s, ∀ k ∈ P.usersIn s, wQBar1 m k ≠ 0 := by
    intro m hm k hk h0
    have hn : ‖wQBar1 m k‖ ^ 2 = 1 / 2 := by
      rw [wQB_eq]; simp [mem_cl_in hm hk, norm_smul, mul_pow, wH_norm_sq]; norm_num
    rw [h0, norm_zero] at hn; norm_num at hn
  have hq0_ne : qBar₀ ≠ wQBar1 := fun hEq ↦ hAct 0 0 (mem_cl.mpr (by simp)) 0
    (mem_in.mpr (by simp)) ((smul_eq_zero_iff_right (by norm_num : ((-1 / 2 : ℝ) : ℂ) ≠ 0)).mp
      (by have h : ((1 / 2 : ℝ) : ℂ) • wQBar1 0 0 = wQBar1 0 0 := congrArg (· 0 0) hEq
          rw [show ((-1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) - 1 by norm_num, sub_smul, one_smul,
            h, sub_self]))
  refine ⟨⟨by norm_num, le_rfl, by norm_num, by norm_num, by norm_num⟩, wBeta_pos,
    fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, wCard, wG_ne, hq0_ne,
    hgStat_ne, hpStat_ne, hSel, wA_bin, wA_cons, rfl, wQ_norm, ?_, wMu_p, ?_, ?_⟩
  · intro s
    have h25_1 : IsFeasibleProb25 P s 1 2 wQBar1 := (prob19_to_prob25 P s (fun _ ↦ 1) wG 1 1 2
      (fun _ ↦ 1) wAssoc (benchmarkEpaPower wAssoc) wQ (hF19 s)).1
    have hQcqp := wInst_lt s
    have hAlg1 := algorithm1_bcd_monotone P s (fun _ ↦ 1) wG qBar₀ wQBar1 (by norm_num)
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_lt_one) (fun _ ↦ 0) hQcqp.le
    refine ⟨hF19 s, ?_, h25_1, ?_, hAct s, fun k hk ↦ ?_, hQcqp, hAlg1.1, hAlg1.2⟩
    · rw [isFeasibleProb25_iff]; exact ⟨fun m hm ↦ le_trans (Finset.sum_le_sum fun k _ ↦ by
          dsimp only [qBar₀]
          rw [norm_smul, mul_pow]; norm_num; nlinarith [sq_nonneg ‖wQBar1 m k‖])
        (((isFeasibleProb25_iff ..).mp h25_1).1 m hm), fun m _ ↦ le_trans (Finset.sum_le_sum
        fun k _ ↦ l0Indicator_le_one _) (by rw [sum_in]; split_ifs <;> norm_num)⟩
    · rw [isFeasibleProb29_iff]; exact ⟨((isFeasibleProb25_iff ..).mp h25_1).1, fun m _ ↦
        (Finset.sum_le_sum fun k _ ↦ (reweightedWeight_mul_norm_sq_lt_one (by norm_num)
          (wQBar1 m k)).le).trans (by rw [sum_in]; split_ifs <;> norm_num)⟩
    · rcases wSlinr_m s hk with ⟨hD, hI, _, _, hOut⟩
      have hL : leakageInterfQBar P s (fun _ ↦ 1) wG wQBar1 k = 3 / 2 := by rw [ci_lk, hOut]
      have hS : slinrQBar P s (fun _ ↦ 1) wG wQBar1 1 k = 8 / 9 := by
        rw [slinrQBar_def, hD, hI, hL]; norm_num
      exact ⟨by linarith, by linarith, by linarith, by linarith, by
        rw [postProcessRate_def, pseudoSEQBar_def, hS, logb_two_thirtyTwo]
        exact lt_min (Real.logb_pos one_lt_two (by norm_num)) (by norm_num),
        postProcessRate_le_logb _ _⟩
  · intro s k hk; obtain ⟨hA, hd, hQ⟩ := wStat_v s (3 / 4) k hk
    exact ⟨hA, by rw [statSlinr_def, statSlinrDenom_def, hd, hQ]; norm_num⟩
  · intro s
    have hQcqp2 := wStat_lt s
    have hAlg2 := algorithm2_bcd_monotone wMu P wGStat (fun _ ↦ wQ) s (by norm_num) (fun _ ↦ 1)
      (fun _ ↦ 1) (fun _ ↦ 0) (wPStat (1 / 2) s) (wPStat (3 / 4) s) (fun _ _ ↦ zero_le_one)
      (fun _ _ ↦ zero_lt_one) (fun k hk ↦ (wStat_v s (1 / 2) k hk).1) (fun _ _ _ ↦ .of_finite)
      (fun _ _ _ _ _ _ ↦ .of_finite) (fun _ _ _ _ _ _ ↦ .of_finite) hQcqp2.le
    refine ⟨?_, ?_, hQcqp2, hAlg2.1, hAlg2.2⟩
    · intro k _ m; dsimp [wPStat]; rw [statP_def]
      exact ⟨mul_nonneg (by norm_num) (mul_nonneg (wA_bin.nonneg _ _) (Real.sqrt_nonneg _)),
        mul_nonneg (by norm_num) (mul_nonneg (wA_bin.nonneg _ _) (Real.sqrt_nonneg _))⟩
    · intro m; rw [Finset.sum_congr rfl fun k hk ↦ wPS_sq (3 / 4) hk m, sum_in]
      split_ifs <;> norm_num
end JointWitness
end Papers.arxiv_2510_16432
end
