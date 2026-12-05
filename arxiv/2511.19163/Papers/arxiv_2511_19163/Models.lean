module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanqin Nie, Kai Tu, Minglu Ye, Shuqin Sun,
   "A double iteratively reweighted algorithm for solving group sparse nonconvex optimization
   models", arXiv:2511.19163 (v1), https://arxiv.org/abs/2511.19163. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19163.AdmmTermination
public import Papers.arxiv_2511_19163.Appendix
public import Papers.arxiv_2511_19163.Convergence
public import Papers.arxiv_2511_19163.Stationarity

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Concrete Section 5 Optimization Models and Intended-Domain Instantiation

This module formalizes the concrete logarithmic group-sparse optimization models, coordinatewise
specializations, squared-norm Bregman optimality-distance reductions, Algorithm 1 global
convergence corollaries, and explicit multi-group witnesses from Section 5 of Wanqin Nie, Kai Tu,
Minglu Ye, and Shuqin Sun, *"A double iteratively reweighted algorithm for solving group sparse
nonconvex optimization models"*, `arXiv:2511.19163v1`, under standard Lean axioms. Specifically, it
computes the right-hand derivatives and extended-real suprema of `logPenalty`, `cauchyLoss`, and
`linearLoss`, establishes automatic constraint-level non-degeneracy (`IsSigmaNonDegenerate`) for
Cauchy and linear residual losses, characterizes full row rank by linear independence of the matrix
rows, verifies the standing model assumptions, Mangasarian–Fromovitz constraint qualification,
capped-logarithmic reformulation equivalence, KKT stationarity of local and global minimizers, and
Algorithm 1 existence and accumulation-point stationarity (Theorem 2) for Models (38)–(41), and
instantiates all hypotheses end-to-end on an explicit `m = 2, n = 4, q = 2` two-block system.

## Main declarations

- `Papers.arxiv_2511_19163.logPenalty`, `cauchyLoss`, `linearLoss`,
  `isPenaltyPsi_logPenalty`, `isLossPhi_cauchyLoss`, `isLossPhi_linearLoss`,
  `mem_feasibleSet_linearLoss_iff_norm_le`, `mem_moreauYosidaResolvent_coe_iff`:
  concrete Section 5 penalty/loss profiles, verification of `IsPenaltyPsi` and `IsLossPhi`,
  identification of the Euclidean residual-ball constraint with `feasibleSet linearLoss`, and
  real-valued characterization of `TauCeti.moreauYosidaResolvent`.
- `Papers.arxiv_2511_19163.derivWithin_logPenalty`, `derivWithin_cauchyLoss`,
  `derivWithin_linearLoss`, `tendsto_cauchyLoss_atTop`, `lossSupEReal_cauchyLoss`,
  `isSigmaNonDegenerate_cauchyLoss`, `lossSupEReal_linearLoss`,
  `isSigmaNonDegenerate_linearLoss`, `rank_eq_iff_linearIndependent_rowVec`:
  closed-form right derivatives on `[0, ∞)`, unbounded loss suprema `φ̄ = ⊤`, automatic constraint
  non-degeneracy for all `m` and `σ`, and equivalence of full row rank with row linear independence.
- `Papers.arxiv_2511_19163.groupPenaltyObj_logPenalty`, `residualLoss_cauchyLoss`,
  `isModelAssumption_cauchyLoss`, `holdsMFCQ_cauchyLoss`,
  `exists_globalMin_and_isStationaryPoint_cauchyLoss`, `exists_isGirRun_cauchyLoss`,
  `isStationaryPoint_of_mapClusterPt_cauchyLoss`:
  standing assumptions, MFCQ, nonempty bounded global solution sets, capped-log equivalence, local
  and global KKT stationarity, and Algorithm 1 accumulation-point stationarity for Models (38)/(41).
- `Papers.arxiv_2511_19163.singletonPartition`, `isGroupPartition_singletonPartition`,
  `norm_groupBlock_singletonPartition`, `groupPenaltyObj_singletonPartition`,
  `groupPenaltyObj_logPenalty_singletonPartition`,
  `exists_globalMin_and_isStationaryPoint_singletonPartition`,
  `exists_isGirRun_singletonPartition`, `isStationaryPoint_of_mapClusterPt_singletonPartition`:
  reduction of Problem (38) under singleton groups `q = n` to the coordinatewise model (39).
- `Papers.arxiv_2511_19163.isModelAssumption_linearLoss`, `holdsMFCQ_linearLoss`,
  `exists_globalMin_and_isStationaryPoint_linearLoss`, `exists_isGirRun_linearLoss`,
  `isStationaryPoint_of_mapClusterPt_linearLoss`,
  `infDist_girOptimalitySet_le_sqrt_of_bregmanSetDist_le`,
  `bregmanSetDist_norm_sq_girOptimalitySet_le_iff`:
  verification and Algorithm 1 convergence of Model (40) under Euclidean residual-ball constraints
  `‖Ax - b‖ ≤ √σ`, and squared-norm Bregman distance reduction `D_{‖·‖^2}(S, 0) ≤ ε_k`.
- `Papers.arxiv_2511_19163.modelWitnessPartition`, `modelWitnessMatrix`, `modelWitnessRhs`,
  `modelWitnessSigma`, `modelWitnessTauSeq`, `modelWitnessMuSeq`,
  `exists_girRun_and_stationary_clusterPt_modelWitness_cauchy`,
  `exists_girRun_and_stationary_clusterPt_modelWitness_linear`,
  `theorem2_modelWitness_cauchy`, `theorem2_modelWitness_linear`:
  concrete `m = 2, n = 4, q = 2` intended-domain instantiation for Cauchy and linear losses.

## Source correspondence

- Section 5 Cauchy-constrained log-sum group-sparse models (38) and (41)
  (`\label{problem in experiment}`, `main.tex:1352-1362,1580-1585`):
  `derivWithin_logPenalty`, `derivWithin_cauchyLoss`, `tendsto_cauchyLoss_atTop`,
  `lossSupEReal_cauchyLoss`, `isSigmaNonDegenerate_cauchyLoss`,
  `rank_eq_iff_linearIndependent_rowVec`, `groupPenaltyObj_logPenalty`,
  `residualLoss_cauchyLoss`, `isModelAssumption_cauchyLoss`, `holdsMFCQ_cauchyLoss`,
  `exists_globalMin_and_isStationaryPoint_cauchyLoss`, `exists_isGirRun_cauchyLoss`,
  `isStationaryPoint_of_mapClusterPt_cauchyLoss`.
- Section 5 coordinatewise non-grouped specialization (39)
  (`\label{SSQmodleinexperiment}`, `main.tex:1391-1399`):
  `singletonPartition`, `isGroupPartition_singletonPartition`,
  `norm_groupBlock_singletonPartition`, `groupPenaltyObj_singletonPartition`,
  `groupPenaltyObj_logPenalty_singletonPartition`,
  `exists_globalMin_and_isStationaryPoint_singletonPartition`,
  `exists_isGirRun_singletonPartition`, `isStationaryPoint_of_mapClusterPt_singletonPartition`.
- Section 5 squared-norm Bregman stopping criterion reduction (`main.tex:1418-1421`):
  `infDist_girOptimalitySet_le_sqrt_of_bregmanSetDist_le`,
  `bregmanSetDist_norm_sq_girOptimalitySet_le_iff`.
- Section 5 Euclidean-ball-constrained log-sum group-sparse model (40)
  (`\label{problem in experiment-2}`, `main.tex:1515-1522`):
  `derivWithin_linearLoss`, `lossSupEReal_linearLoss`, `isSigmaNonDegenerate_linearLoss`,
  `isModelAssumption_linearLoss`, `holdsMFCQ_linearLoss`,
  `exists_globalMin_and_isStationaryPoint_linearLoss`, `exists_isGirRun_linearLoss`,
  `isStationaryPoint_of_mapClusterPt_linearLoss`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_19163

open Filter Set InnerProductSpace
open scoped Topology RealInnerProductSpace Matrix

noncomputable section

/-! ### Right-hand derivatives, unbounded loss suprema, and row-independence characterization -/

/-- Closed-form right-hand derivative `derivWithin (logPenalty ε) (Set.Ici 0) t = 1 / (ε + t)`
for `ε > 0` and `t ≥ 0`. -/
theorem derivWithin_logPenalty {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    derivWithin (logPenalty ε) (Set.Ici 0) t = 1 / (ε + t) := by
  have haff : HasDerivAt (fun u : ℝ ↦ 1 + u / ε) (0 + 1 / ε) t :=
    (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).div_const ε)
  have hpos : 0 < 1 + t / ε := by positivity
  have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u / ε))
      ((1 + t / ε)⁻¹ * (0 + 1 / ε)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log hpos.ne').comp t haff
  have hderiv_eq : (1 + t / ε)⁻¹ * (0 + 1 / ε) = 1 / (ε + t) := by
    have hεt : ε + t ≠ 0 := by positivity
    field_simp [hε.ne', hεt]
    ring
  rw [hderiv_eq] at hlog
  have hwithin : HasDerivWithinAt (logPenalty ε) (1 / (ε + t)) (Set.Ici 0) t :=
    hlog.hasDerivWithinAt.congr (fun _ hu ↦ logPenalty_of_nonneg hu) (logPenalty_of_nonneg ht)
  exact hwithin.derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Closed-form right-hand derivative `derivWithin (cauchyLoss δ) (Set.Ici 0) t = 1 / (δ^2 + t)`
for `δ ≠ 0` and `t ≥ 0`. -/
theorem derivWithin_cauchyLoss_of_ne_zero {δ t : ℝ} (hδ : δ ≠ 0) (ht : 0 ≤ t) :
    derivWithin (cauchyLoss δ) (Set.Ici 0) t = 1 / (δ ^ 2 + t) := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
  have hd : HasDerivWithinAt (logPenalty (δ ^ 2)) (1 / (δ ^ 2 + t)) (Set.Ici 0) t := by
    rw [← derivWithin_logPenalty hδ2 ht]
    exact (isPenaltyPsi_logPenalty hδ2).hasDerivWithinAt ht
  have hc : HasDerivWithinAt (cauchyLoss δ) (1 / (δ ^ 2 + t)) (Set.Ici 0) t :=
    hd.congr (fun _ hu ↦ cauchyLoss_eq_logPenalty_of_nonneg δ hu)
      (cauchyLoss_eq_logPenalty_of_nonneg δ ht)
  exact hc.derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Closed-form right-hand derivative `derivWithin (cauchyLoss δ) (Set.Ici 0) t = 1 / (δ^2 + t)`
for `δ > 0` and `t ≥ 0`. -/
theorem derivWithin_cauchyLoss {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    derivWithin (cauchyLoss δ) (Set.Ici 0) t = 1 / (δ ^ 2 + t) :=
  derivWithin_cauchyLoss_of_ne_zero hδ.ne' ht

/-- On `[0, ∞)`, the identity loss `linearLoss` has right-hand derivative `1`. -/
theorem derivWithin_linearLoss {t : ℝ} (ht : 0 ≤ t) :
    derivWithin linearLoss (Set.Ici 0) t = 1 := by
  have hd : HasDerivWithinAt linearLoss 1 (Set.Ici 0) t :=
    (hasDerivAt_id t).hasDerivWithinAt.congr (fun u _ ↦ linearLoss_apply u) (linearLoss_apply t)
  exact hd.derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma lossSupEReal_eq_top_of_tendsto_atTop {φ : ℝ → ℝ}
    (hlim : Tendsto φ atTop atTop) :
    lossSupEReal φ = ⊤ := by
  by_contra hne_top
  have hle0 : (φ 0 : EReal) ≤ lossSupEReal φ := by
    rw [lossSupEReal_def]
    exact le_biSup (fun t ↦ (φ t : EReal)) (Set.mem_Ici.mpr le_rfl)
  have hne_bot : lossSupEReal φ ≠ ⊥ :=
    ne_bot_of_gt (lt_of_lt_of_le (EReal.coe_ne_bot (φ 0)).bot_lt hle0)
  let M : ℝ := (lossSupEReal φ).toReal
  have hM : (M : EReal) = lossSupEReal φ := EReal.coe_toReal hne_top hne_bot
  obtain ⟨t, ht_ge, ht_nn⟩ :=
    ((tendsto_atTop.mp hlim (M + 1)).and (eventually_ge_atTop (0 : ℝ))).exists
  have hle_M : (φ t : EReal) ≤ (M : EReal) := by
    rw [hM, lossSupEReal_def]
    exact le_biSup (fun u ↦ (φ u : EReal)) ht_nn
  linarith [EReal.coe_le_coe_iff.mp hle_M]

private lemma isSigmaNonDegenerate_of_lossSupEReal_eq_top {φ : ℝ → ℝ}
    (htop : lossSupEReal φ = ⊤) (m : ℕ) (σ : ℝ) :
    IsSigmaNonDegenerate φ m σ := by
  rw [isSigmaNonDegenerate_iff]
  intro k hk
  have hk_pos : (0 : EReal) < (k : EReal) := by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    exact EReal.coe_pos.mpr (by exact_mod_cast lt_of_lt_of_le zero_lt_one hk1)
  rw [htop, EReal.mul_top_of_pos hk_pos]
  exact EReal.coe_ne_top σ

/-- For any `δ ≠ 0`, `cauchyLoss δ t = log(1 + t / δ^2)` diverges to `+∞` as `t → +∞`. -/
theorem tendsto_cauchyLoss_atTop_of_ne_zero {δ : ℝ} (hδ : δ ≠ 0) :
    Tendsto (cauchyLoss δ) atTop atTop := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
  have hlin : Tendsto (fun t : ℝ ↦ 1 + t / δ ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (tendsto_id.atTop_div_const hδ2)
  simpa only [Function.comp_def, ← cauchyLoss_def] using Real.tendsto_log_atTop.comp hlin

/-- For any `δ > 0`, `cauchyLoss δ` diverges to `+∞` as `t → +∞`. -/
theorem tendsto_cauchyLoss_atTop {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (cauchyLoss δ) atTop atTop :=
  tendsto_cauchyLoss_atTop_of_ne_zero hδ.ne'

/-- For any `δ ≠ 0`, the extended-real supremum `lossSupEReal (cauchyLoss δ)` equals `⊤`. -/
theorem lossSupEReal_cauchyLoss_of_ne_zero {δ : ℝ} (hδ : δ ≠ 0) :
    lossSupEReal (cauchyLoss δ) = ⊤ :=
  lossSupEReal_eq_top_of_tendsto_atTop (tendsto_cauchyLoss_atTop_of_ne_zero hδ)

/-- For any `δ > 0`, the extended-real supremum `lossSupEReal (cauchyLoss δ)` equals `⊤`. -/
theorem lossSupEReal_cauchyLoss {δ : ℝ} (hδ : 0 < δ) :
    lossSupEReal (cauchyLoss δ) = ⊤ :=
  lossSupEReal_cauchyLoss_of_ne_zero hδ.ne'

/-- For any `δ ≠ 0`, `cauchyLoss δ` satisfies `IsSigmaNonDegenerate` for all `m : ℕ` and `σ : ℝ`. -/
theorem isSigmaNonDegenerate_cauchyLoss_of_ne_zero {δ : ℝ} (hδ : δ ≠ 0) (m : ℕ) (σ : ℝ) :
    IsSigmaNonDegenerate (cauchyLoss δ) m σ :=
  isSigmaNonDegenerate_of_lossSupEReal_eq_top (lossSupEReal_cauchyLoss_of_ne_zero hδ) m σ

/-- For any `δ > 0`, `cauchyLoss δ` satisfies `IsSigmaNonDegenerate` for all `m : ℕ` and `σ : ℝ`. -/
theorem isSigmaNonDegenerate_cauchyLoss {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (σ : ℝ) :
    IsSigmaNonDegenerate (cauchyLoss δ) m σ :=
  isSigmaNonDegenerate_cauchyLoss_of_ne_zero hδ.ne' m σ

/-- The extended-real supremum `lossSupEReal linearLoss` over `[0, ∞)` equals `⊤`. -/
@[simp]
theorem lossSupEReal_linearLoss :
    lossSupEReal linearLoss = ⊤ := by
  refine lossSupEReal_eq_top_of_tendsto_atTop ?_
  rw [linearLoss_def]
  exact tendsto_id

/-- The identity profile `linearLoss` satisfies `IsSigmaNonDegenerate` for all `m : ℕ` and `σ : ℝ`.
-/
theorem isSigmaNonDegenerate_linearLoss (m : ℕ) (σ : ℝ) :
    IsSigmaNonDegenerate linearLoss m σ :=
  isSigmaNonDegenerate_of_lossSupEReal_eq_top lossSupEReal_linearLoss m σ

/-- A matrix `A : Matrix (Fin m) (Fin n) ℝ` has full row rank `m` if and only if its Euclidean row
vectors `rowVec A : Fin m → EuclideanSpace ℝ (Fin n)` are linearly independent over `ℝ`. -/
theorem rank_eq_iff_linearIndependent_rowVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A.rank = m ↔ LinearIndependent ℝ (rowVec A) := by
  constructor
  · exact linearIndependent_rowVec_of_rank_eq
  · intro hli
    have hinj : Function.Injective A.vecMul := by
      intro c d hcd
      have hsum_zero : ∑ i : Fin m, (c - d) i • rowVec A i = 0 := by
        ext j
        have hcoord : (∑ i : Fin m, (c - d) i • rowVec A i) j =
            ∑ i : Fin m, (c i - d i) * A i j := by
          change (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
            (∑ i : Fin m, (c - d) i • rowVec A i)) j = _
          rw [map_sum]
          simp [rowVec_def]
        have hvec_j : (A.vecMul c) j = (A.vecMul d) j := congrFun hcd j
        simp only [Matrix.vecMul, dotProduct] at hvec_j
        have hsub : ∑ i : Fin m, (c i - d i) * A i j = 0 := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, hvec_j, sub_self]
        simpa [hcoord] using hsub
      have hzero := Fintype.linearIndependent_iff.mp hli (c - d) hsum_zero
      ext i
      exact sub_eq_zero.mp (hzero i)
    have hcard := (Matrix.rank_eq_card_iff_vecMul_injective (B := A)).mpr hinj
    simpa using hcard

/-! ### Section 5 concrete models (38)–(41) and squared-norm Bregman distance reduction -/

/-- Explicit sum expansion `∑ i, log(1 + ‖x_{𝒢_i}‖ / ε)` of the logarithmic group objective. -/
theorem groupPenaltyObj_logPenalty {n q : ℕ} (ε : ℝ) (𝒢 : Fin q → Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    groupPenaltyObj (logPenalty ε) 𝒢 x =
      ∑ i : Fin q, Real.log (1 + ‖groupBlock 𝒢 i x‖ / ε) := by
  rw [groupPenaltyObj_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact logPenalty_of_nonneg (norm_nonneg _)

/-- Explicit sum expansion `∑ i, log(1 + (a_i^T x - b_i)^2 / δ^2)` of the Cauchy residual loss. -/
theorem residualLoss_cauchyLoss {m n : ℕ} (δ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    residualLoss (cauchyLoss δ) A b x =
      ∑ i : Fin m, Real.log (1 + (⟪rowVec A i, x⟫_ℝ - b i) ^ 2 / δ ^ 2) := by
  rw [residualLoss_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact cauchyLoss_def δ _

/-- Verification of `IsModelAssumption` for the logarithmic group penalty `logPenalty ε` and Cauchy
residual loss `cauchyLoss δ`. -/
theorem isModelAssumption_cauchyLoss {m n : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : LinearIndependent ℝ (rowVec A))
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (hσ_pos : 0 < σ)
    (hσ_lt : σ < ∑ i : Fin m, Real.log (1 + (b i) ^ 2 / δ ^ 2)) :
    IsModelAssumption (logPenalty ε) (cauchyLoss δ) A b σ := by
  rw [isModelAssumption_iff]
  refine ⟨isPenaltyPsi_logPenalty hε, isLossPhi_cauchyLoss hδ,
    (rank_eq_iff_linearIndependent_rowVec A).mpr hA, hσ_pos, ?_⟩
  simpa only [cauchyLoss_def] using hσ_lt

/-- Verification of the Mangasarian–Fromovitz constraint qualification `HoldsMFCQ` for the Cauchy
residual constraint. -/
theorem holdsMFCQ_cauchyLoss {m n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : LinearIndependent ℝ (rowVec A))
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (hσ_pos : 0 < σ)
    (hσ_lt : σ < ∑ i : Fin m, Real.log (1 + (b i) ^ 2 / δ ^ 2)) :
    HoldsMFCQ (cauchyLoss δ) A b σ :=
  holdsMFCQ_of_isSigmaNonDegenerate
    (isModelAssumption_cauchyLoss zero_lt_one hδ hA hσ_pos hσ_lt)
    (isSigmaNonDegenerate_cauchyLoss hδ m σ)

/-- Existence, boundedness, capped-logarithmic equivalence, and KKT stationarity of local and
global minimizers under logarithmic group penalty `logPenalty ε` and Cauchy residual loss
`cauchyLoss δ`. -/
theorem exists_globalMin_and_isStationaryPoint_cauchyLoss {m n q : ℕ} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) {𝒢 : Fin q → Finset (Fin n)} (h𝒢 : IsGroupPartition 𝒢)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : LinearIndependent ℝ (rowVec A))
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (hσ_pos : 0 < σ)
    (hσ_lt : σ < ∑ i : Fin m, Real.log (1 + (b i) ^ 2 / δ ^ 2)) :
    let F := feasibleSet (cauchyLoss δ) A b σ
    let S := {x ∈ F | IsMinOn (groupPenaltyObj (logPenalty ε) 𝒢) F x}
    let C := capLogBoundC ε 𝒢 A b
    S.Nonempty ∧
      Bornology.IsBounded S ∧
      S = {x ∈ F | IsMinOn (groupPenaltyObj (psiCapLog ε C) 𝒢) F x} ∧
      (∀ x ∈ F, IsLocalMinOn (groupPenaltyObj (logPenalty ε) 𝒢) F x →
        IsStationaryPoint (logPenalty ε) (cauchyLoss δ) 𝒢 A b σ x) ∧
      ∀ x ∈ S, IsStationaryPoint (logPenalty ε) (cauchyLoss δ) 𝒢 A b σ x := by
  intro F S C
  have hmod : IsModelAssumption (logPenalty ε) (cauchyLoss δ) A b σ :=
    isModelAssumption_cauchyLoss hε hδ hA hσ_pos hσ_lt
  have hmfcq : HoldsMFCQ (cauchyLoss δ) A b σ :=
    holdsMFCQ_cauchyLoss hδ hA hσ_pos hσ_lt
  obtain ⟨hne, hbdd, _, _⟩ :=
    nonempty_and_isBounded_cauchyLoss_minimizers hmod.2.2.1 b hσ_pos h𝒢 hε hδ
  have hcap : S = {x ∈ F | IsMinOn (groupPenaltyObj (psiCapLog ε C) 𝒢) F x} :=
    minimizers_logPenalty_eq_minimizers_psiCapLog hmod h𝒢 hε
  have hloc : ∀ x ∈ F, IsLocalMinOn (groupPenaltyObj (logPenalty ε) 𝒢) F x →
      IsStationaryPoint (logPenalty ε) (cauchyLoss δ) 𝒢 A b σ x :=
    fun _ hx hmin ↦ isStationaryPoint_of_isLocalMinOn hmod hmfcq hx hmin
  refine ⟨hne, hbdd, hcap, hloc, fun x hx ↦ ?_⟩
  exact hloc x hx.1 (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hx.2))

/-- Singleton group partition `i ↦ {i}` on `Fin n` (`q = n`) reducing group-sparse objectives to
coordinatewise non-grouped objectives. -/
def singletonPartition (n : ℕ) : Fin n → Finset (Fin n) :=
  fun i ↦ {i}

theorem singletonPartition_def (n : ℕ) :
    singletonPartition n = fun i ↦ {i} := by
  rfl

@[simp, grind =]
theorem singletonPartition_apply (n : ℕ) (i : Fin n) :
    singletonPartition n i = {i} := by
  rfl

/-- The singleton family `singletonPartition n` forms a disjoint group partition of `Fin n`. -/
theorem isGroupPartition_singletonPartition (n : ℕ) :
    IsGroupPartition (singletonPartition n) := by
  rw [isGroupPartition_iff]
  refine ⟨fun i j hij ↦ ?_, fun idx ↦ ⟨idx, by simp⟩⟩
  simp [hij]

/-- Under `singletonPartition n`, the `i`-th group block norm `‖x_{𝒢_i}‖` equals `|x i|`. -/
theorem norm_groupBlock_singletonPartition {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ‖groupBlock (singletonPartition n) i x‖ = |x i| := by
  have hsq : ‖groupBlock (singletonPartition n) i x‖ ^ 2 = |x i| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [groupBlock_apply]
    rw [Finset.sum_coe_sort (singletonPartition n i) (fun idx : Fin n ↦ ‖x idx‖ ^ 2)]
    simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg (groupBlock (singletonPartition n) i x), abs_nonneg (x i)]

/-- Under `singletonPartition n`, `groupPenaltyObj ψ (singletonPartition n) x` reduces to the
coordinatewise sum `∑ i, ψ |x i|`. -/
theorem groupPenaltyObj_singletonPartition {n : ℕ} (ψ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    groupPenaltyObj ψ (singletonPartition n) x = ∑ i : Fin n, ψ |x i| := by
  rw [groupPenaltyObj_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_groupBlock_singletonPartition]

/-- Under `singletonPartition n` and `logPenalty ε`, the group objective equals the coordinatewise
logarithmic sum `∑ i, log(1 + |x i| / ε)`. -/
theorem groupPenaltyObj_logPenalty_singletonPartition {n : ℕ} (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    groupPenaltyObj (logPenalty ε) (singletonPartition n) x =
      ∑ i : Fin n, Real.log (1 + |x i| / ε) := by
  rw [groupPenaltyObj_singletonPartition]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact logPenalty_of_nonneg (abs_nonneg _)

/-- Existence, boundedness, capped-logarithmic equivalence, and KKT stationarity of local and
global minimizers for the coordinatewise Cauchy-constrained logarithmic objective. -/
theorem exists_globalMin_and_isStationaryPoint_singletonPartition {m n : ℕ} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : LinearIndependent ℝ (rowVec A)) {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    (hσ_pos : 0 < σ) (hσ_lt : σ < ∑ i : Fin m, Real.log (1 + (b i) ^ 2 / δ ^ 2)) :
    let F := feasibleSet (cauchyLoss δ) A b σ
    let S := {x ∈ F | IsMinOn (groupPenaltyObj (logPenalty ε) (singletonPartition n)) F x}
    let C := capLogBoundC ε (singletonPartition n) A b
    S.Nonempty ∧
      Bornology.IsBounded S ∧
      S = {x ∈ F | IsMinOn (groupPenaltyObj (psiCapLog ε C) (singletonPartition n)) F x} ∧
      (∀ x ∈ F, IsLocalMinOn (groupPenaltyObj (logPenalty ε) (singletonPartition n)) F x →
        IsStationaryPoint (logPenalty ε) (cauchyLoss δ) (singletonPartition n) A b σ x) ∧
      ∀ x ∈ S, IsStationaryPoint (logPenalty ε) (cauchyLoss δ) (singletonPartition n) A b σ x :=
  exists_globalMin_and_isStationaryPoint_cauchyLoss hε hδ
    (isGroupPartition_singletonPartition n) hA hσ_pos hσ_lt

/-- Verification of `IsModelAssumption` for the logarithmic group penalty `logPenalty ε` and
Euclidean residual-ball constraint (`φ = linearLoss`, `σ < ‖b‖^2`). -/
theorem isModelAssumption_linearLoss {m n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : LinearIndependent ℝ (rowVec A))
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (hσ_pos : 0 < σ) (hσ_lt : σ < ‖b‖ ^ 2) :
    IsModelAssumption (logPenalty ε) linearLoss A b σ := by
  rw [isModelAssumption_iff]
  refine ⟨isPenaltyPsi_logPenalty hε, isLossPhi_linearLoss,
    (rank_eq_iff_linearIndependent_rowVec A).mpr hA, hσ_pos, ?_⟩
  have hsum : ∑ i : Fin m, linearLoss ((b i) ^ 2) = ‖b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rwa [hsum]

/-- Verification of the Mangasarian–Fromovitz constraint qualification `HoldsMFCQ` for the
Euclidean residual-ball constraint (`φ = linearLoss`). -/
theorem holdsMFCQ_linearLoss {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : LinearIndependent ℝ (rowVec A)) {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    (hσ_pos : 0 < σ) (hσ_lt : σ < ‖b‖ ^ 2) :
    HoldsMFCQ linearLoss A b σ :=
  holdsMFCQ_of_isSigmaNonDegenerate
    (isModelAssumption_linearLoss zero_lt_one hA hσ_pos hσ_lt)
    (isSigmaNonDegenerate_linearLoss m σ)

/-- Existence, boundedness, capped-logarithmic equivalence, and KKT stationarity of local and
global minimizers for the logarithmic group penalty over `{x | ‖Ax - b‖ ≤ √σ}`. -/
theorem exists_globalMin_and_isStationaryPoint_linearLoss {m n q : ℕ} {ε : ℝ} (hε : 0 < ε)
    {𝒢 : Fin q → Finset (Fin n)} (h𝒢 : IsGroupPartition 𝒢)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : LinearIndependent ℝ (rowVec A))
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (hσ_pos : 0 < σ) (hσ_lt : σ < ‖b‖ ^ 2) :
    let F := {x : EuclideanSpace ℝ (Fin n) | ‖matVecLp A x - b‖ ≤ Real.sqrt σ}
    let S := {x ∈ F | IsMinOn (groupPenaltyObj (logPenalty ε) 𝒢) F x}
    let C := capLogBoundC ε 𝒢 A b
    S.Nonempty ∧
      Bornology.IsBounded S ∧
      S = {x ∈ F | IsMinOn (groupPenaltyObj (psiCapLog ε C) 𝒢) F x} ∧
      (∀ x ∈ F, IsLocalMinOn (groupPenaltyObj (logPenalty ε) 𝒢) F x →
        IsStationaryPoint (logPenalty ε) linearLoss 𝒢 A b σ x) ∧
      ∀ x ∈ S, IsStationaryPoint (logPenalty ε) linearLoss 𝒢 A b σ x := by
  intro F S C
  have hmod : IsModelAssumption (logPenalty ε) linearLoss A b σ :=
    isModelAssumption_linearLoss hε hA hσ_pos hσ_lt
  have hmfcq : HoldsMFCQ linearLoss A b σ :=
    holdsMFCQ_linearLoss hA hσ_pos hσ_lt
  have hF : F = feasibleSet linearLoss A b σ :=
    (feasibleSet_linearLoss_eq A b hσ_pos.le).symm
  obtain ⟨hne, hbdd, _, _⟩ :=
    nonempty_and_isBounded_linearLoss_minimizers hmod.2.2.1 b hσ_pos h𝒢 hε
  have hcap : S = {x ∈ F | IsMinOn (groupPenaltyObj (psiCapLog ε C) 𝒢) F x} := by
    dsimp only [S]
    rw [hF]
    exact minimizers_logPenalty_eq_minimizers_psiCapLog hmod h𝒢 hε
  have hloc : ∀ x ∈ F, IsLocalMinOn (groupPenaltyObj (logPenalty ε) 𝒢) F x →
      IsStationaryPoint (logPenalty ε) linearLoss 𝒢 A b σ x := by
    intro x hx hmin
    rw [hF] at hx hmin
    exact isStationaryPoint_of_isLocalMinOn hmod hmfcq hx hmin
  refine ⟨hne, hbdd, hcap, hloc, fun x hx ↦ ?_⟩
  exact hloc x hx.1 (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hx.2))

/-- When the Bregman generator is `x ↦ ‖x‖^2` and `εk ≥ 0`, the subproblem optimality stopping
bound `bregmanSetDist (fun x ↦ ‖x‖^2) (girOptimalitySet ...) 0 ≤ εk` implies both nonemptiness of
`girOptimalitySet` and `Metric.infDist 0 (girOptimalitySet ...) ≤ √εk`. -/
theorem infDist_girOptimalitySet_le_sqrt_of_bregmanSetDist_le {m n q : ℕ}
    {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    {xk xTilde : EuclideanSpace ℝ (Fin n)} {uTilde : EuclideanSpace ℝ (Fin m)}
    {εk : ℝ} (hεk : 0 ≤ εk)
    (hdist : bregmanSetDist (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
      (girOptimalitySet ψ φ 𝒢 A b σ xk xTilde uTilde) 0 ≤ (εk : EReal)) :
    (girOptimalitySet ψ φ 𝒢 A b σ xk xTilde uTilde).Nonempty ∧
      Metric.infDist 0 (girOptimalitySet ψ φ 𝒢 A b σ xk xTilde uTilde) ≤ Real.sqrt εk := by
  let S := girOptimalitySet ψ φ 𝒢 A b σ xk xTilde uTilde
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    simp [S, hempty] at hdist
  rw [bregmanSetDist_norm_sq_eq_infDist_sq hne 0, EReal.coe_le_coe_iff] at hdist
  refine ⟨hne, ?_⟩
  have hsq : Real.sqrt εk ^ 2 = εk := Real.sq_sqrt hεk
  nlinarith [Metric.infDist_nonneg (x := (0 : EuclideanSpace ℝ (Fin n))) (s := S),
    Real.sqrt_nonneg εk]

/-- Under `0 ≤ εk` and nonemptiness of `girOptimalitySet`, the squared-norm Bregman distance bound
`D_{‖·‖^2}(girOptimalitySet ..., 0) ≤ εk` is equivalent to `dist(0, girOptimalitySet ...) ≤ √εk`. -/
theorem bregmanSetDist_norm_sq_girOptimalitySet_le_iff {m n q : ℕ}
    {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    {xk xTilde : EuclideanSpace ℝ (Fin n)} {uTilde : EuclideanSpace ℝ (Fin m)}
    (hS : (girOptimalitySet ψ φ 𝒢 A b σ xk xTilde uTilde).Nonempty)
    {εk : ℝ} (hεk : 0 ≤ εk) :
    bregmanSetDist (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
        (girOptimalitySet ψ φ 𝒢 A b σ xk xTilde uTilde) 0 ≤ (εk : EReal) ↔
      Metric.infDist 0 (girOptimalitySet ψ φ 𝒢 A b σ xk xTilde uTilde) ≤ Real.sqrt εk := by
  constructor
  · exact fun h ↦ (infDist_girOptimalitySet_le_sqrt_of_bregmanSetDist_le hεk h).2
  · intro hle
    rw [bregmanSetDist_norm_sq_eq_infDist_sq hS 0, EReal.coe_le_coe_iff]
    have hsq : Real.sqrt εk ^ 2 = εk := Real.sq_sqrt hεk
    nlinarith [Metric.infDist_nonneg
      (x := (0 : EuclideanSpace ℝ (Fin n)))
      (s := girOptimalitySet ψ φ 𝒢 A b σ xk xTilde uTilde), Real.sqrt_nonneg εk]

/-- Global existence of an outer iteratively reweighted execution trace `IsGirRun` for the
logarithmic group penalty `logPenalty ε` and Cauchy residual loss `cauchyLoss δ`. -/
theorem exists_isGirRun_cauchyLoss {m n q : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {𝒢 : Fin q → Finset (Fin n)} (h𝒢 : IsGroupPartition 𝒢)
    (hf : IsBregmanGenerator f) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : LinearIndependent ℝ (rowVec A)) {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    (hσ_pos : 0 < σ) (hσ_lt : σ < ∑ i : Fin m, Real.log (1 + (b i) ^ 2 / δ ^ 2))
    {τSeq μSeq : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τSeq k) (hτ_lim : Tendsto τSeq atTop (𝓝 0))
    (hμ_pos : ∀ k, 0 < μSeq k) (hμ_sum : Summable μSeq) :
    ∃ (εSeq : ℕ → ℝ) (xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin n))
      (uTildeSeq : ℕ → EuclideanSpace ℝ (Fin m)),
      IsGirRun f (logPenalty ε) (cauchyLoss δ) 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq :=
  exists_isGirRun (isModelAssumption_cauchyLoss hε hδ hA hσ_pos hσ_lt) h𝒢 hf
    (holdsMFCQ_cauchyLoss hδ hA hσ_pos hσ_lt) hτ_pos hτ_lim hμ_pos hμ_sum

/-- **Accumulation-point KKT stationarity under Cauchy residual loss**: every accumulation point of
the outer iterate sequence `{xSeq k}_{k ∈ ℕ}` of `IsGirRun` with `logPenalty ε` and `cauchyLoss δ`
is a KKT stationary point with active Cauchy residual boundary `= σ`, and at least one such KKT
stationary accumulation point exists. -/
theorem isStationaryPoint_of_mapClusterPt_cauchyLoss {m n q : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {𝒢 : Fin q → Finset (Fin n)} (h𝒢 : IsGroupPartition 𝒢) (hf : IsBregmanGenerator f)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : LinearIndependent ℝ (rowVec A))
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (hσ_pos : 0 < σ)
    (hσ_lt : σ < ∑ i : Fin m, Real.log (1 + (b i) ^ 2 / δ ^ 2))
    {τSeq μSeq εSeq : ℕ → ℝ} {xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {uTildeSeq : ℕ → EuclideanSpace ℝ (Fin m)}
    (hrun : IsGirRun f (logPenalty ε) (cauchyLoss δ) 𝒢 A b σ
      τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    Bornology.IsBounded (Set.range xSeq) ∧
      (∃ xStar, MapClusterPt xStar atTop xSeq ∧
        IsStationaryPoint (logPenalty ε) (cauchyLoss δ) 𝒢 A b σ xStar) ∧
      ∀ xStar, MapClusterPt xStar atTop xSeq →
        IsStationaryPoint (logPenalty ε) (cauchyLoss δ) 𝒢 A b σ xStar ∧
          residualLoss (cauchyLoss δ) A b xStar = σ := by
  have hmod := isModelAssumption_cauchyLoss hε hδ hA hσ_pos hσ_lt
  have hmfcq := holdsMFCQ_cauchyLoss hδ hA hσ_pos hσ_lt
  exact ⟨isBounded_xSeq hmod h𝒢 hrun, exists_stationary_clusterPt hmod h𝒢 hf hmfcq hrun,
    fun _ hx ↦ ⟨isStationaryPoint_of_mapClusterPt hmod h𝒢 hf hmfcq hrun hx,
      residualLoss_eq_sigma_of_mapClusterPt hmod h𝒢 hf hrun hx⟩⟩

/-- Global existence of an outer iteratively reweighted execution trace `IsGirRun` for the
coordinatewise Cauchy-constrained logarithmic objective (`q = n`, `singletonPartition n`). -/
theorem exists_isGirRun_singletonPartition {m n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hf : IsBregmanGenerator f)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : LinearIndependent ℝ (rowVec A))
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (hσ_pos : 0 < σ)
    (hσ_lt : σ < ∑ i : Fin m, Real.log (1 + (b i) ^ 2 / δ ^ 2))
    {τSeq μSeq : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τSeq k) (hτ_lim : Tendsto τSeq atTop (𝓝 0))
    (hμ_pos : ∀ k, 0 < μSeq k) (hμ_sum : Summable μSeq) :
    ∃ (εSeq : ℕ → ℝ) (xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin n))
      (uTildeSeq : ℕ → EuclideanSpace ℝ (Fin m)),
      IsGirRun f (logPenalty ε) (cauchyLoss δ) (singletonPartition n) A b σ
        τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq :=
  exists_isGirRun_cauchyLoss hε hδ (isGroupPartition_singletonPartition n) hf hA hσ_pos hσ_lt
    hτ_pos hτ_lim hμ_pos hμ_sum

/-- Boundedness and KKT stationarity of all `IsGirRun` accumulation points for the coordinatewise
Cauchy-constrained logarithmic objective. -/
theorem isStationaryPoint_of_mapClusterPt_singletonPartition {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hf : IsBregmanGenerator f) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : LinearIndependent ℝ (rowVec A)) {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    (hσ_pos : 0 < σ) (hσ_lt : σ < ∑ i : Fin m, Real.log (1 + (b i) ^ 2 / δ ^ 2))
    {τSeq μSeq εSeq : ℕ → ℝ} {xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {uTildeSeq : ℕ → EuclideanSpace ℝ (Fin m)}
    (hrun : IsGirRun f (logPenalty ε) (cauchyLoss δ) (singletonPartition n) A b σ
      τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    Bornology.IsBounded (Set.range xSeq) ∧
      (∃ xStar, MapClusterPt xStar atTop xSeq ∧
        IsStationaryPoint (logPenalty ε) (cauchyLoss δ) (singletonPartition n) A b σ xStar) ∧
      ∀ xStar, MapClusterPt xStar atTop xSeq →
        IsStationaryPoint (logPenalty ε) (cauchyLoss δ) (singletonPartition n) A b σ xStar ∧
          residualLoss (cauchyLoss δ) A b xStar = σ :=
  isStationaryPoint_of_mapClusterPt_cauchyLoss hε hδ (isGroupPartition_singletonPartition n) hf
    hA hσ_pos hσ_lt hrun

/-- Global existence of an outer iteratively reweighted execution trace `IsGirRun` for the
Euclidean-ball-constrained logarithmic group-sparse objective (`φ = linearLoss`, `σ < ‖b‖^2`). -/
theorem exists_isGirRun_linearLoss {m n q : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ε : ℝ} (hε : 0 < ε) {𝒢 : Fin q → Finset (Fin n)} (h𝒢 : IsGroupPartition 𝒢)
    (hf : IsBregmanGenerator f) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : LinearIndependent ℝ (rowVec A)) {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    (hσ_pos : 0 < σ) (hσ_lt : σ < ‖b‖ ^ 2)
    {τSeq μSeq : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τSeq k) (hτ_lim : Tendsto τSeq atTop (𝓝 0))
    (hμ_pos : ∀ k, 0 < μSeq k) (hμ_sum : Summable μSeq) :
    ∃ (εSeq : ℕ → ℝ) (xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin n))
      (uTildeSeq : ℕ → EuclideanSpace ℝ (Fin m)),
      IsGirRun f (logPenalty ε) linearLoss 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq :=
  exists_isGirRun (isModelAssumption_linearLoss hε hA hσ_pos hσ_lt) h𝒢 hf
    (holdsMFCQ_linearLoss hA hσ_pos hσ_lt) hτ_pos hτ_lim hμ_pos hμ_sum

/-- Boundedness and KKT stationarity of all `IsGirRun` accumulation points for the
Euclidean-ball-constrained logarithmic group-sparse objective, with active boundary
`‖AxStar - b‖ = √σ`. -/
theorem isStationaryPoint_of_mapClusterPt_linearLoss {m n q : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} (hε : 0 < ε)
    {𝒢 : Fin q → Finset (Fin n)} (h𝒢 : IsGroupPartition 𝒢) (hf : IsBregmanGenerator f)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : LinearIndependent ℝ (rowVec A))
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (hσ_pos : 0 < σ) (hσ_lt : σ < ‖b‖ ^ 2)
    {τSeq μSeq εSeq : ℕ → ℝ} {xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {uTildeSeq : ℕ → EuclideanSpace ℝ (Fin m)}
    (hrun : IsGirRun f (logPenalty ε) linearLoss 𝒢 A b σ
      τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq) :
    Bornology.IsBounded (Set.range xSeq) ∧
      (∃ xStar, MapClusterPt xStar atTop xSeq ∧
        IsStationaryPoint (logPenalty ε) linearLoss 𝒢 A b σ xStar) ∧
      ∀ xStar, MapClusterPt xStar atTop xSeq →
        IsStationaryPoint (logPenalty ε) linearLoss 𝒢 A b σ xStar ∧
          ‖matVecLp A xStar - b‖ = Real.sqrt σ := by
  have hmod := isModelAssumption_linearLoss hε hA hσ_pos hσ_lt
  have hmfcq := holdsMFCQ_linearLoss hA hσ_pos hσ_lt
  refine ⟨isBounded_xSeq hmod h𝒢 hrun, exists_stationary_clusterPt hmod h𝒢 hf hmfcq hrun,
    fun xStar hx ↦ ⟨isStationaryPoint_of_mapClusterPt hmod h𝒢 hf hmfcq hrun hx, ?_⟩⟩
  have hres := residualLoss_eq_sigma_of_mapClusterPt hmod h𝒢 hf hrun hx
  rw [residualLoss_linearLoss] at hres
  have hsq : ‖matVecLp A xStar - b‖ ^ 2 = Real.sqrt σ ^ 2 := by
    rw [hres, Real.sq_sqrt hσ_pos.le]
  nlinarith [norm_nonneg (matVecLp A xStar - b), Real.sqrt_nonneg σ]

/-! ### Concrete intended-domain witness (`m = 2, n = 4, q = 2`, block size `J = 2`) -/

/-- Two-block partition `{0, 1}, {2, 3}` of `Fin 4` (`q = 2`, uniform block size `J = 2`). -/
def modelWitnessPartition : Fin 2 → Finset (Fin 4) :=
  ![{0, 1}, {2, 3}]

theorem modelWitnessPartition_def :
    modelWitnessPartition = ![{0, 1}, {2, 3}] := by
  rfl

@[simp]
theorem modelWitnessPartition_zero :
    modelWitnessPartition 0 = {0, 1} := by
  rfl

@[simp]
theorem modelWitnessPartition_one :
    modelWitnessPartition 1 = {2, 3} := by
  rfl

/-- Both blocks of `modelWitnessPartition` have cardinality `2`. -/
theorem card_modelWitnessPartition :
    (modelWitnessPartition 0).card = 2 ∧ (modelWitnessPartition 1).card = 2 := by
  rw [modelWitnessPartition_zero, modelWitnessPartition_one]
  decide

/-- `modelWitnessPartition` is a disjoint group partition of `Fin 4`. -/
theorem isGroupPartition_modelWitnessPartition :
    IsGroupPartition modelWitnessPartition := by
  rw [isGroupPartition_iff]
  refine ⟨fun i j hij ↦ ?_, fun idx ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change Disjoint (modelWitnessPartition 0) (modelWitnessPartition 1)
      rw [modelWitnessPartition_zero, modelWitnessPartition_one]
      decide
    · change Disjoint (modelWitnessPartition 1) (modelWitnessPartition 0)
      rw [modelWitnessPartition_one, modelWitnessPartition_zero]
      decide
    · exact absurd rfl hij
  · fin_cases idx
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp⟩

/-- Concrete `2 × 4` sensing matrix with linearly independent rows `(1, 1, 0, 0)` and
`(0, 1, 1, 1)`. -/
def modelWitnessMatrix : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![1, 1, 0, 0], ![0, 1, 1, 1]]

theorem modelWitnessMatrix_def :
    modelWitnessMatrix = Matrix.of ![![1, 1, 0, 0], ![0, 1, 1, 1]] := by
  rfl

/-- Linear independence of the row vectors of `modelWitnessMatrix`. -/
theorem linearIndependent_rowVec_modelWitnessMatrix :
    LinearIndependent ℝ (rowVec modelWitnessMatrix) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hsum : c 0 • rowVec modelWitnessMatrix 0 + c 1 • rowVec modelWitnessMatrix 1 = 0 := by
    simpa [Fin.sum_univ_two] using hc
  have h0 : c 0 = 0 := by
    have hj0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) hsum
    simpa [modelWitnessMatrix_def] using hj0
  have h1 : c 1 = 0 := by
    have hj2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 2) hsum
    simpa [modelWitnessMatrix_def] using hj2
  fin_cases i
  · exact h0
  · exact h1

/-- Full row rank `modelWitnessMatrix.rank = 2` of `modelWitnessMatrix`. -/
theorem rank_modelWitnessMatrix :
    modelWitnessMatrix.rank = 2 :=
  (rank_eq_iff_linearIndependent_rowVec modelWitnessMatrix).mpr
    linearIndependent_rowVec_modelWitnessMatrix

/-- Concrete observation vector `(2, 2)^T ∈ EuclideanSpace ℝ (Fin 2)`. -/
def modelWitnessRhs : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2, 2]

theorem modelWitnessRhs_def :
    modelWitnessRhs = WithLp.toLp 2 ![2, 2] := by
  rfl

@[simp]
theorem modelWitnessRhs_zero :
    modelWitnessRhs 0 = 2 := by
  rfl

@[simp]
theorem modelWitnessRhs_one :
    modelWitnessRhs 1 = 2 := by
  rfl

/-- Squared Euclidean norm `‖modelWitnessRhs‖^2 = 8`. -/
theorem norm_modelWitnessRhs_sq :
    ‖modelWitnessRhs‖ ^ 2 = 8 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, modelWitnessRhs_zero, modelWitnessRhs_one]
  norm_num

/-- Concrete tolerance parameter `σ = log 5` for the Cauchy-loss witness. -/
def modelWitnessSigma : ℝ :=
  Real.log 5

theorem modelWitnessSigma_def :
    modelWitnessSigma = Real.log 5 := by
  rfl

/-- Strict positivity `0 < modelWitnessSigma`. -/
theorem modelWitnessSigma_pos :
    0 < modelWitnessSigma := by
  rw [modelWitnessSigma_def]
  exact Real.log_pos (by norm_num)

private lemma modelWitnessSigma_lt_sum_cauchy :
    modelWitnessSigma <
      ∑ i : Fin 2, Real.log (1 + (modelWitnessRhs i) ^ 2 / (1 : ℝ) ^ 2) := by
  rw [Fin.sum_univ_two, modelWitnessRhs_zero, modelWitnessRhs_one, modelWitnessSigma_def]
  have hval : (1 : ℝ) + 2 ^ 2 / (1 : ℝ) ^ 2 = 5 := by norm_num
  rw [hval]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 5)]

/-- Joint satisfaction of `IsModelAssumption` on the concrete `m = 2, n = 4` Cauchy-loss instance
`(logPenalty 1, cauchyLoss 1, modelWitnessMatrix, modelWitnessRhs, modelWitnessSigma)`. -/
theorem isModelAssumption_modelWitness_cauchy :
    IsModelAssumption (logPenalty 1) (cauchyLoss 1)
      modelWitnessMatrix modelWitnessRhs modelWitnessSigma :=
  isModelAssumption_cauchyLoss zero_lt_one zero_lt_one
    linearIndependent_rowVec_modelWitnessMatrix modelWitnessSigma_pos
    modelWitnessSigma_lt_sum_cauchy

/-- Mangasarian–Fromovitz constraint qualification on the concrete `m = 2, n = 4` Cauchy-loss
instance. -/
theorem holdsMFCQ_modelWitness_cauchy :
    HoldsMFCQ (cauchyLoss 1) modelWitnessMatrix modelWitnessRhs modelWitnessSigma :=
  holdsMFCQ_cauchyLoss zero_lt_one linearIndependent_rowVec_modelWitnessMatrix
    modelWitnessSigma_pos modelWitnessSigma_lt_sum_cauchy

/-- Nonemptiness, boundedness, capped-logarithmic equivalence, and KKT stationarity of local and
global minimizers on the concrete `m = 2, n = 4, q = 2` Cauchy-loss model. -/
theorem exists_globalMin_and_isStationaryPoint_modelWitness_cauchy :
    let F := feasibleSet (cauchyLoss 1) modelWitnessMatrix modelWitnessRhs modelWitnessSigma
    let S := {x ∈ F | IsMinOn (groupPenaltyObj (logPenalty 1) modelWitnessPartition) F x}
    let C := capLogBoundC 1 modelWitnessPartition modelWitnessMatrix modelWitnessRhs
    S.Nonempty ∧
      Bornology.IsBounded S ∧
      S = {x ∈ F | IsMinOn (groupPenaltyObj (psiCapLog 1 C) modelWitnessPartition) F x} ∧
      (∀ x ∈ F, IsLocalMinOn (groupPenaltyObj (logPenalty 1) modelWitnessPartition) F x →
        IsStationaryPoint (logPenalty 1) (cauchyLoss 1) modelWitnessPartition
          modelWitnessMatrix modelWitnessRhs modelWitnessSigma x) ∧
      ∀ x ∈ S, IsStationaryPoint (logPenalty 1) (cauchyLoss 1) modelWitnessPartition
        modelWitnessMatrix modelWitnessRhs modelWitnessSigma x :=
  exists_globalMin_and_isStationaryPoint_cauchyLoss zero_lt_one zero_lt_one
    isGroupPartition_modelWitnessPartition linearIndependent_rowVec_modelWitnessMatrix
    modelWitnessSigma_pos modelWitnessSigma_lt_sum_cauchy

/-- Joint satisfaction of `IsModelAssumption` on the concrete `m = 2, n = 4` linear-loss instance
`(logPenalty 1, linearLoss, modelWitnessMatrix, modelWitnessRhs, 4)`. -/
theorem isModelAssumption_modelWitness_linear :
    IsModelAssumption (logPenalty 1) linearLoss modelWitnessMatrix modelWitnessRhs 4 :=
  isModelAssumption_linearLoss zero_lt_one linearIndependent_rowVec_modelWitnessMatrix
    (by norm_num) (by rw [norm_modelWitnessRhs_sq]; norm_num)

/-- Mangasarian–Fromovitz constraint qualification on the concrete `m = 2, n = 4` linear-loss
instance with `σ = 4 < 8 = ‖modelWitnessRhs‖^2`. -/
theorem holdsMFCQ_modelWitness_linear :
    HoldsMFCQ linearLoss modelWitnessMatrix modelWitnessRhs 4 :=
  holdsMFCQ_linearLoss linearIndependent_rowVec_modelWitnessMatrix
    (by norm_num) (by rw [norm_modelWitnessRhs_sq]; norm_num)

/-- Nonemptiness, boundedness, capped-logarithmic equivalence, and KKT stationarity of local and
global minimizers on the concrete `m = 2, n = 4, q = 2` Euclidean-ball model (`σ = 4`). -/
theorem exists_globalMin_and_isStationaryPoint_modelWitness_linear :
    let F := {x : EuclideanSpace ℝ (Fin 4) |
      ‖matVecLp modelWitnessMatrix x - modelWitnessRhs‖ ≤ Real.sqrt 4}
    let S := {x ∈ F | IsMinOn (groupPenaltyObj (logPenalty 1) modelWitnessPartition) F x}
    let C := capLogBoundC 1 modelWitnessPartition modelWitnessMatrix modelWitnessRhs
    S.Nonempty ∧
      Bornology.IsBounded S ∧
      S = {x ∈ F | IsMinOn (groupPenaltyObj (psiCapLog 1 C) modelWitnessPartition) F x} ∧
      (∀ x ∈ F, IsLocalMinOn (groupPenaltyObj (logPenalty 1) modelWitnessPartition) F x →
        IsStationaryPoint (logPenalty 1) linearLoss modelWitnessPartition
          modelWitnessMatrix modelWitnessRhs 4 x) ∧
      ∀ x ∈ S, IsStationaryPoint (logPenalty 1) linearLoss modelWitnessPartition
        modelWitnessMatrix modelWitnessRhs 4 x :=
  exists_globalMin_and_isStationaryPoint_linearLoss zero_lt_one
    isGroupPartition_modelWitnessPartition linearIndependent_rowVec_modelWitnessMatrix
    (by norm_num) (by rw [norm_modelWitnessRhs_sq]; norm_num)

/-- Geometric optimality tolerance schedule `τ_k = (1 / 5)^(k + 1)`. -/
def modelWitnessTauSeq (k : ℕ) : ℝ :=
  (1 / 5 : ℝ) ^ (k + 1)

theorem modelWitnessTauSeq_def (k : ℕ) :
    modelWitnessTauSeq k = (1 / 5 : ℝ) ^ (k + 1) := by
  rfl

@[simp]
theorem modelWitnessTauSeq_apply (k : ℕ) :
    modelWitnessTauSeq k = (1 / 5 : ℝ) ^ (k + 1) := by
  rfl

/-- Geometric objective-slack schedule `μ_k = (5 / 6)^(k + 1)`. -/
def modelWitnessMuSeq (k : ℕ) : ℝ :=
  (5 / 6 : ℝ) ^ (k + 1)

theorem modelWitnessMuSeq_def (k : ℕ) :
    modelWitnessMuSeq k = (5 / 6 : ℝ) ^ (k + 1) := by
  rfl

@[simp]
theorem modelWitnessMuSeq_apply (k : ℕ) :
    modelWitnessMuSeq k = (5 / 6 : ℝ) ^ (k + 1) := by
  rfl

private lemma modelWitnessTauSeq_pos (k : ℕ) :
    0 < modelWitnessTauSeq k := by
  rw [modelWitnessTauSeq_def]
  positivity

private lemma tendsto_modelWitnessTauSeq_zero :
    Tendsto modelWitnessTauSeq atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)

private lemma modelWitnessMuSeq_pos (k : ℕ) :
    0 < modelWitnessMuSeq k := by
  rw [modelWitnessMuSeq_def]
  positivity

private lemma summable_modelWitnessMuSeq :
    Summable modelWitnessMuSeq :=
  ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (5 / 6 : ℝ)).congr
    fun k ↦ (pow_succ' (5 / 6 : ℝ) k).symm

/-- End-to-end `IsGirRun` existence and global KKT accumulation-point convergence on the concrete
`m = 2, n = 4, q = 2` Cauchy-loss instance (`modelWitnessSigma = log 5`) with squared-norm Bregman
generator `x ↦ ‖x‖^2`. -/
theorem exists_girRun_and_stationary_clusterPt_modelWitness_cauchy :
    ∃ (εSeq : ℕ → ℝ) (xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin 4))
      (uTildeSeq : ℕ → EuclideanSpace ℝ (Fin 2)),
      IsGirRun (fun x ↦ ‖x‖ ^ 2) (logPenalty 1) (cauchyLoss 1)
        modelWitnessPartition modelWitnessMatrix modelWitnessRhs modelWitnessSigma
        modelWitnessTauSeq modelWitnessMuSeq εSeq xSeq xTildeSeq uTildeSeq ∧
      (∀ k, xSeq k ∈ feasibleSet (cauchyLoss 1)
        modelWitnessMatrix modelWitnessRhs modelWitnessSigma) ∧
      Bornology.IsBounded (Set.range xSeq) ∧
      (∃ xStar, MapClusterPt xStar atTop xSeq ∧
        IsStationaryPoint (logPenalty 1) (cauchyLoss 1)
          modelWitnessPartition modelWitnessMatrix modelWitnessRhs modelWitnessSigma xStar) ∧
      ∀ xStar, MapClusterPt xStar atTop xSeq →
        IsStationaryPoint (logPenalty 1) (cauchyLoss 1)
          modelWitnessPartition modelWitnessMatrix modelWitnessRhs modelWitnessSigma xStar ∧
        residualLoss (cauchyLoss 1) modelWitnessMatrix modelWitnessRhs xStar =
          modelWitnessSigma := by
  obtain ⟨εSeq, xSeq, xTildeSeq, uTildeSeq, hrun⟩ :=
    exists_isGirRun_cauchyLoss zero_lt_one zero_lt_one isGroupPartition_modelWitnessPartition
      isBregmanGenerator_norm_sq linearIndependent_rowVec_modelWitnessMatrix
      modelWitnessSigma_pos modelWitnessSigma_lt_sum_cauchy
      modelWitnessTauSeq_pos tendsto_modelWitnessTauSeq_zero
      modelWitnessMuSeq_pos summable_modelWitnessMuSeq
  obtain ⟨hbdd, hex, hall⟩ :=
    isStationaryPoint_of_mapClusterPt_cauchyLoss zero_lt_one zero_lt_one
      isGroupPartition_modelWitnessPartition isBregmanGenerator_norm_sq
      linearIndependent_rowVec_modelWitnessMatrix modelWitnessSigma_pos
      modelWitnessSigma_lt_sum_cauchy hrun
  exact ⟨εSeq, xSeq, xTildeSeq, uTildeSeq, hrun,
    hrun.xSeq_mem_feasibleSet isModelAssumption_modelWitness_cauchy, hbdd, hex, hall⟩

/-- End-to-end `IsGirRun` existence and global KKT accumulation-point convergence on the concrete
`m = 2, n = 4, q = 2` Euclidean-ball instance (`σ = 4`) with squared-norm Bregman generator
`x ↦ ‖x‖^2`. -/
theorem exists_girRun_and_stationary_clusterPt_modelWitness_linear :
    ∃ (εSeq : ℕ → ℝ) (xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin 4))
      (uTildeSeq : ℕ → EuclideanSpace ℝ (Fin 2)),
      IsGirRun (fun x ↦ ‖x‖ ^ 2) (logPenalty 1) linearLoss
        modelWitnessPartition modelWitnessMatrix modelWitnessRhs 4
        modelWitnessTauSeq modelWitnessMuSeq εSeq xSeq xTildeSeq uTildeSeq ∧
      (∀ k, xSeq k ∈ feasibleSet linearLoss modelWitnessMatrix modelWitnessRhs 4) ∧
      Bornology.IsBounded (Set.range xSeq) ∧
      (∃ xStar, MapClusterPt xStar atTop xSeq ∧
        IsStationaryPoint (logPenalty 1) linearLoss
          modelWitnessPartition modelWitnessMatrix modelWitnessRhs 4 xStar) ∧
      ∀ xStar, MapClusterPt xStar atTop xSeq →
        IsStationaryPoint (logPenalty 1) linearLoss
          modelWitnessPartition modelWitnessMatrix modelWitnessRhs 4 xStar ∧
        ‖matVecLp modelWitnessMatrix xStar - modelWitnessRhs‖ = Real.sqrt 4 := by
  obtain ⟨εSeq, xSeq, xTildeSeq, uTildeSeq, hrun⟩ :=
    exists_isGirRun_linearLoss zero_lt_one isGroupPartition_modelWitnessPartition
      isBregmanGenerator_norm_sq linearIndependent_rowVec_modelWitnessMatrix
      (by norm_num : (0 : ℝ) < 4) (by rw [norm_modelWitnessRhs_sq]; norm_num)
      modelWitnessTauSeq_pos tendsto_modelWitnessTauSeq_zero
      modelWitnessMuSeq_pos summable_modelWitnessMuSeq
  obtain ⟨hbdd, hex, hall⟩ :=
    isStationaryPoint_of_mapClusterPt_linearLoss zero_lt_one
      isGroupPartition_modelWitnessPartition isBregmanGenerator_norm_sq
      linearIndependent_rowVec_modelWitnessMatrix
      (by norm_num : (0 : ℝ) < 4) (by rw [norm_modelWitnessRhs_sq]; norm_num) hrun
  exact ⟨εSeq, xSeq, xTildeSeq, uTildeSeq, hrun,
    hrun.xSeq_mem_feasibleSet isModelAssumption_modelWitness_linear, hbdd, hex, hall⟩

/-- Direct instantiation of Theorem 2 (`theorem2_subsequential_convergence_of_isSigmaNonDegenerate`)
on any Algorithm 1 execution trace `hrun` for the concrete `m = 2, n = 4, q = 2` Cauchy-loss
witness (`modelWitnessSigma = log 5`, inhabited by
`exists_girRun_and_stationary_clusterPt_modelWitness_cauchy`). -/
theorem theorem2_modelWitness_cauchy
    {εSeq : ℕ → ℝ} {xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin 4)}
    {uTildeSeq : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hrun : IsGirRun (fun x ↦ ‖x‖ ^ 2) (logPenalty 1) (cauchyLoss 1)
      modelWitnessPartition modelWitnessMatrix modelWitnessRhs modelWitnessSigma
      modelWitnessTauSeq modelWitnessMuSeq εSeq xSeq xTildeSeq uTildeSeq) :
    (0 : EReal) < Filter.liminf
      (fun k ↦ (girLamTildeSeq (fun x ↦ ‖x‖ ^ 2) (logPenalty 1) (cauchyLoss 1)
        modelWitnessPartition modelWitnessMatrix modelWitnessRhs modelWitnessSigma
        εSeq xSeq xTildeSeq uTildeSeq k : EReal)) atTop ∧
    (∀ i : Fin 2, Tendsto (fun k ↦ derivWithin (cauchyLoss 1) (Set.Ici 0)
        ((⟪rowVec modelWitnessMatrix i, xSeq k⟫_ℝ - modelWitnessRhs i) ^ 2) *
        ⟪rowVec modelWitnessMatrix i, xTildeSeq (k + 1) - xSeq k⟫_ℝ) atTop (𝓝 0)) ∧
    (∀ xStar : EuclideanSpace ℝ (Fin 4), MapClusterPt xStar atTop xSeq →
      residualLoss (cauchyLoss 1) modelWitnessMatrix modelWitnessRhs xStar = modelWitnessSigma) ∧
    Bornology.IsBounded
      (Set.range (girLamTildeSeq (fun x ↦ ‖x‖ ^ 2) (logPenalty 1) (cauchyLoss 1)
        modelWitnessPartition modelWitnessMatrix modelWitnessRhs modelWitnessSigma
        εSeq xSeq xTildeSeq uTildeSeq)) ∧
    (∀ xStar : EuclideanSpace ℝ (Fin 4), MapClusterPt xStar atTop xSeq →
      IsStationaryPoint (logPenalty 1) (cauchyLoss 1)
        modelWitnessPartition modelWitnessMatrix modelWitnessRhs modelWitnessSigma xStar) ∧
    ∃ xStar : EuclideanSpace ℝ (Fin 4),
      MapClusterPt xStar atTop xSeq ∧
      IsStationaryPoint (logPenalty 1) (cauchyLoss 1)
        modelWitnessPartition modelWitnessMatrix modelWitnessRhs modelWitnessSigma xStar :=
  theorem2_subsequential_convergence_of_isSigmaNonDegenerate
    isModelAssumption_modelWitness_cauchy isGroupPartition_modelWitnessPartition
    isBregmanGenerator_norm_sq (isSigmaNonDegenerate_cauchyLoss zero_lt_one 2 modelWitnessSigma)
    hrun

/-- Direct instantiation of Theorem 2 (`theorem2_subsequential_convergence_of_isSigmaNonDegenerate`)
on any Algorithm 1 execution trace `hrun` for the concrete `m = 2, n = 4, q = 2` linear-loss
witness (`σ = 4`, inhabited by
`exists_girRun_and_stationary_clusterPt_modelWitness_linear`). -/
theorem theorem2_modelWitness_linear
    {εSeq : ℕ → ℝ} {xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin 4)}
    {uTildeSeq : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hrun : IsGirRun (fun x ↦ ‖x‖ ^ 2) (logPenalty 1) linearLoss
      modelWitnessPartition modelWitnessMatrix modelWitnessRhs 4
      modelWitnessTauSeq modelWitnessMuSeq εSeq xSeq xTildeSeq uTildeSeq) :
    (0 : EReal) < Filter.liminf
      (fun k ↦ (girLamTildeSeq (fun x ↦ ‖x‖ ^ 2) (logPenalty 1) linearLoss
        modelWitnessPartition modelWitnessMatrix modelWitnessRhs 4
        εSeq xSeq xTildeSeq uTildeSeq k : EReal)) atTop ∧
    (∀ i : Fin 2, Tendsto (fun k ↦ derivWithin linearLoss (Set.Ici 0)
        ((⟪rowVec modelWitnessMatrix i, xSeq k⟫_ℝ - modelWitnessRhs i) ^ 2) *
        ⟪rowVec modelWitnessMatrix i, xTildeSeq (k + 1) - xSeq k⟫_ℝ) atTop (𝓝 0)) ∧
    (∀ xStar : EuclideanSpace ℝ (Fin 4), MapClusterPt xStar atTop xSeq →
      residualLoss linearLoss modelWitnessMatrix modelWitnessRhs xStar = 4) ∧
    Bornology.IsBounded
      (Set.range (girLamTildeSeq (fun x ↦ ‖x‖ ^ 2) (logPenalty 1) linearLoss
        modelWitnessPartition modelWitnessMatrix modelWitnessRhs 4
        εSeq xSeq xTildeSeq uTildeSeq)) ∧
    (∀ xStar : EuclideanSpace ℝ (Fin 4), MapClusterPt xStar atTop xSeq →
      IsStationaryPoint (logPenalty 1) linearLoss
        modelWitnessPartition modelWitnessMatrix modelWitnessRhs 4 xStar) ∧
    ∃ xStar : EuclideanSpace ℝ (Fin 4),
      MapClusterPt xStar atTop xSeq ∧
      IsStationaryPoint (logPenalty 1) linearLoss
        modelWitnessPartition modelWitnessMatrix modelWitnessRhs 4 xStar :=
  theorem2_subsequential_convergence_of_isSigmaNonDegenerate
    isModelAssumption_modelWitness_linear isGroupPartition_modelWitnessPartition
    isBregmanGenerator_norm_sq (isSigmaNonDegenerate_linearLoss 2 4) hrun

end

end Papers.arxiv_2511_19163
