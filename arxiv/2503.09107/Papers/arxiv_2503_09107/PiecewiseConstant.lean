module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Modeling of
   Rumor Propagation in Large Populations with Network via Graphon Games", arXiv:2503.09107,
   https://arxiv.org/abs/2503.09107. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09107.Defs
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.OfMatrix
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Piecewise-Constant Step Graphon Games, Fixed-Point Iteration, and Numerical Models

This module formalizes the finite-dimensional reduction of the continuum SKIR rumor-propagation
graphon game when the underlying graphon and agent parameters are piecewise constant across `K`
population groups on `I = [0, 1]`, together with the continuous-time fixed-point iteration and the
concrete four-group age and social-platform models.

## Main declarations

- `cumWeight`, `intervalCell`, `intervalBlockOf`, `volume_intervalBlockOf_toReal`: interval
  breakpoints, measurable group assignment on `I = [0, 1]`, and exact Lebesgue block masses.
- `BlockGraphonGame`, `BlockGraphonGame.toGraphon`, `BlockGraphonGame.toGraphonRumorGame`,
  `BlockGraphonGame.exists_stepGraphon_eq_toGraphon`,
  `BlockGraphonGame.toGraphon_eq_ofMatrix_comap`: piecewise-constant games and step-graphon bridges.
- `BlockGraphonGame.blockMass`, `BlockGraphonGame.blockAggregateI`,
  `BlockGraphonGame.blockAggregateK`, `IsBlockTrajectory`, `IsBlockConsistent`,
  `isPopulationConsistent_of_blockConsistent`: finite-dimensional reduction of aggregates and KFP.
- `BlockGraphonGame.blockHamiltonian`, `BlockGraphonGame.blockUnconstrainedRate`,
  `BlockGraphonGame.blockClampedRate`, `IsBlockHJBSolution`, `IsBlockFBODESolutionWith`,
  `IsBlockFBODESolution`, `IsAlgo1Step`, `blockSupResidual`, `algo1Terminates`,
  `isBlockFBODESolution_iff_fixedPoint_algo1`: `K`-block FBODE system and fixed-point iteration.
- `exp1GraphonMatrix`, `exp1BlockGame`, `equalFourWeights`, `exp1Policy0Game`, `exp1Policy1Game`,
  `exp1Policy2Game`, `exp1Policy0Game_contraction_cond`: four-age-group policy comparison models.
- `exp2GraphonMatrix`, `exp2PlatformGame`, `exp2Facebook_rowSum_gt`,
  `transitionRateWithResuscept`, `kolmogorovDriftWithResuscept`: four-platform social-media model,
  Facebook connectivity dominance, and the SKIRRS `R → S` resusceptibility generator.

## Source correspondence

Formalizes Section `\label{sec:algo-num}`, Algorithm `\label{algo:pccgraphon}`, Table
`\label{tab:e1graphon}`, Table `\label{tab:e1param}`, Table `\label{tab:e2graphon}`, and Table
`\label{tab:e2coef}`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal unitInterval

namespace Papers.arxiv_2503_09107

/-! ## Interval Partition Assignment on `I = [0, 1]` -/

/-- Cumulative sum `∑_{k < j} m_k` of the first `j` group weights in `m : Fin K → ℝ`. -/
def cumWeight {K : ℕ} (m : Fin K → ℝ) (j : ℕ) : ℝ :=
  ∑ k : Fin K, if (k : ℕ) < j then m k else 0

/-- Defining equality for `cumWeight`. -/
theorem cumWeight_def {K : ℕ} (m : Fin K → ℝ) (j : ℕ) :
    cumWeight m j = ∑ k : Fin K, if (k : ℕ) < j then m k else 0 := rfl

/-- The cumulative weight at breakpoint `0` is `0`. -/
@[simp, grind =]
theorem cumWeight_zero {K : ℕ} (m : Fin K → ℝ) : cumWeight m 0 = 0 := by simp [cumWeight]

/-- Advancing the breakpoint across `k : Fin K` adds `m k`. -/
theorem cumWeight_succ {K : ℕ} (m : Fin K → ℝ) (k : Fin K) :
    cumWeight m ((k : ℕ) + 1) = cumWeight m k + m k := by
  have hsplit (i : Fin K) : (if (i : ℕ) < (k : ℕ) + 1 then m i else 0) =
      (if (i : ℕ) < (k : ℕ) then m i else 0) + (if i = k then m i else 0) := by
    by_cases hik : i = k
    · subst hik; simp
    · have hval : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hik (Fin.ext h)
      by_cases hlt : (i : ℕ) < (k : ℕ)
      · simp [hlt, Nat.lt_succ_of_lt hlt, hik]
      · simp [hlt, show ¬((i : ℕ) < (k : ℕ) + 1) by omega, hik]
  simp_rw [cumWeight, hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The cumulative weight at `K` equals the total weight sum. -/
@[simp, grind =]
theorem cumWeight_last {K : ℕ} (m : Fin K → ℝ) : cumWeight m K = ∑ k : Fin K, m k :=
  Finset.sum_congr rfl fun k _ ↦ ite_eq_left k.isLt

/-- For nonnegative group weights, `cumWeight m` is monotone in the breakpoint index. -/
theorem cumWeight_mono {K : ℕ} {m : Fin K → ℝ} (hm : ∀ k, 0 ≤ m k) : Monotone (cumWeight m) := by
  intro i j hij
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hki : (k : ℕ) < i
  · rw [ite_eq_left hki, ite_eq_left (lt_of_lt_of_le hki hij)]
  · rw [ite_eq_right hki]; split_ifs <;> [exact hm k; exact le_rfl]

/-- When `m` is nonnegative and sums to `1`, every cumulative weight up to `K` lies in `[0, 1]`. -/
theorem cumWeight_mem_Icc {K : ℕ} {m : Fin K → ℝ} (hm : ∀ k, 0 ≤ m k)
    (hsum : ∑ k : Fin K, m k = 1) {j : ℕ} (hj : j ≤ K) : cumWeight m j ∈ Icc (0 : ℝ) 1 :=
  ⟨by simpa [cumWeight_zero] using cumWeight_mono hm (Nat.zero_le j),
    (cumWeight_mono hm hj).trans_eq ((cumWeight_last m).trans hsum)⟩

/-- The `k`-th subinterval cell of `I = [0, 1]` associated with weights `m : Fin K → ℝ`, half-open
on the right for `k + 1 < K` and closed at `1` for the final block `k + 1 = K`. -/
def intervalCell {K : ℕ} (m : Fin K → ℝ) (k : Fin K) : Set I :=
  if (k : ℕ) + 1 < K then
    {x : I | cumWeight m k ≤ (x : ℝ) ∧ (x : ℝ) < cumWeight m ((k : ℕ) + 1)}
  else {x : I | cumWeight m k ≤ (x : ℝ)}

/-- Defining equality for `intervalCell`. -/
theorem intervalCell_def {K : ℕ} (m : Fin K → ℝ) (k : Fin K) :
    intervalCell m k = if (k : ℕ) + 1 < K then
        {x : I | cumWeight m k ≤ (x : ℝ) ∧ (x : ℝ) < cumWeight m ((k : ℕ) + 1)}
      else {x : I | cumWeight m k ≤ (x : ℝ)} := rfl

/-- Canonical measurable assignment mapping each agent index `x ∈ I` to its interval group in
`Fin K` under breakpoint weights `m : Fin K → ℝ`. -/
def intervalBlockOf {K : ℕ} [NeZero K] (m : Fin K → ℝ) (x : I) : Fin K := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty
    fun k : Fin K ↦ if cumWeight m k ≤ (x : ℝ) then k else 0

/-- Exact order characterization of `intervalBlockOf`: `intervalBlockOf m x = k` if and only if
`cumWeight m k ≤ x` and `x < cumWeight m j` for all `j > k`. -/
theorem intervalBlockOf_eq_iff {K : ℕ} [NeZero K] (m : Fin K → ℝ) (x : I) (k : Fin K) :
    intervalBlockOf m x = k ↔
      cumWeight m k ≤ (x : ℝ) ∧ ∀ j : Fin K, k < j → (x : ℝ) < cumWeight m j := by
  classical
  let g : Fin K → Fin K := fun i ↦ if cumWeight m i ≤ (x : ℝ) then i else 0
  have hdef : intervalBlockOf m x = Finset.univ.sup' Finset.univ_nonempty g := by
    simp only [intervalBlockOf, g]
  rw [hdef]
  constructor
  · intro hk
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
    rw [hk] at hi
    refine ⟨?_, fun j hkj ↦ ?_⟩
    · by_cases hk0 : k = 0
      · subst hk0; simpa [cumWeight_zero] using x.2.1
      · by_cases hci : cumWeight m i ≤ (x : ℝ)
        · have hik : i = k := by simpa [g, hci] using hi.symm
          rwa [← hik]
        · exact absurd (by simpa [g, hci] using hi) hk0
    · by_contra hnotlt
      have hgj : g j = j := ite_eq_left (not_lt.mp hnotlt)
      exact not_lt_of_ge
        (hgj.symm.trans_le ((Finset.le_sup' g (Finset.mem_univ j)).trans_eq hk)) hkj
  · rintro ⟨hck, hgt⟩
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty g fun i _ ↦ ?_)
      ((ite_eq_left hck).symm.trans_le (Finset.le_sup' g (Finset.mem_univ k)))
    by_cases hik : i ≤ k
    · dsimp [g]; split_ifs <;> [exact hik; exact Fin.zero_le k]
    · dsimp [g]; rw [ite_eq_right (not_le_of_gt (hgt i (lt_of_not_ge hik)))]; exact Fin.zero_le k

/-- Measurability of `intervalBlockOf m` for any weight vector `m : Fin K → ℝ`. -/
theorem measurable_intervalBlockOf {K : ℕ} [NeZero K] (m : Fin K → ℝ) :
    Measurable (intervalBlockOf m) := by
  refine measurable_to_countable' fun k ↦ ?_
  have hpre : intervalBlockOf m ⁻¹' {k} = ((↑) ⁻¹' Ici (cumWeight m k)) ∩
      ⋂ j : {j : Fin K // k < j}, ((↑) ⁻¹' Iio (cumWeight m j.1)) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, intervalBlockOf_eq_iff, mem_inter_iff, mem_Ici,
      mem_iInter, mem_Iio, Subtype.forall]
  rw [hpre]
  exact (measurable_subtype_coe measurableSet_Ici).inter
    (MeasurableSet.iInter fun _ ↦ measurable_subtype_coe measurableSet_Iio)

/-- Under nonnegative weights `m`, the fibre `intervalBlockOf m ⁻¹' {k}` is `intervalCell m k`. -/
theorem preimage_intervalBlockOf_eq_intervalCell {K : ℕ} [NeZero K] {m : Fin K → ℝ}
    (hm : ∀ k, 0 ≤ m k) (k : Fin K) : intervalBlockOf m ⁻¹' {k} = intervalCell m k := by
  ext x
  rw [mem_preimage, mem_singleton_iff, intervalBlockOf_eq_iff, intervalCell_def]
  by_cases hk : (k : ℕ) + 1 < K
  · rw [ite_eq_left hk]
    refine ⟨fun h ↦ ⟨h.1, h.2 ⟨(k : ℕ) + 1, hk⟩ (by simp [Fin.lt_def])⟩,
      fun h ↦ ⟨h.1, fun j hkj ↦ lt_of_lt_of_le h.2
        (cumWeight_mono hm (Nat.succ_le_of_lt (Fin.lt_def.mp hkj)))⟩⟩
  · rw [ite_eq_right hk]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun j hkj ↦ ?_⟩⟩
    have := j.isLt; have : (k : ℕ) < (j : ℕ) := Fin.lt_def.mp hkj; omega

/-- For any nonnegative weights `m : Fin K → ℝ` summing to `1`, the Lebesgue measure of the `k`-th
interval block in `I = [0, 1]` equals `m k`. -/
theorem volume_intervalBlockOf_toReal {K : ℕ} [NeZero K] {m : Fin K → ℝ}
    (hm : ∀ k, 0 ≤ m k) (hsum : ∑ k : Fin K, m k = 1) (k : Fin K) :
    (volume (intervalBlockOf m ⁻¹' {k})).toReal = m k := by
  rw [preimage_intervalBlockOf_eq_intervalCell hm k, intervalCell_def]
  let a : I := ⟨cumWeight m k, cumWeight_mem_Icc hm hsum (Nat.le_of_lt k.isLt)⟩
  by_cases hk : (k : ℕ) + 1 < K
  · rw [ite_eq_left hk]
    let b : I := ⟨cumWeight m ((k : ℕ) + 1), cumWeight_mem_Icc hm hsum (Nat.le_of_lt hk)⟩
    have hset : {x : I | cumWeight m k ≤ (x : ℝ) ∧ (x : ℝ) < cumWeight m ((k : ℕ) + 1)} =
        Ico a b := rfl
    have hba : (b : ℝ) - (a : ℝ) = m k := by
      change cumWeight m ((k : ℕ) + 1) - cumWeight m k = m k
      rw [cumWeight_succ, add_sub_cancel_left]
    rw [hset, unitInterval.volume_Ico, hba, ENNReal.toReal_ofReal (hm k)]
  · rw [ite_eq_right hk]
    have hset : {x : I | cumWeight m k ≤ (x : ℝ)} = Ici a := rfl
    have hlast : (k : ℕ) + 1 = K := by have := k.isLt; omega
    have hcK : cumWeight m ((k : ℕ) + 1) = 1 := by rw [hlast, cumWeight_last, hsum]
    rw [cumWeight_succ] at hcK
    have h1a : 1 - (a : ℝ) = m k := by change 1 - cumWeight m k = m k; linarith
    rw [hset, unitInterval.volume_Ici, h1a, ENNReal.toReal_ofReal (hm k)]

/-! ## Piecewise-Constant Block Graphon Games and Step-Graphon Bridges -/

/-- A `K`-group piecewise-constant SKIR rumor-propagation graphon game on `I = [0, 1]`, specified
by a measurable group assignment `blockOf : I → Fin K`, a symmetric `[0, 1]`-valued `K × K`
interaction matrix `blockMatrix`, and groupwise homogeneous model coefficients. -/
@[ext]
structure BlockGraphonGame (K : ℕ) where
  /-- Terminal time horizon `T`. -/
  horizon : ℝ
  /-- Upper bound `Abar` on admissible communication rates. -/
  controlBound : ℝ
  /-- Measurable group assignment partitioning `I` into `K` blocks. -/
  blockOf : I → Fin K
  /-- Measurability of `blockOf`. -/
  measurable_blockOf : Measurable blockOf
  /-- Symmetric `K × K` interaction weight matrix with entries in `[0, 1]`. -/
  blockMatrix : Fin K → Fin K → Icc (0 : ℝ) 1
  /-- Symmetry of the block weight matrix. -/
  blockMatrix_symm : ∀ k l, blockMatrix k l = blockMatrix l k
  /-- Group-specific base meeting intensity in compartment `S`. -/
  βS : Fin K → ℝ
  /-- Group-specific base meeting intensity in compartment `K`. -/
  βK : Fin K → ℝ
  /-- Group-specific base meeting intensity in compartment `I`. -/
  βI : Fin K → ℝ
  /-- Group-specific forgetting rate from `K` to `R`. -/
  μK : Fin K → ℝ
  /-- Group-specific forgetting rate from `I` to `R`. -/
  μI : Fin K → ℝ
  /-- Regulator reward schedule in compartment `K`. -/
  lamK : ℝ → ℝ
  /-- Regulator target communication schedule in compartment `I`. -/
  lamI : ℝ → ℝ
  /-- Group-specific terminal penalty in compartment `I`. -/
  terminalPenalty : Fin K → ℝ
  /-- Group-specific initial state distribution over `SKIRState`. -/
  initDist : Fin K → SKIRState → ℝ

namespace BlockGraphonGame

/-- Construct a `BlockGraphonGame K` from interval lengths `m : Fin K → ℝ` via `intervalBlockOf`. -/
def ofIntervals {K : ℕ} [NeZero K] (horizon controlBound : ℝ) (m : Fin K → ℝ)
    (blockMatrix : Fin K → Fin K → Icc (0 : ℝ) 1)
    (blockMatrix_symm : ∀ k l, blockMatrix k l = blockMatrix l k)
    (βS βK βI μK μI : Fin K → ℝ) (lamK lamI : ℝ → ℝ)
    (terminalPenalty : Fin K → ℝ) (initDist : Fin K → SKIRState → ℝ) : BlockGraphonGame K :=
  ⟨horizon, controlBound, intervalBlockOf m, measurable_intervalBlockOf m,
    blockMatrix, blockMatrix_symm, βS, βK, βI, μK, μI, lamK, lamI, terminalPenalty, initDist⟩

/-- Continuum piecewise-constant graphon on `(I, volume)` induced by a `BlockGraphonGame`. -/
def toGraphon {K : ℕ} (B : BlockGraphonGame K) :
    TauCeti.DenseGraphLimits.Graphon I (volume : Measure I) where
  toFun x y := (B.blockMatrix (B.blockOf x) (B.blockOf y) : ℝ)
  symm' x y := congrArg Subtype.val (B.blockMatrix_symm (B.blockOf x) (B.blockOf y))
  meas' := (measurable_of_countable (fun pq : Fin K × Fin K ↦ (B.blockMatrix pq.1 pq.2 : ℝ))).comp
    ((B.measurable_blockOf.comp measurable_fst).prodMk (B.measurable_blockOf.comp measurable_snd))
  bdd' := ⟨1, fun x y ↦ by
    rw [abs_of_nonneg (B.blockMatrix (B.blockOf x) (B.blockOf y)).2.1]
    exact (B.blockMatrix (B.blockOf x) (B.blockOf y)).2.2⟩
  mem01' x y := (B.blockMatrix (B.blockOf x) (B.blockOf y)).2

/-- Pointwise evaluation of the induced continuum graphon `B.toGraphon`. -/
@[simp, grind =]
theorem toGraphon_apply {K : ℕ} (B : BlockGraphonGame K) (x y : I) :
    B.toGraphon x y = (B.blockMatrix (B.blockOf x) (B.blockOf y) : ℝ) := rfl

/-- Agents assigned to the same block have identical graphon interaction weights against every
agent `y ∈ I`. -/
theorem toGraphon_indistinguishable {K : ℕ} (B : BlockGraphonGame K) {x x' : I}
    (hx : B.blockOf x = B.blockOf x') (y : I) : B.toGraphon x y = B.toGraphon x' y := by simp [hx]

/-- Agents assigned to the same block have identical incoming graphon interaction weights from
every agent `x ∈ I`. -/
theorem toGraphon_indistinguishable_right {K : ℕ} (B : BlockGraphonGame K) (x : I) {y y' : I}
    (hy : B.blockOf y = B.blockOf y') : B.toGraphon x y = B.toGraphon x y' := by simp [hy]

/-- The induced graphon `B.toGraphon` equals the pullback of
`TauCeti.DenseGraphLimits.Graphon.ofMatrix` along `B.blockOf` for any probability measure `ν`. -/
theorem toGraphon_eq_ofMatrix_comap {K : ℕ} (B : BlockGraphonGame K)
    (ν : Measure (Fin K)) [IsProbabilityMeasure ν] :
    B.toGraphon =
      (TauCeti.DenseGraphLimits.Graphon.ofMatrix ν B.blockMatrix B.blockMatrix_symm).comap
        B.blockOf B.measurable_blockOf (volume : Measure I) := by ext x y; simp

/-- `B.toGraphon` is a `TauCeti.DenseGraphLimits.stepGraphon` on the measurable finite partition
`Finpartition.ofFibers B.blockOf`. -/
theorem exists_stepGraphon_eq_toGraphon {K : ℕ} (B : BlockGraphonGame K) :
    ∃ (val : (Finpartition.ofFibers B.blockOf).parts →
        (Finpartition.ofFibers B.blockOf).parts → Icc (0 : ℝ) 1)
      (hsymm : ∀ p q, val p q = val q p),
      TauCeti.DenseGraphLimits.stepGraphon (μ := (volume : Measure I))
        (Finpartition.ofFibers B.blockOf)
        (fun _ hp ↦ Finpartition.measurableSet_of_mem_ofFibers B.measurable_blockOf hp)
        val hsymm = B.toGraphon := by
  refine (TauCeti.DenseGraphLimits.exists_stepGraphon_eq_iff _ _ _).2
    fun p q x hx x' hx' y hy y' hy' ↦ ?_
  rw [toGraphon_apply, toGraphon_apply,
    Finpartition.apply_eq_of_mem_ofFibers_parts p.property hx hx',
    Finpartition.apply_eq_of_mem_ofFibers_parts q.property hy hy']

/-- Continuum `GraphonRumorGame` induced by pulling all group parameters of `B` back along
`B.blockOf`. -/
def toGraphonRumorGame {K : ℕ} (B : BlockGraphonGame K) : GraphonRumorGame :=
  ⟨B.horizon, B.controlBound, B.toGraphon,
    fun x ↦ B.βS (B.blockOf x), fun x ↦ B.βK (B.blockOf x), fun x ↦ B.βI (B.blockOf x),
    fun x ↦ B.μK (B.blockOf x), fun x ↦ B.μI (B.blockOf x), B.lamK, B.lamI,
    fun x ↦ B.terminalPenalty (B.blockOf x), fun x e ↦ B.initDist (B.blockOf x) e⟩

/-- Defining equality for `BlockGraphonGame.toGraphonRumorGame`. -/
theorem toGraphonRumorGame_def {K : ℕ} (B : BlockGraphonGame K) :
    B.toGraphonRumorGame = ⟨B.horizon, B.controlBound, B.toGraphon,
      fun x ↦ B.βS (B.blockOf x), fun x ↦ B.βK (B.blockOf x), fun x ↦ B.βI (B.blockOf x),
      fun x ↦ B.μK (B.blockOf x), fun x ↦ B.μI (B.blockOf x), B.lamK, B.lamI,
      fun x ↦ B.terminalPenalty (B.blockOf x), fun x e ↦ B.initDist (B.blockOf x) e⟩ := rfl

/-- Horizon of `B.toGraphonRumorGame`. -/
@[simp, grind =] theorem toGraphonRumorGame_horizon {K : ℕ} (B : BlockGraphonGame K) :
    B.toGraphonRumorGame.horizon = B.horizon := rfl

/-- Control bound of `B.toGraphonRumorGame`. -/
@[simp, grind =] theorem toGraphonRumorGame_controlBound {K : ℕ} (B : BlockGraphonGame K) :
    B.toGraphonRumorGame.controlBound = B.controlBound := rfl

/-- Graphon of `B.toGraphonRumorGame`. -/
@[simp, grind =] theorem toGraphonRumorGame_graphon {K : ℕ} (B : BlockGraphonGame K) :
    B.toGraphonRumorGame.graphon = B.toGraphon := rfl

/-- Transfer of `HasStandingBoundsI` from block parameters to `B.toGraphonRumorGame`. -/
theorem hasStandingBoundsI {K : ℕ} (B : BlockGraphonGame K) (hT : 0 < B.horizon)
    (hA : 0 ≤ B.controlBound) (hlamI : ContinuousOn B.lamI (Icc 0 B.horizon))
    (hlamK : ContinuousOn B.lamK (Icc 0 B.horizon))
    (hnonneg : ∀ k, 0 ≤ B.βS k ∧ 0 ≤ B.βK k ∧ 0 ≤ B.βI k ∧
      0 ≤ B.μK k ∧ 0 ≤ B.μI k ∧ 0 ≤ B.terminalPenalty k)
    (hinit : ∀ k, IsStateDist (B.initDist k)) : HasStandingBoundsI B.toGraphonRumorGame :=
  ⟨hT, hA, hlamI, hlamK, fun x ↦ hnonneg (B.blockOf x), fun x ↦ hinit (B.blockOf x),
    (measurable_of_countable B.βS).comp B.measurable_blockOf,
    (measurable_of_countable B.βK).comp B.measurable_blockOf,
    (measurable_of_countable B.βI).comp B.measurable_blockOf,
    (measurable_of_countable B.μK).comp B.measurable_blockOf,
    (measurable_of_countable B.μI).comp B.measurable_blockOf,
    (measurable_of_countable B.terminalPenalty).comp B.measurable_blockOf,
    fun e ↦ (measurable_of_countable fun k ↦ B.initDist k e).comp B.measurable_blockOf⟩

/-- Transfer of `HasStandingBoundsII` from block parameters to `B.toGraphonRumorGame`. -/
theorem hasStandingBoundsII {K : ℕ} (B : BlockGraphonGame K)
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ} (hT : 0 < B.horizon) (hA : 0 ≤ B.controlBound)
    (hlamI_cont : ContinuousOn B.lamI (Icc 0 B.horizon))
    (hlamK_cont : ContinuousOn B.lamK (Icc 0 B.horizon))
    (hnonneg : ∀ k, 0 ≤ B.βS k ∧ 0 ≤ B.βK k ∧ 0 ≤ B.βI k ∧
      0 ≤ B.μK k ∧ 0 ≤ B.μI k ∧ 0 ≤ B.terminalPenalty k)
    (hinit : ∀ k, IsStateDist (B.initDist k)) (hL : 0 ≤ LlamI) (hlamKB : 0 < lamKBar)
    (hlamIB : 0 < lamIBar) (hcB : 0 < cBar) (hβB : 0 < βBar) (hμB : 0 < μBar)
    (hlip : ∀ t ∈ Icc 0 B.horizon, ∀ t' ∈ Icc 0 B.horizon,
      |B.lamI t - B.lamI t'| ≤ LlamI * |t - t'|)
    (hlamBdd : ∀ t ∈ Icc 0 B.horizon, |B.lamK t| ≤ lamKBar ∧ |B.lamI t| ≤ lamIBar)
    (hcBdd : ∀ k, B.terminalPenalty k ≤ cBar)
    (hβBdd : ∀ k, B.βS k ≤ βBar ∧ B.βK k ≤ βBar ∧ B.βI k ≤ βBar)
    (hμBdd : ∀ k, B.μK k ≤ μBar ∧ B.μI k ≤ μBar) :
    HasStandingBoundsII B.toGraphonRumorGame LlamI lamKBar lamIBar cBar βBar μBar :=
  ⟨B.hasStandingBoundsI hT hA hlamI_cont hlamK_cont hnonneg hinit, hL, hlamKB, hlamIB, hcB, hβB,
    hμB, hlip, hlamBdd, fun x ↦ hcBdd (B.blockOf x), fun x ↦ hβBdd (B.blockOf x),
    fun x ↦ hμBdd (B.blockOf x)⟩

/-! ## Block Masses and Finite-Dimensional Aggregate Reduction -/

/-- Lebesgue mass `(volume (B.blockOf ⁻¹' {k})).toReal` of population group `k : Fin K`. -/
def blockMass {K : ℕ} (B : BlockGraphonGame K) (k : Fin K) : ℝ :=
  (volume (B.blockOf ⁻¹' {k})).toReal

/-- Defining equality for `BlockGraphonGame.blockMass`. -/
theorem blockMass_def {K : ℕ} (B : BlockGraphonGame K) (k : Fin K) :
    B.blockMass k = (volume (B.blockOf ⁻¹' {k})).toReal := rfl

/-- Every block mass is nonnegative. -/
theorem blockMass_nonneg {K : ℕ} (B : BlockGraphonGame K) (k : Fin K) : 0 ≤ B.blockMass k :=
  ENNReal.toReal_nonneg

/-- The `K` block masses of any `BlockGraphonGame K` sum to `1`. -/
theorem sum_blockMass_eq_one {K : ℕ} (B : BlockGraphonGame K) : ∑ k : Fin K, B.blockMass k = 1 := by
  simp only [blockMass, ← ENNReal.toReal_sum (fun k _ ↦ measure_ne_top volume _)]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin K)))
      (fun k : Fin K ↦ B.blockOf ⁻¹' {k}) := fun k _ l _ hkl ↦
    Disjoint.preimage B.blockOf (Set.disjoint_singleton.mpr hkl)
  have hmeas : ∀ k ∈ (Finset.univ : Finset (Fin K)), MeasurableSet (B.blockOf ⁻¹' {k}) :=
    fun k _ ↦ B.measurable_blockOf (measurableSet_singleton k)
  rw [← measure_biUnion_finset hdisj hmeas]
  have huniv : (⋃ k ∈ (Finset.univ : Finset (Fin K)), B.blockOf ⁻¹' {k}) = univ := by ext x; simp
  rw [huniv, measure_univ, ENNReal.toReal_one]

/-- Every block mass is at most `1`. -/
theorem blockMass_le_one {K : ℕ} (B : BlockGraphonGame K) (k : Fin K) : B.blockMass k ≤ 1 :=
  B.sum_blockMass_eq_one ▸ Finset.single_le_sum (fun l _ ↦ B.blockMass_nonneg l) (Finset.mem_univ k)

/-- Exact block mass `m k` when `B.blockOf = intervalBlockOf m` for nonnegative `m` summing to 1. -/
theorem blockMass_intervalBlockOf {K : ℕ} [NeZero K] (B : BlockGraphonGame K) {m : Fin K → ℝ}
    (hblock : B.blockOf = intervalBlockOf m) (hm : ∀ k, 0 ≤ m k) (hsum : ∑ k : Fin K, m k = 1)
    (k : Fin K) : B.blockMass k = m k := by
  rw [blockMass, hblock]; exact volume_intervalBlockOf_toReal hm hsum k

/-- Integrating `y ↦ g (B.blockOf y)` over `I` reduces to `∑ l : Fin K, B.blockMass l * g l`. -/
theorem integral_comp_blockOf {K : ℕ} (B : BlockGraphonGame K) (g : Fin K → ℝ) :
    (∫ y : I, g (B.blockOf y)) = ∑ l : Fin K, B.blockMass l * g l := by
  have hpw : (fun y : I ↦ g (B.blockOf y)) =
      fun y : I ↦ ∑ l : Fin K, (B.blockOf ⁻¹' {l}).indicator (fun _ ↦ g l) y := by
    ext y; symm; rw [Finset.sum_eq_single (B.blockOf y)]
    · simp
    · exact fun l _ hl ↦ indicator_of_notMem (by simp [Ne.symm hl]) _
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  have hmeas (l : Fin K) : MeasurableSet (B.blockOf ⁻¹' {l}) :=
    B.measurable_blockOf (measurableSet_singleton l)
  rw [hpw, integral_finsetSum Finset.univ (fun l _ ↦ (integrable_const (g l)).indicator (hmeas l))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_indicator (hmeas l), setIntegral_const, Measure.real, smul_eq_mul, blockMass]

/-- Finite-dimensional `K`-group aggregate `Z_{t, I}^k` in compartment `I`. -/
def blockAggregateI {K : ℕ} (B : BlockGraphonGame K) (α p : Fin K → ℝ → SKIRState → ℝ) (t : ℝ)
    (k : Fin K) : ℝ := ∑ l : Fin K, B.blockMass l * (B.blockMatrix k l : ℝ) * α l t .I * p l t .I

/-- Defining equality for `BlockGraphonGame.blockAggregateI`. -/
theorem blockAggregateI_def {K : ℕ} (B : BlockGraphonGame K) (α p : Fin K → ℝ → SKIRState → ℝ)
    (t : ℝ) (k : Fin K) : B.blockAggregateI α p t k =
      ∑ l : Fin K, B.blockMass l * (B.blockMatrix k l : ℝ) * α l t .I * p l t .I := rfl

/-- Finite-dimensional `K`-group aggregate `Z_{t, K}^k` in compartment `K`. -/
def blockAggregateK {K : ℕ} (B : BlockGraphonGame K) (α p : Fin K → ℝ → SKIRState → ℝ) (t : ℝ)
    (k : Fin K) : ℝ := ∑ l : Fin K, B.blockMass l * (B.blockMatrix k l : ℝ) * α l t .K * p l t .K

/-- Defining equality for `BlockGraphonGame.blockAggregateK`. -/
theorem blockAggregateK_def {K : ℕ} (B : BlockGraphonGame K) (α p : Fin K → ℝ → SKIRState → ℝ)
    (t : ℝ) (k : Fin K) : B.blockAggregateK α p t k =
      ∑ l : Fin K, B.blockMass l * (B.blockMatrix k l : ℝ) * α l t .K * p l t .K := rfl

/-- Exact reduction of `graphonAggregateI` to `B.blockAggregateI` on block-lifted profiles. -/
theorem graphonAggregateI_lift_eq_blockAggregateI {K : ℕ} (B : BlockGraphonGame K)
    (α p : Fin K → ℝ → SKIRState → ℝ) (t : ℝ) (x : I) :
    graphonAggregateI B.toGraphon (fun y ↦ α (B.blockOf y)) (fun y ↦ p (B.blockOf y)) t x =
      B.blockAggregateI α p t (B.blockOf x) := by
  rw [graphonAggregateI_def]
  simpa only [toGraphon_apply, blockAggregateI_def, mul_assoc] using B.integral_comp_blockOf
    (fun l ↦ (B.blockMatrix (B.blockOf x) l : ℝ) * α l t .I * p l t .I)

/-- Exact reduction of `graphonAggregateK` to `B.blockAggregateK` on block-lifted profiles. -/
theorem graphonAggregateK_lift_eq_blockAggregateK {K : ℕ} (B : BlockGraphonGame K)
    (α p : Fin K → ℝ → SKIRState → ℝ) (t : ℝ) (x : I) :
    graphonAggregateK B.toGraphon (fun y ↦ α (B.blockOf y)) (fun y ↦ p (B.blockOf y)) t x =
      B.blockAggregateK α p t (B.blockOf x) := by
  rw [graphonAggregateK_def]
  simpa only [toGraphon_apply, blockAggregateK_def, mul_assoc] using B.integral_comp_blockOf
    (fun l ↦ (B.blockMatrix (B.blockOf x) l : ℝ) * α l t .K * p l t .K)

/-- Nonnegativity of `B.blockAggregateI` when block controls and distributions are nonnegative. -/
theorem blockAggregateI_nonneg {K : ℕ} (B : BlockGraphonGame K)
    {α p : Fin K → ℝ → SKIRState → ℝ} {t : ℝ} (hα : ∀ l, 0 ≤ α l t .I) (hp : ∀ l, 0 ≤ p l t .I)
    (k : Fin K) : 0 ≤ B.blockAggregateI α p t k :=
  Finset.sum_nonneg fun l _ ↦ mul_nonneg
    (mul_nonneg (mul_nonneg (B.blockMass_nonneg l) (B.blockMatrix k l).2.1) (hα l)) (hp l)

/-- Nonnegativity of `B.blockAggregateK` when block controls and distributions are nonnegative. -/
theorem blockAggregateK_nonneg {K : ℕ} (B : BlockGraphonGame K)
    {α p : Fin K → ℝ → SKIRState → ℝ} {t : ℝ} (hα : ∀ l, 0 ≤ α l t .K) (hp : ∀ l, 0 ≤ p l t .K)
    (k : Fin K) : 0 ≤ B.blockAggregateK α p t k :=
  Finset.sum_nonneg fun l _ ↦ mul_nonneg
    (mul_nonneg (mul_nonneg (B.blockMass_nonneg l) (B.blockMatrix k l).2.1) (hα l)) (hp l)

end BlockGraphonGame

/-- Finite-dimensional forward Kolmogorov ODE for population group `k : Fin K` driven by aggregate
curves `zK`, `zI` and feedback control `ctrl`. -/
def IsBlockTrajectory {K : ℕ} (B : BlockGraphonGame K) (k : Fin K) (zK zI : ℝ → ℝ)
    (ctrl : ℝ → SKIRState → ℝ) (pk : ℝ → SKIRState → ℝ) : Prop :=
  (∀ e, ContinuousOn (fun t ↦ pk t e) (Icc 0 B.horizon)) ∧
  (∀ e, pk 0 e = B.initDist k e) ∧
  (∀ t ∈ Ioo 0 B.horizon, ∀ e, HasDerivAt (fun s ↦ pk s e)
    (kolmogorovDrift (B.βS k) (B.βK k) (B.βI k) (B.μK k) (B.μI k) (ctrl t) (zK t) (zI t)
      (pk t) e) t)

/-- Finite-dimensional `K`-group consistency of block strategy profile `α` and block distribution
flow `p` in the probability simplex under `(blockAggregateK, blockAggregateI)`. -/
def IsBlockConsistent {K : ℕ} (B : BlockGraphonGame K) (α p : Fin K → ℝ → SKIRState → ℝ) : Prop :=
  (∀ k, IsAdmissibleControl B.toGraphonRumorGame (α k)) ∧
  (∀ k, ∀ t ∈ Icc 0 B.horizon, IsStateDist (p k t)) ∧
  (∀ k, IsBlockTrajectory B k (fun t ↦ B.blockAggregateK α p t k)
    (fun t ↦ B.blockAggregateI α p t k) (α k) (p k))

/-- Lifting any finite-dimensional `K`-block consistent pair `(α, p)` along `B.blockOf` yields a
population-consistent quadruple for the continuum `GraphonRumorGame` `B.toGraphonRumorGame`. -/
theorem isPopulationConsistent_of_blockConsistent {K : ℕ} (B : BlockGraphonGame K)
    {α p : Fin K → ℝ → SKIRState → ℝ} (h : IsBlockConsistent B α p) :
    IsPopulationConsistent B.toGraphonRumorGame
      (fun x ↦ α (B.blockOf x)) (fun x ↦ p (B.blockOf x))
      (fun x t ↦ B.blockAggregateK α p t (B.blockOf x))
      (fun x t ↦ B.blockAggregateI α p t (B.blockOf x)) := by
  rcases h with ⟨hα, hdist, htraj⟩
  refine ⟨⟨fun x ↦ hα (B.blockOf x), fun t _ e ↦
      (measurable_of_countable fun k ↦ α k t e).comp B.measurable_blockOf⟩,
    fun t _ e ↦ (measurable_of_countable fun k ↦ p k t e).comp B.measurable_blockOf,
    fun x t ht ↦ hdist (B.blockOf x) t ht, fun x ↦ htraj (B.blockOf x),
    fun x t _ ↦ (B.graphonAggregateI_lift_eq_blockAggregateI α p t x).symm,
    fun x t _ ↦ (B.graphonAggregateK_lift_eq_blockAggregateK α p t x).symm⟩

/-- Well-posedness of the finite-dimensional `k`-th block forward Kolmogorov ODE on
`[0, B.horizon]`. -/
theorem existsUnique_blockTrajectory {K : ℕ} (B : BlockGraphonGame K) (k : Fin K)
    (hT : 0 ≤ B.horizon) (hβS : 0 ≤ B.βS k) (hβK : 0 ≤ B.βK k) (hβI : 0 ≤ B.βI k)
    (hμK : 0 ≤ B.μK k) (hμI : 0 ≤ B.μI k) (hinit : IsStateDist (B.initDist k))
    {zK zI : ℝ → ℝ} (hzK_cont : ContinuousOn zK (Icc 0 B.horizon))
    (hzI_cont : ContinuousOn zI (Icc 0 B.horizon))
    (hzK_nonneg : ∀ t ∈ Icc 0 B.horizon, 0 ≤ zK t)
    (hzI_nonneg : ∀ t ∈ Icc 0 B.horizon, 0 ≤ zI t)
    {ctrl : ℝ → SKIRState → ℝ} (hctrl : IsAdmissibleControl B.toGraphonRumorGame ctrl) :
    ∃ pk : ℝ → SKIRState → ℝ, IsBlockTrajectory B k zK zI ctrl pk ∧
      (∀ t ∈ Icc 0 B.horizon, IsStateDist (pk t)) ∧
      ∀ q : ℝ → SKIRState → ℝ, IsBlockTrajectory B k zK zI ctrl q →
        (∀ t ∈ Ioo 0 B.horizon, ∀ e, q t e ∈ Icc (0 : ℝ) 1) →
        ∀ t ∈ Icc 0 B.horizon, ∀ e, q t e = pk t e := by
  let Gaux := GraphonRumorGame.ofConstRates B.horizon B.controlBound B.toGraphon
    (B.βS k) (B.βK k) (B.βI k) (B.μK k) (B.μI k) B.lamK B.lamI
    (fun _ ↦ B.terminalPenalty k) (fun _ ↦ B.initDist k)
  exact existsUnique_agentStateTrajectory Gaux (0 : I) hT hβS hβK hβI hμK hμI hinit
    hzK_cont hzI_cont hzK_nonneg hzI_nonneg hctrl

/-! ## Finite-Dimensional KFP-HJB System and Fixed-Point Iteration -/

namespace BlockGraphonGame

/-- Group-`k` individual Hamiltonian `H^k(t, e, (zK, zI), uk, α)` combining the controlled
transition generator `Q^k` and running cost `f`. -/
def blockHamiltonian {K : ℕ} (B : BlockGraphonGame K) (k : Fin K) (t zK zI : ℝ)
    (uk : SKIRState → ℝ) (e : SKIRState) (α : ℝ) : ℝ :=
  (∑ e' : SKIRState,
    transitionRate (B.βS k) (B.βK k) (B.βI k) (B.μK k) (B.μI k) α zK zI e e' * uk e') +
    runningCost B.lamK B.lamI t e α

/-- Defining equality for `BlockGraphonGame.blockHamiltonian`. -/
theorem blockHamiltonian_def {K : ℕ} (B : BlockGraphonGame K) (k : Fin K) (t zK zI : ℝ)
    (uk : SKIRState → ℝ) (e : SKIRState) (α : ℝ) :
    B.blockHamiltonian k t zK zI uk e α = (∑ e' : SKIRState,
      transitionRate (B.βS k) (B.βK k) (B.βI k) (B.μK k) (B.μI k) α zK zI e e' * uk e') +
      runningCost B.lamK B.lamI t e α := rfl

/-- Unconstrained first-order optimal communication rate `φ_unc^k(t, e)` for group `k`. -/
def blockUnconstrainedRate {K : ℕ} (B : BlockGraphonGame K) (u : Fin K → ℝ → SKIRState → ℝ)
    (zK zI : Fin K → ℝ → ℝ) (k : Fin K) (t : ℝ) (e : SKIRState) : ℝ :=
  match e with
  | .S => 1 + B.βS k * zK k t * (u k t .S - u k t .K) + B.βS k * zI k t * (u k t .S - u k t .I)
  | .K => 1 + B.βK k * zI k t * (u k t .K - u k t .I)
  | .I => (1 / 2 : ℝ) * (B.lamI t + 1 + B.βI k * zK k t * (u k t .I - u k t .K))
  | .R => 1

/-- Admissible `[0, B.controlBound]`-projected optimal feedback communication rate `φ^k(t, e)`. -/
def blockClampedRate {K : ℕ} (B : BlockGraphonGame K) (u : Fin K → ℝ → SKIRState → ℝ)
    (zK zI : Fin K → ℝ → ℝ) (k : Fin K) (t : ℝ) (e : SKIRState) : ℝ :=
  max 0 (min B.controlBound (B.blockUnconstrainedRate u zK zI k t e))

/-- Defining equality for `BlockGraphonGame.blockClampedRate`. -/
theorem blockClampedRate_def {K : ℕ} (B : BlockGraphonGame K) (u : Fin K → ℝ → SKIRState → ℝ)
    (zK zI : Fin K → ℝ → ℝ) (k : Fin K) (t : ℝ) (e : SKIRState) : B.blockClampedRate u zK zI k t e =
      max 0 (min B.controlBound (B.blockUnconstrainedRate u zK zI k t e)) := rfl

/-- Whenever `0 ≤ B.controlBound`, `B.blockClampedRate` takes values in `[0, B.controlBound]`. -/
theorem blockClampedRate_mem_Icc {K : ℕ} (B : BlockGraphonGame K) (hA : 0 ≤ B.controlBound)
    (u : Fin K → ℝ → SKIRState → ℝ) (zK zI : Fin K → ℝ → ℝ) (k : Fin K) (t : ℝ) (e : SKIRState) :
    B.blockClampedRate u zK zI k t e ∈ Icc 0 B.controlBound :=
  ⟨le_max_left _ _, max_le hA (min_le_left _ _)⟩

/-- Clamping leaves `B.blockUnconstrainedRate` unchanged when it lies in `[0, B.controlBound]`. -/
theorem blockClampedRate_eq_unconstrained {K : ℕ} (B : BlockGraphonGame K)
    (u : Fin K → ℝ → SKIRState → ℝ) (zK zI : Fin K → ℝ → ℝ) (k : Fin K) (t : ℝ) (e : SKIRState)
    (hmem : B.blockUnconstrainedRate u zK zI k t e ∈ Icc 0 B.controlBound) :
    B.blockClampedRate u zK zI k t e = B.blockUnconstrainedRate u zK zI k t e := by
  rw [blockClampedRate, min_eq_right hmem.2, max_eq_right hmem.1]

private theorem clamp_quad_le {A c α : ℝ} (hA : 0 ≤ A) (hα : α ∈ Icc 0 A) :
    (max 0 (min A c) - c) ^ 2 ≤ (α - c) ^ 2 := by
  have hα0 : 0 ≤ α := hα.1; have hαA : α ≤ A := hα.2
  by_cases hc0 : c < 0
  · rw [min_eq_right ((le_of_lt hc0).trans hA), max_eq_left (le_of_lt hc0)]; nlinarith
  · push Not at hc0; by_cases hcA : A < c
    · rw [min_eq_left (le_of_lt hcA), max_eq_right hA]; nlinarith
    · push Not at hcA; rw [min_eq_right hcA, max_eq_right hc0]; nlinarith [sq_nonneg (α - c)]

/-- `B.blockClampedRate` minimizes `B.blockHamiltonian` over `α ∈ [0, B.controlBound]`. -/
theorem blockClampedRate_le_blockHamiltonian {K : ℕ} (B : BlockGraphonGame K)
    (hA : 0 ≤ B.controlBound) (u : Fin K → ℝ → SKIRState → ℝ) (zK zI : Fin K → ℝ → ℝ)
    (k : Fin K) (t : ℝ) (e : SKIRState) {α : ℝ} (hα : α ∈ Icc 0 B.controlBound) :
    B.blockHamiltonian k t (zK k t) (zI k t) (u k t) e (B.blockClampedRate u zK zI k t e) ≤
      B.blockHamiltonian k t (zK k t) (zI k t) (u k t) e α := by
  have hq := clamp_quad_le hA hα (c := B.blockUnconstrainedRate u zK zI k t e)
  cases e <;> simp only [blockHamiltonian_def, SKIRState.sum_eq, transitionRate_S_S,
    transitionRate_S_K, transitionRate_S_I, transitionRate_S_R, transitionRate_K_S,
    transitionRate_K_K, transitionRate_K_I, transitionRate_K_R, transitionRate_I_S,
    transitionRate_I_K, transitionRate_I_I, transitionRate_I_R, transitionRate_R, runningCost_S,
    runningCost_K, runningCost_I, runningCost_R, blockClampedRate_def,
    blockUnconstrainedRate] at hq ⊢ <;> nlinarith

/-- Time continuity of `B.blockClampedRate` when `B.lamI`, `u`, `zK`, and `zI` are continuous on
`[0, B.horizon]`. -/
theorem continuousOn_blockClampedRate {K : ℕ} (B : BlockGraphonGame K)
    (hlamI : ContinuousOn B.lamI (Icc 0 B.horizon)) {u : Fin K → ℝ → SKIRState → ℝ}
    (hu : ∀ k e, ContinuousOn (fun t ↦ u k t e) (Icc 0 B.horizon)) {zK zI : Fin K → ℝ → ℝ}
    (hzK : ∀ k, ContinuousOn (zK k) (Icc 0 B.horizon))
    (hzI : ∀ k, ContinuousOn (zI k) (Icc 0 B.horizon)) (k : Fin K) (e : SKIRState) :
    ContinuousOn (fun t ↦ B.blockClampedRate u zK zI k t e) (Icc 0 B.horizon) := by
  have hunc : ContinuousOn (fun t ↦ B.blockUnconstrainedRate u zK zI k t e) (Icc 0 B.horizon) := by
    cases e
    · exact ((continuousOn_const.add ((continuousOn_const.mul (hzK k)).mul
        ((hu k .S).sub (hu k .K)))).add
        ((continuousOn_const.mul (hzI k)).mul ((hu k .S).sub (hu k .I))))
    · exact continuousOn_const.add ((continuousOn_const.mul (hzI k)).mul ((hu k .K).sub (hu k .I)))
    · exact continuousOn_const.mul ((hlamI.add continuousOn_const).add
        ((continuousOn_const.mul (hzK k)).mul ((hu k .I).sub (hu k .K))))
    · exact continuousOn_const
  exact continuous_max.comp_continuousOn
    (continuousOn_const.prodMk (continuous_min.comp_continuousOn (continuousOn_const.prodMk hunc)))

end BlockGraphonGame

/-- Finite-dimensional backward Hamilton-Jacobi-Bellman ODE for population group `k : Fin K` on
`[0, B.horizon]` under aggregate curves `zK`, `zI` and feedback rate `ctrl`. -/
def IsBlockHJBSolution {K : ℕ} (B : BlockGraphonGame K) (k : Fin K) (zK zI : ℝ → ℝ)
    (ctrl : ℝ → SKIRState → ℝ) (uk : ℝ → SKIRState → ℝ) : Prop :=
  (∀ e, ContinuousOn (fun t ↦ uk t e) (Icc 0 B.horizon)) ∧
  (∀ e, uk B.horizon e = terminalCost (B.terminalPenalty k) e) ∧
  (∀ t ∈ Ioo 0 B.horizon, ∀ e,
    HasDerivAt (fun s ↦ uk s e) (-B.blockHamiltonian k t (zK t) (zI t) (uk t) e (ctrl t e)) t)

/-- Coupled finite-dimensional `K`-group forward-backward KFP-HJB solution `(u, p)` witnessed by
continuous group aggregate flows `(zK, zI)`. -/
def IsBlockFBODESolutionWith {K : ℕ} (B : BlockGraphonGame K)
    (u p : Fin K → ℝ → SKIRState → ℝ) (zK zI : Fin K → ℝ → ℝ) : Prop :=
  let φ := B.blockClampedRate u zK zI
  (∀ k, ContinuousOn (zK k) (Icc 0 B.horizon)) ∧ (∀ k, ContinuousOn (zI k) (Icc 0 B.horizon)) ∧
  (∀ k, ∀ t ∈ Icc 0 B.horizon, zK k t = B.blockAggregateK φ p t k) ∧
  (∀ k, ∀ t ∈ Icc 0 B.horizon, zI k t = B.blockAggregateI φ p t k) ∧
  (∀ k, ∀ t ∈ Icc 0 B.horizon, IsStateDist (p k t)) ∧
  (∀ k, IsBlockTrajectory B k (zK k) (zI k) (φ k) (p k)) ∧
  (∀ k, IsBlockHJBSolution B k (zK k) (zI k) (φ k) (u k))

/-- Coupled finite-dimensional `K`-group forward-backward KFP-HJB solution `(u, p)`. -/
def IsBlockFBODESolution {K : ℕ} (B : BlockGraphonGame K)
    (u p : Fin K → ℝ → SKIRState → ℝ) : Prop :=
  ∃ zK zI, IsBlockFBODESolutionWith B u p zK zI

/-- One continuous-time Picard-type KFP-HJB iteration step for a piecewise-constant graphon game,
taking iterate `(u_in, p_in)` to `(u_out, p_out)` via block aggregates `(zK_step, zI_step)` and
optimal feedback communication rate `φ_step`. -/
def IsAlgo1Step {K : ℕ} (B : BlockGraphonGame K) (u_in p_in : Fin K → ℝ → SKIRState → ℝ)
    (zK_step zI_step : Fin K → ℝ → ℝ) (φ_step u_out p_out : Fin K → ℝ → SKIRState → ℝ) : Prop :=
  (∀ k, ContinuousOn (zK_step k) (Icc 0 B.horizon)) ∧
  (∀ k, ContinuousOn (zI_step k) (Icc 0 B.horizon)) ∧
  (∀ k, ∀ t ∈ Icc 0 B.horizon, zK_step k t = B.blockAggregateK φ_step p_in t k) ∧
  (∀ k, ∀ t ∈ Icc 0 B.horizon, zI_step k t = B.blockAggregateI φ_step p_in t k) ∧
  φ_step = B.blockClampedRate u_in zK_step zI_step ∧
  (∀ k, ∀ t ∈ Icc 0 B.horizon, IsStateDist (p_out k t)) ∧
  (∀ k, IsBlockTrajectory B k (zK_step k) (zI_step k) (φ_step k) (p_out k)) ∧
  (∀ k, IsBlockHJBSolution B k (zK_step k) (zI_step k) (φ_step k) (u_out k))

/-- Exact equivalence between stationary fixed points of the KFP-HJB iteration step `IsAlgo1Step`
and solutions of the finite-dimensional `K`-group FBODE system `IsBlockFBODESolution`. -/
theorem isBlockFBODESolution_iff_fixedPoint_algo1 {K : ℕ} (B : BlockGraphonGame K)
    (u p : Fin K → ℝ → SKIRState → ℝ) :
    IsBlockFBODESolution B u p ↔
      ∃ zK_step zI_step φ_step, IsAlgo1Step B u p zK_step zI_step φ_step u p := by
  constructor
  · rintro ⟨zK, zI, hzK_cont, hzI_cont, hzK_eq, hzI_eq, hdist, hKFP, hHJB⟩
    exact ⟨zK, zI, B.blockClampedRate u zK zI,
      hzK_cont, hzI_cont, hzK_eq, hzI_eq, rfl, hdist, hKFP, hHJB⟩
  · rintro ⟨zK, zI, _, hzK_cont, hzI_cont, hzK_eq, hzI_eq, rfl, hdist, hKFP, hHJB⟩
    exact ⟨zK, zI, hzK_cont, hzI_cont, hzK_eq, hzI_eq, hdist, hKFP, hHJB⟩

/-- Any witnessed `K`-block FBODE solution `(u, p, zK, zI)` induces finite-dimensional block
consistency `IsBlockConsistent B (B.blockClampedRate u zK zI) p`, hence lifts to a
population-consistent continuum profile on `B.toGraphonRumorGame`. -/
theorem IsBlockFBODESolutionWith.isBlockConsistent {K : ℕ} {B : BlockGraphonGame K}
    (hA : 0 ≤ B.controlBound) (hlamI : ContinuousOn B.lamI (Icc 0 B.horizon))
    {u p : Fin K → ℝ → SKIRState → ℝ} {zK zI : Fin K → ℝ → ℝ}
    (hsol : IsBlockFBODESolutionWith B u p zK zI) :
    IsBlockConsistent B (B.blockClampedRate u zK zI) p := by
  rcases hsol with ⟨hzK_cont, hzI_cont, hzK_eq, hzI_eq, hdist, hKFP, hHJB⟩
  let φ := B.blockClampedRate u zK zI
  have hctrl : ∀ k, IsAdmissibleControl B.toGraphonRumorGame (φ k) := fun k ↦
    ⟨fun e ↦ B.continuousOn_blockClampedRate hlamI (fun l e' ↦ (hHJB l).1 e') hzK_cont hzI_cont k e,
      fun t _ e ↦ B.blockClampedRate_mem_Icc hA u zK zI k t e⟩
  refine ⟨hctrl, hdist, fun k ↦ ?_⟩
  rcases hKFP k with ⟨hp_cont, hp_0, hp_deriv⟩
  refine ⟨hp_cont, hp_0, fun t ht e ↦ ?_⟩
  have htIcc : t ∈ Icc 0 B.horizon := Ioo_subset_Icc_self ht
  dsimp only; rw [← hzK_eq k t htIcc, ← hzI_eq k t htIcc]; exact hp_deriv t ht e

/-- Uniform supremum residual `sup_{k, t ∈ [0, T], e} |f₁ k t e - f₂ k t e|` over `Fin K × [0, T] ×
SKIRState`. -/
def blockSupResidual {K : ℕ} (T : ℝ) (f₁ f₂ : Fin K → ℝ → SKIRState → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ k : Fin K, ∃ t ∈ Icc 0 T, ∃ e : SKIRState, r = |f₁ k t e - f₂ k t e|}

/-- Defining equality for `blockSupResidual`. -/
theorem blockSupResidual_def {K : ℕ} (T : ℝ) (f₁ f₂ : Fin K → ℝ → SKIRState → ℝ) :
    blockSupResidual T f₁ f₂ =
      sSup {r : ℝ | ∃ k : Fin K, ∃ t ∈ Icc 0 T, ∃ e : SKIRState, r = |f₁ k t e - f₂ k t e|} := rfl

private theorem blockSupResidual_nonempty {K : ℕ} [NeZero K] {T : ℝ} (hT : 0 ≤ T)
    (f₁ f₂ : Fin K → ℝ → SKIRState → ℝ) :
    {r : ℝ | ∃ k : Fin K, ∃ t ∈ Icc 0 T, ∃ e : SKIRState, r = |f₁ k t e - f₂ k t e|}.Nonempty :=
  ⟨|f₁ 0 0 .S - f₂ 0 0 .S|, 0, 0, ⟨le_rfl, hT⟩, .S, rfl⟩

private theorem blockSupResidual_bddAbove {K : ℕ} {T : ℝ} {f₁ f₂ : Fin K → ℝ → SKIRState → ℝ}
    (hf₁ : ∀ k e, ContinuousOn (fun t ↦ f₁ k t e) (Icc 0 T))
    (hf₂ : ∀ k e, ContinuousOn (fun t ↦ f₂ k t e) (Icc 0 T)) :
    BddAbove {r : ℝ | ∃ k : Fin K, ∃ t ∈ Icc 0 T, ∃ e : SKIRState, r = |f₁ k t e - f₂ k t e|} := by
  have hbound (p : Fin K × SKIRState) : ∃ C : ℝ, ∀ t ∈ Icc 0 T,
      |f₁ p.1 t p.2 - f₂ p.1 t p.2| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      ((hf₁ p.1 p.2).sub (hf₂ p.1 p.2))
    exact ⟨C, fun t ht ↦ by simpa [Real.norm_eq_abs] using hC t ht⟩
  choose C hC using hbound
  refine ⟨∑ p : Fin K × SKIRState, max (C p) 0, ?_⟩
  rintro r ⟨k, t, ht, e, rfl⟩
  exact ((hC (k, e) t ht).trans (le_max_left _ _)).trans
    (Finset.single_le_sum (fun p _ ↦ le_max_right _ _) (Finset.mem_univ (k, e)))

/-- Under time continuity on `[0, T]` with `0 ≤ T`, `blockSupResidual T f₁ f₂ ≤ ε` holds if and
only if `|f₁ k t e - f₂ k t e| ≤ ε` for every `(k, t, e)` with `t ∈ [0, T]`. -/
theorem blockSupResidual_le_iff {K : ℕ} [NeZero K] {T ε : ℝ} (hT : 0 ≤ T)
    {f₁ f₂ : Fin K → ℝ → SKIRState → ℝ}
    (hf₁ : ∀ k e, ContinuousOn (fun t ↦ f₁ k t e) (Icc 0 T))
    (hf₂ : ∀ k e, ContinuousOn (fun t ↦ f₂ k t e) (Icc 0 T)) :
    blockSupResidual T f₁ f₂ ≤ ε ↔
      ∀ k : Fin K, ∀ t ∈ Icc 0 T, ∀ e : SKIRState, |f₁ k t e - f₂ k t e| ≤ ε := by
  rw [blockSupResidual, csSup_le_iff (blockSupResidual_bddAbove hf₁ hf₂)
    (blockSupResidual_nonempty hT f₁ f₂)]
  constructor
  · intro h k t ht e; exact h |f₁ k t e - f₂ k t e| ⟨k, t, ht, e, rfl⟩
  · rintro h _ ⟨k, t, ht, e, rfl⟩; exact h k t ht e

/-- Stopping predicate for the fixed-point iteration at tolerance `ε`: both value-function and
distribution residuals between consecutive iterates are at most `ε`. -/
def algo1Terminates {K : ℕ} (T ε : ℝ)
    (u_prev u_curr p_prev p_curr : Fin K → ℝ → SKIRState → ℝ) : Prop :=
  blockSupResidual T u_curr u_prev ≤ ε ∧ blockSupResidual T p_curr p_prev ≤ ε

/-- Defining equality for `algo1Terminates`. -/
theorem algo1Terminates_def {K : ℕ} (T ε : ℝ)
    (u_prev u_curr p_prev p_curr : Fin K → ℝ → SKIRState → ℝ) :
    algo1Terminates T ε u_prev u_curr p_prev p_curr =
      (blockSupResidual T u_curr u_prev ≤ ε ∧ blockSupResidual T p_curr p_prev ≤ ε) := rfl

/-- Zero-tolerance termination (`ε = 0`) for continuous iterates is equivalent to exact pointwise
stationarity of both `u` and `p` across `Fin K × [0, T] × SKIRState`. -/
theorem algo1Terminates_zero_iff {K : ℕ} [NeZero K] {T : ℝ} (hT : 0 ≤ T)
    {u_prev u_curr p_prev p_curr : Fin K → ℝ → SKIRState → ℝ}
    (hu_prev : ∀ k e, ContinuousOn (fun t ↦ u_prev k t e) (Icc 0 T))
    (hu_curr : ∀ k e, ContinuousOn (fun t ↦ u_curr k t e) (Icc 0 T))
    (hp_prev : ∀ k e, ContinuousOn (fun t ↦ p_prev k t e) (Icc 0 T))
    (hp_curr : ∀ k e, ContinuousOn (fun t ↦ p_curr k t e) (Icc 0 T)) :
    algo1Terminates T 0 u_prev u_curr p_prev p_curr ↔
      (∀ k, ∀ t ∈ Icc 0 T, ∀ e, u_curr k t e = u_prev k t e) ∧
        (∀ k, ∀ t ∈ Icc 0 T, ∀ e, p_curr k t e = p_prev k t e) := by
  rw [algo1Terminates, blockSupResidual_le_iff hT hu_curr hu_prev,
    blockSupResidual_le_iff hT hp_curr hp_prev]
  simp only [abs_nonpos_iff, sub_eq_zero]

/-! ## Four-Age-Group Policy Comparison Model -/

/-- Real entries of the four-group age-interaction weight matrix (`18-29`, `30-49`, `50-64`,
`65+`). -/
def exp1GraphonVal : Fin 4 → Fin 4 → ℝ :=
  ![![1, 0.9, 0.8, 0.7], ![0.9, 0.9, 0.8, 0.8], ![0.8, 0.8, 0.9, 0.8], ![0.7, 0.8, 0.8, 0.8]]

private theorem exp1GraphonVal_mem (i j : Fin 4) : exp1GraphonVal i j ∈ Icc (0 : ℝ) 1 := by
  fin_cases i <;> fin_cases j <;> simp [exp1GraphonVal] <;> norm_num

/-- Four-group symmetric `[0, 1]`-valued age-interaction graphon matrix (`18-29`, `30-49`,
`50-64`, `65+`). -/
def exp1GraphonMatrix (i j : Fin 4) : Icc (0 : ℝ) 1 :=
  ⟨exp1GraphonVal i j, by exact exp1GraphonVal_mem i j⟩

/-- Symmetry of the four-age-group interaction matrix `exp1GraphonMatrix`. -/
theorem exp1GraphonMatrix_symm (i j : Fin 4) : exp1GraphonMatrix i j = exp1GraphonMatrix j i := by
  apply Subtype.ext; fin_cases i <;> fin_cases j <;> simp [exp1GraphonMatrix, exp1GraphonVal]

/-- Shared initial compartment distribution `(0.95, 0.02, 0.03, 0)` across the four age groups. -/
def exp1InitDist (_ : Fin 4) (e : SKIRState) : ℝ :=
  match e with | .S => 0.95 | .K => 0.02 | .I => 0.03 | .R => 0

/-- Every block of `exp1InitDist` lies in the probability simplex `IsStateDist`. -/
theorem isStateDist_exp1InitDist (k : Fin 4) : IsStateDist (exp1InitDist k) := by
  rw [isStateDist_iff]
  refine ⟨fun e ↦ by cases e <;> dsimp [exp1InitDist] <;> norm_num, ?_⟩
  rw [SKIRState.sum_eq]; norm_num [exp1InitDist]

/-- Four-age-group piecewise-constant graphon rumor game parameterized by horizon, control bound,
constant regulator coefficients `(lamKVal, lamIVal)`, and interval length weights `weights`. -/
def exp1BlockGame (horizon controlBound lamKVal lamIVal : ℝ)
    (weights : Fin 4 → ℝ) : BlockGraphonGame 4 :=
  BlockGraphonGame.ofIntervals horizon controlBound weights exp1GraphonMatrix exp1GraphonMatrix_symm
    ![0.4, 0.3, 0.3, 0.3] ![0.5, 0.42, 0.32, 0.2] ![0.75, 0.62, 0.48, 0.3]
    ![0.1, 0.05, 0.05, 0.15] ![0.1, 0.05, 0.05, 0.15]
    (fun _ ↦ lamKVal) (fun _ ↦ lamIVal) (fun _ ↦ 0) exp1InitDist

/-- Equal-length four-quarter interval weights `(1/4, 1/4, 1/4, 1/4)` on `I = [0, 1]`. -/
def equalFourWeights : Fin 4 → ℝ := fun _ ↦ 1 / 4

/-- Nonnegativity of `equalFourWeights`. -/
theorem equalFourWeights_nonneg (k : Fin 4) : 0 ≤ equalFourWeights k := by
  norm_num [equalFourWeights]

/-- The four equal interval weights sum to `1`. -/
@[simp, grind =] theorem sum_equalFourWeights : ∑ k : Fin 4, equalFourWeights k = 1 := by
  norm_num [Fin.sum_univ_four, equalFourWeights]

/-- Benchmark regulator model (`λ_K = 1.0`, `λ_I = 0.25`) on four equal age blocks. -/
def exp1Policy0Game (horizon controlBound : ℝ) : BlockGraphonGame 4 :=
  exp1BlockGame horizon controlBound 1.0 0.25 equalFourWeights

/-- Horizon of `exp1Policy0Game`. -/
@[simp, grind =] theorem exp1Policy0Game_horizon (horizon controlBound : ℝ) :
    (exp1Policy0Game horizon controlBound).horizon = horizon := rfl

/-- Control bound of `exp1Policy0Game`. -/
@[simp, grind =] theorem exp1Policy0Game_controlBound (horizon controlBound : ℝ) :
    (exp1Policy0Game horizon controlBound).controlBound = controlBound := rfl

/-- Stronger truth-reward regulator model (`λ_K = 1.5`, `λ_I = 0.25`) on four equal age blocks. -/
def exp1Policy1Game (horizon controlBound : ℝ) : BlockGraphonGame 4 :=
  exp1BlockGame horizon controlBound 1.5 0.25 equalFourWeights

/-- Stronger rumor-penalty regulator model (`λ_K = 1.0`, `λ_I = 0.20`) on four equal age blocks. -/
def exp1Policy2Game (horizon controlBound : ℝ) : BlockGraphonGame 4 :=
  exp1BlockGame horizon controlBound 1.0 0.20 equalFourWeights

/-- Every age block in `exp1Policy0Game` has exact Lebesgue mass `1 / 4`. -/
@[simp, grind =] theorem exp1Policy0Game_blockMass (horizon controlBound : ℝ) (k : Fin 4) :
    (exp1Policy0Game horizon controlBound).blockMass k = 1 / 4 :=
  BlockGraphonGame.blockMass_intervalBlockOf _ rfl equalFourWeights_nonneg sum_equalFourWeights k

/-- The continuum graphon induced by `exp1Policy0Game` is genuinely non-constant (`w(0, 0) = 1 ≠
0.7 = w(0, 1)`). -/
theorem exp1Policy0Game_toGraphon_nonconst (horizon controlBound : ℝ) :
    (exp1Policy0Game horizon controlBound).toGraphon 0 0 ≠
      (exp1Policy0Game horizon controlBound).toGraphon 0 1 := by
  have hb0 : intervalBlockOf equalFourWeights 0 = 0 := by
    rw [intervalBlockOf_eq_iff]; refine ⟨by simp, fun j hj ↦ ?_⟩
    fin_cases j <;> first
      | exact absurd rfl (ne_of_gt hj)
      | norm_num [cumWeight, Fin.sum_univ_four, equalFourWeights]
  have hb1 : intervalBlockOf equalFourWeights 1 = 3 := by
    rw [intervalBlockOf_eq_iff]
    refine ⟨by norm_num [cumWeight, Fin.sum_univ_four, equalFourWeights], fun j hj ↦ ?_⟩
    have := j.isLt; have : (3 : ℕ) < (j : ℕ) := Fin.lt_def.mp hj; omega
  simp only [BlockGraphonGame.toGraphon_apply, exp1Policy0Game, exp1BlockGame,
    BlockGraphonGame.ofIntervals, hb0, hb1, exp1GraphonMatrix, exp1GraphonVal]; norm_num

private theorem exp1BlockGame_hasStandingBoundsII {horizon controlBound lamKVal lamIVal : ℝ}
    {lamKBar lamIBar : ℝ} (hT : 0 < horizon) (hA : 0 ≤ controlBound) (hlamKB : 0 < lamKBar)
    (hlamIB : 0 < lamIBar) (hlamK_le : |lamKVal| ≤ lamKBar) (hlamI_le : |lamIVal| ≤ lamIBar)
    (weights : Fin 4 → ℝ) : HasStandingBoundsII
      (exp1BlockGame horizon controlBound lamKVal lamIVal weights).toGraphonRumorGame
      0 lamKBar lamIBar 1 (3 / 4) (3 / 20) := by
  refine BlockGraphonGame.hasStandingBoundsII _ hT hA continuousOn_const continuousOn_const
    (fun k ↦ ?_) isStateDist_exp1InitDist le_rfl hlamKB hlamIB zero_lt_one (by norm_num)
    (by norm_num) (fun t _ t' _ ↦ by simp [exp1BlockGame, BlockGraphonGame.ofIntervals])
    (fun t _ ↦ ⟨hlamK_le, hlamI_le⟩)
    (fun k ↦ by norm_num [exp1BlockGame, BlockGraphonGame.ofIntervals]) (fun k ↦ ?_) (fun k ↦ ?_)
  all_goals (fin_cases k <;> simp [exp1BlockGame, BlockGraphonGame.ofIntervals] <;> norm_num)

/-- `exp1Policy0Game` satisfies `HasStandingBoundsII` for `0 < horizon` and `0 ≤ controlBound`. -/
theorem exp1Policy0Game_hasStandingBoundsII {horizon controlBound : ℝ}
    (hT : 0 < horizon) (hA : 0 ≤ controlBound) :
    HasStandingBoundsII (exp1Policy0Game horizon controlBound).toGraphonRumorGame
      0 1 (1 / 4) 1 (3 / 4) (3 / 20) :=
  exp1BlockGame_hasStandingBoundsII hT hA zero_lt_one (by norm_num) (by norm_num) (by norm_num) _

/-- `exp1Policy1Game` satisfies `HasStandingBoundsII` for `0 < horizon` and `0 ≤ controlBound`. -/
theorem exp1Policy1Game_hasStandingBoundsII {horizon controlBound : ℝ}
    (hT : 0 < horizon) (hA : 0 ≤ controlBound) :
    HasStandingBoundsII (exp1Policy1Game horizon controlBound).toGraphonRumorGame
      0 (3 / 2) (1 / 4) 1 (3 / 4) (3 / 20) :=
  exp1BlockGame_hasStandingBoundsII hT hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) _

/-- `exp1Policy2Game` satisfies `HasStandingBoundsII` for `0 < horizon` and `0 ≤ controlBound`. -/
theorem exp1Policy2Game_hasStandingBoundsII {horizon controlBound : ℝ}
    (hT : 0 < horizon) (hA : 0 ≤ controlBound) :
    HasStandingBoundsII (exp1Policy2Game horizon controlBound).toGraphonRumorGame
      0 1 (1 / 5) 1 (3 / 4) (3 / 20) :=
  exp1BlockGame_hasStandingBoundsII hT hA zero_lt_one (by norm_num) (by norm_num) (by norm_num) _

/-- At `horizon = 1 / 10` and `controlBound = 2`, `(exp1Policy0Game (1 / 10) 2).toGraphonRumorGame`
satisfies `HasStandingBoundsII`, has a non-constant graphon, and satisfies the small-horizon
contraction inequality `T * βBar * runningCostBound lamKBar lamIBar Abar < 1`. -/
theorem exp1Policy0Game_contraction_cond :
    let G := (exp1Policy0Game (1 / 10) 2).toGraphonRumorGame
    HasStandingBoundsII G 0 1 (1 / 4) 1 (3 / 4) (3 / 20) ∧ G.graphon 0 0 ≠ G.graphon 0 1 ∧
      G.horizon * (3 / 4) * runningCostBound 1 (1 / 4) G.controlBound < 1 := by
  refine ⟨exp1Policy0Game_hasStandingBoundsII (by norm_num) (by norm_num),
    exp1Policy0Game_toGraphon_nonconst (1 / 10) 2, ?_⟩
  rw [BlockGraphonGame.toGraphonRumorGame_horizon, BlockGraphonGame.toGraphonRumorGame_controlBound,
    runningCostBound_def]
  norm_num [exp1Policy0Game, exp1BlockGame, BlockGraphonGame.ofIntervals]

/-! ## Four-Platform Social-Media Model and Resusceptibility Extension -/

/-- Real entries of the four-platform interaction weight matrix (`Instagram`, `Facebook`, `Tiktok`,
`Twitter`). -/
def exp2GraphonVal : Fin 4 → Fin 4 → ℝ :=
  ![![0.5, 0.9, 0.5, 0.6], ![0.9, 1, 0.85, 0.55], ![0.5, 0.85, 0.5, 0.4], ![0.6, 0.55, 0.4, 0.3]]

private theorem exp2GraphonVal_mem (i j : Fin 4) : exp2GraphonVal i j ∈ Icc (0 : ℝ) 1 := by
  fin_cases i <;> fin_cases j <;> simp [exp2GraphonVal] <;> norm_num

/-- Four-platform symmetric `[0, 1]`-valued cross-platform interaction graphon matrix. -/
def exp2GraphonMatrix (i j : Fin 4) : Icc (0 : ℝ) 1 :=
  ⟨exp2GraphonVal i j, by exact exp2GraphonVal_mem i j⟩

/-- Symmetry of the four-platform interaction matrix `exp2GraphonMatrix`. -/
theorem exp2GraphonMatrix_symm (i j : Fin 4) : exp2GraphonMatrix i j = exp2GraphonMatrix j i := by
  apply Subtype.ext; fin_cases i <;> fin_cases j <;> simp [exp2GraphonMatrix, exp2GraphonVal]

/-- Platform `1` (`Facebook`) strictly dominates every other platform in total graphon degree. -/
theorem exp2Facebook_rowSum_gt {k : Fin 4} (hk : k ≠ 1) :
    ∑ j : Fin 4, (exp2GraphonMatrix k j : ℝ) < ∑ j : Fin 4, (exp2GraphonMatrix 1 j : ℝ) := by
  fin_cases k <;> first
    | exact absurd rfl hk
    | norm_num [Fin.sum_univ_four, exp2GraphonMatrix, exp2GraphonVal]

/-- Four-platform piecewise-constant social-media rumor-propagation game. -/
def exp2PlatformGame (horizon controlBound lamKVal lamIVal : ℝ) (weights : Fin 4 → ℝ)
    (initScheme : Fin 4 → SKIRState → ℝ) : BlockGraphonGame 4 :=
  BlockGraphonGame.ofIntervals horizon controlBound weights exp2GraphonMatrix exp2GraphonMatrix_symm
    ![0.4, 0.4, 0.4, 0.4] ![0.35, 0.5, 0.25, 0.2] ![0.5, 0.75, 0.35, 0.3]
    ![0.1, 0.1, 0.1, 0.1] ![0.1, 0.1, 0.1, 0.1]
    (fun _ ↦ lamKVal) (fun _ ↦ lamIVal) (fun _ ↦ 0) initScheme

/-- Dispersed initial seeding scheme spreading `(rK, rI)` uniformly across all four platforms. -/
def exp2DispersedInit (rK rI : ℝ) (_ : Fin 4) (e : SKIRState) : ℝ :=
  match e with | .S => 1 - (rK + rI) / 4 | .K => rK / 4 | .I => rI / 4 | .R => 0

/-- Concentrated initial seeding scheme placing `(rK, rI)` on a single target platform. -/
def exp2ConcentratedInit (target : Fin 4) (rK rI : ℝ) (k : Fin 4) (e : SKIRState) : ℝ :=
  if k = target then match e with | .S => 1 - (rK + rI) | .K => rK | .I => rI | .R => 0
  else match e with | .S => 1 | .K => 0 | .I => 0 | .R => 0

/-- Validity of `exp2DispersedInit` in `IsStateDist` when `0 ≤ rK`, `0 ≤ rI`, and `rK + rI ≤ 4`. -/
theorem isStateDist_exp2DispersedInit {rK rI : ℝ} (hrK : 0 ≤ rK) (hrI : 0 ≤ rI)
    (hsum : rK + rI ≤ 4) (k : Fin 4) : IsStateDist (exp2DispersedInit rK rI k) := by
  rw [isStateDist_iff]
  refine ⟨fun e ↦ by cases e <;> dsimp [exp2DispersedInit] <;> linarith, ?_⟩
  rw [SKIRState.sum_eq]; dsimp [exp2DispersedInit]; ring

/-- Validity of `exp2ConcentratedInit` in `IsStateDist` when `0 ≤ rK, rI` and `rK + rI ≤ 1`. -/
theorem isStateDist_exp2ConcentratedInit (target : Fin 4) {rK rI : ℝ} (hrK : 0 ≤ rK)
    (hrI : 0 ≤ rI) (hsum : rK + rI ≤ 1) (k : Fin 4) :
    IsStateDist (exp2ConcentratedInit target rK rI k) := by
  rw [isStateDist_iff]
  by_cases hk : k = target
  · subst hk; refine ⟨fun e ↦ by cases e <;> simp [exp2ConcentratedInit] <;> linarith, ?_⟩
    rw [SKIRState.sum_eq]; simp [exp2ConcentratedInit]; ring
  · refine ⟨fun e ↦ by cases e <;> simp [exp2ConcentratedInit, hk], ?_⟩
    rw [SKIRState.sum_eq]; simp [exp2ConcentratedInit, hk]

/-- Extended SKIRRS Markov transition rate matrix entry `Q_γ(e₁, e₂)` with resusceptibility rate
`γ` from compartment `R` back to `S`. -/
def transitionRateWithResuscept (βS βK βI μK μI γ α zK zI : ℝ) (e₁ e₂ : SKIRState) : ℝ :=
  match e₁, e₂ with
  | .S, e₂ => transitionRate βS βK βI μK μI α zK zI .S e₂
  | .K, e₂ => transitionRate βS βK βI μK μI α zK zI .K e₂
  | .I, e₂ => transitionRate βS βK βI μK μI α zK zI .I e₂
  | .R, .S => γ | .R, .K => 0 | .R, .I => 0 | .R, .R => -γ

/-- Defining equality for `transitionRateWithResuscept`. -/
theorem transitionRateWithResuscept_def (βS βK βI μK μI γ α zK zI : ℝ) (e₁ e₂ : SKIRState) :
    transitionRateWithResuscept βS βK βI μK μI γ α zK zI e₁ e₂ =
      match e₁, e₂ with
      | .S, e₂ => transitionRate βS βK βI μK μI α zK zI .S e₂
      | .K, e₂ => transitionRate βS βK βI μK μI α zK zI .K e₂
      | .I, e₂ => transitionRate βS βK βI μK μI α zK zI .I e₂
      | .R, .S => γ | .R, .K => 0 | .R, .I => 0 | .R, .R => -γ := rfl

/-- Transition rate from `R` to `S` under resusceptibility rate `γ`. -/
@[simp, grind =] theorem transitionRateWithResuscept_R_S (βS βK βI μK μI γ α zK zI : ℝ) :
    transitionRateWithResuscept βS βK βI μK μI γ α zK zI .R .S = γ := rfl

/-- Transition rate from `R` to `R` under resusceptibility rate `γ`. -/
@[simp, grind =] theorem transitionRateWithResuscept_R_R (βS βK βI μK μI γ α zK zI : ℝ) :
    transitionRateWithResuscept βS βK βI μK μI γ α zK zI .R .R = -γ := rfl

/-- Setting `γ = 0` recovers the baseline absorbing-`R` transition generator `transitionRate`. -/
@[simp, grind =] theorem transitionRateWithResuscept_zero (βS βK βI μK μI α zK zI : ℝ) :
    transitionRateWithResuscept βS βK βI μK μI 0 α zK zI =
      transitionRate βS βK βI μK μI α zK zI := by
  ext e₁ e₂; cases e₁ <;> cases e₂ <;> simp [transitionRateWithResuscept]

/-- Every row of `transitionRateWithResuscept` sums to zero for any `γ : ℝ`. -/
theorem sum_transitionRateWithResuscept_eq_zero (βS βK βI μK μI γ α zK zI : ℝ) (e₁ : SKIRState) :
    ∑ e₂ : SKIRState, transitionRateWithResuscept βS βK βI μK μI γ α zK zI e₁ e₂ = 0 := by
  cases e₁ <;> first
    | exact sum_transitionRate_eq_zero βS βK βI μK μI α zK zI _
    | (rw [SKIRState.sum_eq]; simp [transitionRateWithResuscept])

/-- Off-diagonal nonnegativity of `transitionRateWithResuscept` for nonnegative parameters. -/
theorem transitionRateWithResuscept_nonneg_of_ne {βS βK βI μK μI γ α zK zI : ℝ}
    (hβS : 0 ≤ βS) (hβK : 0 ≤ βK) (hβI : 0 ≤ βI) (hμK : 0 ≤ μK) (hμI : 0 ≤ μI)
    (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hzK : 0 ≤ zK) (hzI : 0 ≤ zI) {e₁ e₂ : SKIRState} (hne : e₁ ≠ e₂) :
    0 ≤ transitionRateWithResuscept βS βK βI μK μI γ α zK zI e₁ e₂ := by
  cases e₁ <;> first
    | exact transitionRate_nonneg_of_ne hβS hβK hβI hμK hμI hα hzK hzI hne
    | (cases e₂ <;> first | exact hγ | exact le_rfl | exact absurd rfl hne)

/-- Forward Kolmogorov drift operator associated with `transitionRateWithResuscept`. -/
def kolmogorovDriftWithResuscept (βS βK βI μK μI γ : ℝ) (α : SKIRState → ℝ) (zK zI : ℝ)
    (p : SKIRState → ℝ) (e : SKIRState) : ℝ :=
  ∑ e' : SKIRState, p e' * transitionRateWithResuscept βS βK βI μK μI γ (α e') zK zI e' e

/-- Mass conservation of `kolmogorovDriftWithResuscept` across `SKIRState`. -/
theorem sum_kolmogorovDriftWithResuscept_eq_zero (βS βK βI μK μI γ : ℝ) (α : SKIRState → ℝ)
    (zK zI : ℝ) (p : SKIRState → ℝ) :
    ∑ e : SKIRState, kolmogorovDriftWithResuscept βS βK βI μK μI γ α zK zI p e = 0 := by
  simp only [kolmogorovDriftWithResuscept]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun e' _ ↦ by
    rw [← Finset.mul_sum, sum_transitionRateWithResuscept_eq_zero, mul_zero]

/-- Inward-pointing boundary property of `kolmogorovDriftWithResuscept` for `0 ≤ γ`. -/
theorem kolmogorovDriftWithResuscept_nonneg_of_eq_zero {βS βK βI μK μI γ : ℝ}
    (hβS : 0 ≤ βS) (hβK : 0 ≤ βK) (hβI : 0 ≤ βI) (hμK : 0 ≤ μK) (hμI : 0 ≤ μI) (hγ : 0 ≤ γ)
    {α : SKIRState → ℝ} (hα : ∀ e', 0 ≤ α e') {zK zI : ℝ} (hzK : 0 ≤ zK) (hzI : 0 ≤ zI)
    {p : SKIRState → ℝ} (hp : ∀ e', 0 ≤ p e') {e : SKIRState} (hpe : p e = 0) :
    0 ≤ kolmogorovDriftWithResuscept βS βK βI μK μI γ α zK zI p e := by
  refine Finset.sum_nonneg fun e' _ ↦ ?_
  by_cases he : e' = e
  · subst he; rw [hpe, zero_mul]
  · exact mul_nonneg (hp e')
      (transitionRateWithResuscept_nonneg_of_ne hβS hβK hβI hμK hμI hγ (hα e') hzK hzI he)

/-- Resusceptibility rate `γ = 0.1` from `R` back to `S` used in the social-platform experiment. -/
def exp2ResusceptRate : ℝ := 0.1

/-- Nonnegativity of `exp2ResusceptRate`. -/
theorem exp2ResusceptRate_nonneg : 0 ≤ exp2ResusceptRate := by norm_num [exp2ResusceptRate]

end Papers.arxiv_2503_09107
