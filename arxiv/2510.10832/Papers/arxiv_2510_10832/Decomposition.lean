module
/- Source paper attribution (adapted work):
   Original paper copyright (c) 2025 Baptiste Rabecq, Thomas Lee, Andy Sun.
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Rabecq, Thomas Lee, Andy Sun,
   "Dynamic Line Ratings in AC Optimal Power Flow: Transient Temperature, Decomposition, and
   Large-scale Evaluation", arXiv:2510.10832, https://arxiv.org/abs/2510.10832. Original work
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10832.ACOPFModel
public import PaperLib.Optimization.AugmentedLagrangian.TwoLevelAdmm.Basic
public import PaperLib.Optimization.AugmentedLagrangian.TwoLevelAdmm.DualBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space-Time Decomposition and Bi-Level ADMM (`arXiv:2510.10832`, Section IV)

Formalization of Section IV (`IEEE_decomposition.tex`) of Rabecq, Lee, and Sun
(`arXiv:2510.10832`):
1. Consensus split `(10)–(11)` (`ConsensusSplitVars`, `IsConsensusSplitFeasible`,
   `dlrACOPF_iff_consensusSplit`).
2. Vectorized `WithLp 2` / `PiLp 2` Hilbert carriers (`TmpProdSpace`, `RmpProdSpace`,
   `TempSpace`, `HSpace`, `EyRed`, `EySpace`, `ExAuxSpace`, `ExSpace`), selection operators
   `selectA`, `selectB`, `selectBRed`, separable constraint sets (`ACPeriodSetAt`, `ACFeasibleSet`,
   `DevTmpSet`, `DevRmpSet`, `RmpFeasibleSetRed`, `DevFeasibleSet`), and equivalence
   `compactSeparableProblem_iff_dlrACOPF` for `(12)`.
3. Three-block slack relaxation `(13)–(14)` (`IsSlackRelaxationFeasible`, `slackRelaxationObj`,
   `paperAugLag`, `slackRelaxation_u_zero_iff_compact`).
4. Inner and outer bi-level ADMM transitions (`IsInnerAdmmStep`, `IsOuterAdmmProjectedStep`,
   `IsOuterAdmmUnprojectedStep`) plus formal counterexamples
   (`alg_literal_dualInit_not_uStationary`, `alg2_literal_while_guard_inverted`,
   `alg_literal_theta_self_eq_false`) documenting the literal sign, while-guard, and
   penalty-index typos in Algorithms 1 and 2.
-/

public section

noncomputable section

open Filter Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2510_10832

/-! ### 1. Consensus Split Formulation `(10)–(11)` -/

section ConsensusSplit

/-- Consensus-split decision variables (`eq:consensus`, `eq:model_with_slacks`) separating ACOPF
copies `(pG_AC, ι_AC)` from ramping/temperature copies `(pG_Rmp, ι_Tmp, T_Tmp)`. -/
structure ConsensusSplitVars (Bus Gen Line : Type*) (M : ℕ) where
  /-- AC-block copy of generator active power `p^{G,AC}`. -/
  pG_AC : Gen → Fin M → ℝ
  /-- AC-block copy of squared line current `\iota^{AC}`. -/
  ι_AC : Line → Fin M → ℝ
  /-- Generator reactive power `q^G`. -/
  qG : Gen → Fin M → ℝ
  /-- Real part of bus voltage `e`. -/
  e : Bus → Fin M → ℝ
  /-- Imaginary part of bus voltage `f`. -/
  f : Bus → Fin M → ℝ
  /-- Real part of line current `I^{\mathrm{re}}`. -/
  Ire : Line → Fin M → ℝ
  /-- Imaginary part of line current `I^{\mathrm{im}}`. -/
  Iim : Line → Fin M → ℝ
  /-- Ramping-block copy of generator active power `p^{G,\mathrm{Rmp}}`. -/
  pG_Rmp : Gen → Fin M → ℝ
  /-- Temperature-block copy of squared line current `\iota^{\mathrm{Tmp}}`. -/
  ι_Tmp : Line → Fin M → ℝ
  /-- Conductor temperatures `T^{\mathrm{Tmp}}` across `0..M`. -/
  T_Tmp : Line → Fin (M + 1) → ℝ

namespace ConsensusSplitVars

/-- AC-block projection of consensus-split variables as `ACOPFVariables`. -/
def toACVars {Bus Gen Line : Type*} {M : ℕ}
    (z : ConsensusSplitVars Bus Gen Line M) : ACOPFVariables Bus Gen Line M where
  pG := z.pG_AC
  qG := z.qG
  e := z.e
  f := z.f
  T := z.T_Tmp
  ι := z.ι_AC
  Ire := z.Ire
  Iim := z.Iim

/-- Ramping/temperature-block projection of consensus-split variables as `ACOPFVariables`. -/
def toRmpVars {Bus Gen Line : Type*} {M : ℕ}
    (z : ConsensusSplitVars Bus Gen Line M) : ACOPFVariables Bus Gen Line M where
  pG := z.pG_Rmp
  qG := z.qG
  e := z.e
  f := z.f
  T := z.T_Tmp
  ι := z.ι_Tmp
  Ire := z.Ire
  Iim := z.Iim

/-- Canonical embedding of `ACOPFVariables` into `ConsensusSplitVars` with identical copies. -/
def ofACOPFVariables {Bus Gen Line : Type*} {M : ℕ}
    (x : ACOPFVariables Bus Gen Line M) : ConsensusSplitVars Bus Gen Line M where
  pG_AC := x.pG
  ι_AC := x.ι
  qG := x.qG
  e := x.e
  f := x.f
  Ire := x.Ire
  Iim := x.Iim
  pG_Rmp := x.pG
  ι_Tmp := x.ι
  T_Tmp := x.T

@[simp]
theorem toACVars_ofACOPFVariables {Bus Gen Line : Type*} {M : ℕ}
    (x : ACOPFVariables Bus Gen Line M) :
    (ofACOPFVariables x).toACVars = x := by
  cases x; rfl

@[simp]
theorem toRmpVars_ofACOPFVariables {Bus Gen Line : Type*} {M : ℕ}
    (x : ACOPFVariables Bus Gen Line M) :
    (ofACOPFVariables x).toRmpVars = x := by
  cases x; rfl

end ConsensusSplitVars

/-- Consensus constraints `ι^{AC} = ι^{Tmp}` and `p^{G,AC} = p^{G,Rmp}` (`eq:consensus`). -/
def IsConsensusSplitConsensus {Bus Gen Line : Type*} {M : ℕ}
    (z : ConsensusSplitVars Bus Gen Line M) : Prop :=
  z.ι_AC = z.ι_Tmp ∧ z.pG_AC = z.pG_Rmp

theorem isConsensusSplitConsensus_iff {Bus Gen Line : Type*} {M : ℕ}
    (z : ConsensusSplitVars Bus Gen Line M) :
    IsConsensusSplitConsensus z ↔ z.ι_AC = z.ι_Tmp ∧ z.pG_AC = z.pG_Rmp := by rfl

/-- Feasibility for the consensus-split DLR-ACOPF reformulation (`eq:model_with_slacks`). -/
def IsConsensusSplitFeasible {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (z : ConsensusSplitVars Bus Gen Line M) : Prop :=
  (∀ t : Fin M, IsACFeasibleAt net z.toACVars t) ∧
    (∀ l : Line, TransientTempFeasible (net.lineParams l) net.Δ (net.T₀ l) net.Tmax
      (z.ι_Tmp l) (z.T_Tmp l)) ∧
    (∀ g : Gen, RmpFeasible net z.toRmpVars g) ∧
    IsConsensusSplitConsensus z

theorem isConsensusSplitFeasible_iff {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (z : ConsensusSplitVars Bus Gen Line M) :
    IsConsensusSplitFeasible net z ↔
      (∀ t : Fin M, IsACFeasibleAt net z.toACVars t) ∧
        (∀ l : Line, TransientTempFeasible (net.lineParams l) net.Δ (net.T₀ l) net.Tmax
          (z.ι_Tmp l) (z.T_Tmp l)) ∧
        (∀ g : Gen, RmpFeasible net z.toRmpVars g) ∧
        IsConsensusSplitConsensus z := by rfl

/-- Generation cost objective of the consensus-split formulation (`eq:naive_ADMM_obj`). -/
def consensusSplitCost {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Gen]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (z : ConsensusSplitVars Bus Gen Line M) : ℝ :=
  ∑ t : Fin M, ∑ g : Gen, net.C_g g (z.pG_AC g t)

theorem consensusSplitCost_eq_totalGenCost {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Gen]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (z : ConsensusSplitVars Bus Gen Line M) :
    consensusSplitCost net z = totalGenCost net z.toACVars := by
  rw [consensusSplitCost, totalGenCost_apply]
  rfl

private lemma isACFeasibleAt_congr_ac {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x y : ACOPFVariables Bus Gen Line M) (t : Fin M)
    (hpG : ∀ g, x.pG g t = y.pG g t) (hqG : ∀ g, x.qG g t = y.qG g t)
    (he : ∀ i, x.e i t = y.e i t) (hf : ∀ i, x.f i t = y.f i t)
    (hι : ∀ l, x.ι l t = y.ι l t) (hIre : ∀ l, x.Ire l t = y.Ire l t)
    (hIim : ∀ l, x.Iim l t = y.Iim l t) :
    IsACFeasibleAt net x t ↔ IsACFeasibleAt net y t := by
  have hnu : ∀ i, busNu x i t = busNu y i t := fun i ↦ by
    simp only [busNu_apply, he i, hf i]
  have hcos : ∀ b, branchCosPair net x b t = branchCosPair net y b t := fun b ↦ by
    simp only [branchCosPair_apply, he, hf]
  have hsin : ∀ b, branchSinPair net x b t = branchSinPair net y b t := fun b ↦ by
    simp only [branchSinPair_apply, he, hf]
  have hang : ∀ i, busAngle x i t = busAngle y i t := fun i ↦ by
    simp only [busAngle_apply, he i, hf i]
  have hrng : ∀ i, busRealNetGen net x i t = busRealNetGen net y i t := fun i ↦ by
    simp only [busRealNetGen_apply]
    congr 1; exact Finset.sum_congr rfl fun g _ ↦ by simp only [hpG g]
  have hing : ∀ i, busImagNetGen net x i t = busImagNetGen net y i t := fun i ↦ by
    simp only [busImagNetGen_apply]
    congr 1; exact Finset.sum_congr rfl fun g _ ↦ by simp only [hqG g]
  have hrbf : ∀ i, busRealBranchFlow net x i t = busRealBranchFlow net y i t := fun i ↦ by
    simp only [busRealBranchFlow_apply]
    congr 1 <;> exact Finset.sum_congr rfl fun b _ ↦ by simp only [hcos b, hsin b]
  have hibf : ∀ i, busImagBranchFlow net x i t = busImagBranchFlow net y i t := fun i ↦ by
    simp only [busImagBranchFlow_apply]
    congr 1 <;> exact Finset.sum_congr rfl fun b _ ↦ by simp only [hcos b, hsin b]
  simp only [isACFeasibleAt_iff, hrng, hing, hnu, hrbf, hibf, hang, hpG, hqG, he, hf, hι,
    hIre, hIim]

private lemma rmpFeasible_congr_pG {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x y : ACOPFVariables Bus Gen Line M) (g : Gen)
    (hpG : ∀ t : Fin M, x.pG g t = y.pG g t) :
    RmpFeasible net x g ↔ RmpFeasible net y g := by
  simp only [rmpFeasible_iff, hpG]

/-- Every transient feasible `DLR-ACOPF` point embeds into `ConsensusSplitVars` with equal cost. -/
theorem dlrACOPF_to_consensusSplit {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ACOPFVariables Bus Gen Line M)
    (hx : IsDLRACOPFTransientFeasible net x) :
    IsConsensusSplitFeasible net (ConsensusSplitVars.ofACOPFVariables x) ∧
      consensusSplitCost net (ConsensusSplitVars.ofACOPFVariables x) = totalGenCost net x := by
  obtain ⟨hAC, hTmp, hRmp⟩ := (isDLRACOPFTransientFeasible_iff net x).mp hx
  refine ⟨(isConsensusSplitFeasible_iff net _).mpr ⟨hAC, hTmp, hRmp, rfl, rfl⟩, ?_⟩
  rw [consensusSplitCost, totalGenCost_apply]
  rfl

/-- Every feasible consensus-split point projects to a transient feasible `DLR-ACOPF` point with
equal cost. -/
theorem consensusSplit_to_dlrACOPF {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (z : ConsensusSplitVars Bus Gen Line M)
    (hz : IsConsensusSplitFeasible net z) :
    IsDLRACOPFTransientFeasible net z.toACVars ∧
      totalGenCost net z.toACVars = consensusSplitCost net z := by
  obtain ⟨hAC, hTmp, hRmp, hι_eq, hp_eq⟩ := (isConsensusSplitFeasible_iff net z).mp hz
  refine ⟨(isDLRACOPFTransientFeasible_iff net z.toACVars).mpr ⟨hAC, ?_, ?_⟩, ?_⟩
  · intro l
    have hl : z.toACVars.ι l = z.ι_Tmp l := congrFun hι_eq l
    rw [hl]
    exact hTmp l
  · intro g
    exact (rmpFeasible_congr_pG net z.toACVars z.toRmpVars g
      (fun t ↦ congrFun (congrFun hp_eq g) t)).mpr (hRmp g)
  · rw [consensusSplitCost, totalGenCost_apply]
    rfl

/-- Equivalence between `DLR-ACOPF` `(3)` and the consensus-split formulation `(10)–(11)`. -/
theorem dlrACOPF_iff_consensusSplit {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M) (v : ℝ) :
    (∃ x : ACOPFVariables Bus Gen Line M,
        IsDLRACOPFTransientFeasible net x ∧ totalGenCost net x = v) ↔
      (∃ z : ConsensusSplitVars Bus Gen Line M,
        IsConsensusSplitFeasible net z ∧ consensusSplitCost net z = v) := by
  constructor
  · rintro ⟨x, hx, hv⟩
    obtain ⟨hz, hcost⟩ := dlrACOPF_to_consensusSplit net x hx
    exact ⟨ConsensusSplitVars.ofACOPFVariables x, hz, hcost.trans hv⟩
  · rintro ⟨z, hz, hv⟩
    obtain ⟨hx, hcost⟩ := consensusSplit_to_dlrACOPF net z hz
    exact ⟨z.toACVars, hx, hcost.trans hv⟩

end ConsensusSplit

/-! ### 2. Vectorized `WithLp 2` Hilbert Carriers and Compact Problem `(12)` -/

section HilbertReformulation

/-- Line-wise `L²` product of squared currents `ι : Fin M → ℝ` (`PiLp 2`). -/
abbrev TmpProdSpace (Line : Type*) (M : ℕ) :=
  PiLp 2 (fun _ : Line ↦ EuclideanSpace ℝ (Fin M))

/-- Generator-wise `L²` product of active dispatches `p^G : Fin M → ℝ` (`PiLp 2`). -/
abbrev RmpProdSpace (Gen : Type*) (M : ℕ) :=
  PiLp 2 (fun _ : Gen ↦ EuclideanSpace ℝ (Fin M))

/-- Line-wise `L²` product of nodal temperatures `T : Fin (M + 1) → ℝ` (`PiLp 2`). -/
abbrev TempSpace (Line : Type*) (M : ℕ) :=
  PiLp 2 (fun _ : Line ↦ EuclideanSpace ℝ (Fin (M + 1)))

/-- Consensus Hilbert space `H` for `(ι, p^G)` coupling
(`WithLp 2 (TmpProdSpace × RmpProdSpace)`). -/
abbrev HSpace (Gen Line : Type*) (M : ℕ) :=
  WithLp 2 (TmpProdSpace Line M × RmpProdSpace Gen M)

/-- Temperature-eliminated `y`-space `EyRed` matching
`LicqDescent.threeBlockAugLag_y_descent_blockProdLp`. -/
abbrev EyRed (Gen Line : Type*) (M : ℕ) :=
  WithLp 2 (TmpProdSpace Line M × RmpProdSpace Gen M)

/-- Full `y`-block Hilbert space `(ι^{Tmp}, p^{G,Rmp}, T^{Tmp})`. -/
abbrev EySpace (Gen Line : Type*) (M : ℕ) :=
  WithLp 2 (EyRed Gen Line M × TempSpace Line M)

/-- Auxiliary AC variables `(q^G, e, f, I^{re}, I^{im})` in `L²` product form. -/
abbrev ExAuxSpace (Bus Gen Line : Type*) (M : ℕ) :=
  WithLp 2 (RmpProdSpace Gen M ×
    WithLp 2 (PiLp 2 (fun _ : Bus ↦ EuclideanSpace ℝ (Fin M)) ×
      WithLp 2 (PiLp 2 (fun _ : Bus ↦ EuclideanSpace ℝ (Fin M)) ×
        WithLp 2 (TmpProdSpace Line M × TmpProdSpace Line M))))

/-- Full `x`-block Hilbert space `(ι^{AC}, p^{G,AC}, q^G, e, f, I^{re}, I^{im})`. -/
abbrev ExSpace (Bus Gen Line : Type*) (M : ℕ) :=
  WithLp 2 (HSpace Gen Line M × ExAuxSpace Bus Gen Line M)

/-- Single-period AC slice space `ExPeriodSlice` for `x_t ∈ AC_t`
(`eq:compact_original_separable_problem`). -/
abbrev ExPeriodSlice (Bus Gen Line : Type*) :=
  WithLp 2 (EuclideanSpace ℝ Line ×
    WithLp 2 (EuclideanSpace ℝ Gen ×
      WithLp 2 (EuclideanSpace ℝ Gen ×
        WithLp 2 (EuclideanSpace ℝ Bus ×
          WithLp 2 (EuclideanSpace ℝ Bus ×
            WithLp 2 (EuclideanSpace ℝ Line × EuclideanSpace ℝ Line))))))

/-- Selection operator `A : ExSpace →L[ℝ] HSpace`, acting as `-I` on `(ι^{AC}, p^{G,AC})` and
`0` on `(q^G, e, f, I^{re}, I^{im})` (`11a`). -/
def selectA {Bus Gen Line : Type*} {M : ℕ} [Fintype Gen] [Fintype Line] :
    ExSpace Bus Gen Line M →L[ℝ] HSpace Gen Line M :=
  -((ContinuousLinearMap.fst ℝ (HSpace Gen Line M) (ExAuxSpace Bus Gen Line M)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (HSpace Gen Line M) (ExAuxSpace Bus Gen Line M)).toContinuousLinearMap)

theorem selectA_apply {Bus Gen Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Line] (x : ExSpace Bus Gen Line M) :
    selectA x = -x.fst := by
  simp [selectA, WithLp.prodContinuousLinearEquiv_apply]

/-- Selection operator `B : EySpace →L[ℝ] HSpace`, acting as `+I` on `(ι^{Tmp}, p^{G,Rmp})`
and `0` on `T^{Tmp}` (`11b`). -/
def selectB {Gen Line : Type*} {M : ℕ} :
    EySpace Gen Line M →L[ℝ] HSpace Gen Line M :=
  (ContinuousLinearMap.fst ℝ (EyRed Gen Line M) (TempSpace Line M)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EyRed Gen Line M) (TempSpace Line M)).toContinuousLinearMap

theorem selectB_apply {Gen Line : Type*} {M : ℕ}
    (y : EySpace Gen Line M) :
    selectB y = y.fst := by
  simp [selectB, WithLp.prodContinuousLinearEquiv_apply]

/-- Reduced selection operator `B_{red} : EyRed →L[ℝ] HSpace` after eliminating temperatures
`T_{l,t} = Φ^t(ι_l)`. -/
def selectBRed {Gen Line : Type*} {M : ℕ} :
    EyRed Gen Line M →L[ℝ] HSpace Gen Line M :=
  ContinuousLinearMap.id ℝ (HSpace Gen Line M)

theorem selectBRed_apply {Gen Line : Type*} {M : ℕ}
    (y : EyRed Gen Line M) :
    selectBRed y = y := by
  simp [selectBRed]

/-- Operator norm bound `‖selectA x‖ ≤ ‖x‖` and `‖selectA‖ ≤ 1`. -/
theorem norm_selectA_le {Bus Gen Line : Type*} {M : ℕ}
    [Fintype Bus] [Fintype Gen] [Fintype Line] (x : ExSpace Bus Gen Line M) :
    ‖selectA x‖ ≤ ‖x‖ := by
  rw [selectA_apply, norm_neg]
  have hsq : ‖x.fst‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2 x]
    linarith [sq_nonneg ‖x.snd‖]
  have hle : ‖x.fst‖ ≤ Real.sqrt (‖x‖ ^ 2) := Real.le_sqrt_of_sq_le hsq
  simpa only [Real.sqrt_sq (norm_nonneg x)] using hle

theorem opNorm_selectA_le_one {Bus Gen Line : Type*} {M : ℕ}
    [Fintype Bus] [Fintype Gen] [Fintype Line] :
    ‖(selectA : ExSpace Bus Gen Line M →L[ℝ] HSpace Gen Line M)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul] using norm_selectA_le x

/-- Operator norm bound `‖selectB y‖ ≤ ‖y‖` and `‖selectB‖ ≤ 1`. -/
theorem norm_selectB_le {Gen Line : Type*} {M : ℕ} [Fintype Gen] [Fintype Line]
    (y : EySpace Gen Line M) :
    ‖selectB y‖ ≤ ‖y‖ := by
  rw [selectB_apply]
  have hsq : ‖y.fst‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2 y]
    linarith [sq_nonneg ‖y.snd‖]
  have hle : ‖y.fst‖ ≤ Real.sqrt (‖y‖ ^ 2) := Real.le_sqrt_of_sq_le hsq
  simpa only [Real.sqrt_sq (norm_nonneg y)] using hle

theorem opNorm_selectB_le_one {Gen Line : Type*} {M : ℕ} [Fintype Gen] [Fintype Line] :
    ‖(selectB : EySpace Gen Line M →L[ℝ] HSpace Gen Line M)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    simpa only [one_mul] using norm_selectB_le y

/-- Dominance of `selectBRed` over the temperature-current block (`hB` in `LicqDescent`). -/
theorem norm_fst_le_norm_selectBRed {Gen Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Line] (d : EyRed Gen Line M) :
    ‖d.fst‖ ≤ ‖selectBRed d‖ := by
  rw [selectBRed_apply]
  have hsq : ‖d.fst‖ ^ 2 ≤ ‖d‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2 d]
    linarith [sq_nonneg ‖d.snd‖]
  have hle : ‖d.fst‖ ≤ Real.sqrt (‖d‖ ^ 2) := Real.le_sqrt_of_sq_le hsq
  simpa only [Real.sqrt_sq (norm_nonneg d)] using hle

theorem opNorm_selectBRed_le_one {Gen Line : Type*} {M : ℕ} [Fintype Gen] [Fintype Line] :
    ‖(selectBRed : EyRed Gen Line M →L[ℝ] HSpace Gen Line M)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun d ↦ by
    rw [selectBRed_apply, one_mul]

/-- Unpack an `ExSpace` vector into `ACOPFVariables` (with dummy zero temperatures). -/
def exSpaceToVars {Bus Gen Line : Type*} {M : ℕ}
    (x : ExSpace Bus Gen Line M) : ACOPFVariables Bus Gen Line M where
  pG g t := (x.fst.snd g) t
  qG g t := (x.snd.fst g) t
  e i t := (x.snd.snd.fst i) t
  f i t := (x.snd.snd.snd.fst i) t
  T _ _ := 0
  ι l t := (x.fst.fst l) t
  Ire l t := (x.snd.snd.snd.snd.fst l) t
  Iim l t := (x.snd.snd.snd.snd.snd l) t

theorem exSpaceToVars_pG {Bus Gen Line : Type*} {M : ℕ}
    (x : ExSpace Bus Gen Line M) (g : Gen) (t : Fin M) :
    (exSpaceToVars x).pG g t = (x.fst.snd g) t := by rfl

theorem exSpaceToVars_qG {Bus Gen Line : Type*} {M : ℕ}
    (x : ExSpace Bus Gen Line M) (g : Gen) (t : Fin M) :
    (exSpaceToVars x).qG g t = (x.snd.fst g) t := by rfl

theorem exSpaceToVars_e {Bus Gen Line : Type*} {M : ℕ}
    (x : ExSpace Bus Gen Line M) (i : Bus) (t : Fin M) :
    (exSpaceToVars x).e i t = (x.snd.snd.fst i) t := by rfl

theorem exSpaceToVars_f {Bus Gen Line : Type*} {M : ℕ}
    (x : ExSpace Bus Gen Line M) (i : Bus) (t : Fin M) :
    (exSpaceToVars x).f i t = (x.snd.snd.snd.fst i) t := by rfl

theorem exSpaceToVars_ι {Bus Gen Line : Type*} {M : ℕ}
    (x : ExSpace Bus Gen Line M) (l : Line) (t : Fin M) :
    (exSpaceToVars x).ι l t = (x.fst.fst l) t := by rfl

theorem exSpaceToVars_Ire {Bus Gen Line : Type*} {M : ℕ}
    (x : ExSpace Bus Gen Line M) (l : Line) (t : Fin M) :
    (exSpaceToVars x).Ire l t = (x.snd.snd.snd.snd.fst l) t := by rfl

theorem exSpaceToVars_Iim {Bus Gen Line : Type*} {M : ℕ}
    (x : ExSpace Bus Gen Line M) (l : Line) (t : Fin M) :
    (exSpaceToVars x).Iim l t = (x.snd.snd.snd.snd.snd l) t := by rfl

/-- Temporal slice of an `ExSpace` vector at time `t : Fin M`. -/
def exTemporalSlice {Bus Gen Line : Type*} {M : ℕ}
    (x : ExSpace Bus Gen Line M) (t : Fin M) : ExPeriodSlice Bus Gen Line :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun l ↦ (x.fst.fst l) t),
    WithLp.toLp 2 (WithLp.toLp 2 (fun g ↦ (x.fst.snd g) t),
      WithLp.toLp 2 (WithLp.toLp 2 (fun g ↦ (x.snd.fst g) t),
        WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ (x.snd.snd.fst i) t),
          WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ (x.snd.snd.snd.fst i) t),
            WithLp.toLp 2 (WithLp.toLp 2 (fun l ↦ (x.snd.snd.snd.snd.fst l) t),
              WithLp.toLp 2 (fun l ↦ (x.snd.snd.snd.snd.snd l) t)))))))

/-- Combine `ExSpace` and `EySpace` vectors into `ConsensusSplitVars`. -/
def exEyToConsensusSplit {Bus Gen Line : Type*} {M : ℕ}
    (x : ExSpace Bus Gen Line M) (y : EySpace Gen Line M) :
    ConsensusSplitVars Bus Gen Line M where
  pG_AC g t := (x.fst.snd g) t
  ι_AC l t := (x.fst.fst l) t
  qG g t := (x.snd.fst g) t
  e i t := (x.snd.snd.fst i) t
  f i t := (x.snd.snd.snd.fst i) t
  Ire l t := (x.snd.snd.snd.snd.fst l) t
  Iim l t := (x.snd.snd.snd.snd.snd l) t
  pG_Rmp g t := (y.fst.snd g) t
  ι_Tmp l t := (y.fst.fst l) t
  T_Tmp l k := (y.snd l) k

/-- Pack `ConsensusSplitVars` into `ExSpace`. -/
def consensusSplitToEx {Bus Gen Line : Type*} {M : ℕ}
    (z : ConsensusSplitVars Bus Gen Line M) : ExSpace Bus Gen Line M :=
  WithLp.toLp 2
    (WithLp.toLp 2
      (WithLp.toLp 2 (fun l ↦ WithLp.toLp 2 (z.ι_AC l)),
       WithLp.toLp 2 (fun g ↦ WithLp.toLp 2 (z.pG_AC g))),
     WithLp.toLp 2
      (WithLp.toLp 2 (fun g ↦ WithLp.toLp 2 (z.qG g)),
       WithLp.toLp 2
        (WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (z.e i)),
         WithLp.toLp 2
          (WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (z.f i)),
           WithLp.toLp 2
            (WithLp.toLp 2 (fun l ↦ WithLp.toLp 2 (z.Ire l)),
             WithLp.toLp 2 (fun l ↦ WithLp.toLp 2 (z.Iim l)))))))

/-- Pack `ConsensusSplitVars` into `EySpace`. -/
def consensusSplitToEy {Bus Gen Line : Type*} {M : ℕ}
    (z : ConsensusSplitVars Bus Gen Line M) : EySpace Gen Line M :=
  WithLp.toLp 2
    (WithLp.toLp 2
      (WithLp.toLp 2 (fun l ↦ WithLp.toLp 2 (z.ι_Tmp l)),
       WithLp.toLp 2 (fun g ↦ WithLp.toLp 2 (z.pG_Rmp g))),
     WithLp.toLp 2 (fun l ↦ WithLp.toLp 2 (z.T_Tmp l)))

@[simp]
theorem exEyToConsensusSplit_consensusSplitToEx_ToEy {Bus Gen Line : Type*} {M : ℕ}
    (z : ConsensusSplitVars Bus Gen Line M) :
    exEyToConsensusSplit (consensusSplitToEx z) (consensusSplitToEy z) = z := by
  cases z; rfl

@[simp]
theorem consensusSplitToEx_exEyToConsensusSplit {Bus Gen Line : Type*} {M : ℕ}
    (x : ExSpace Bus Gen Line M) (y : EySpace Gen Line M) :
    consensusSplitToEx (exEyToConsensusSplit x y) = x := by
  rfl

@[simp]
theorem consensusSplitToEy_exEyToConsensusSplit {Bus Gen Line : Type*} {M : ℕ}
    (x : ExSpace Bus Gen Line M) (y : EySpace Gen Line M) :
    consensusSplitToEy (exEyToConsensusSplit x y) = y := by
  rfl

/-- Single-period ACOPF constraint set `\mathrm{AC}_t` on `ExPeriodSlice`. -/
def ACPeriodSetAt {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M) (t : Fin M) :
    Set (ExPeriodSlice Bus Gen Line) :=
  { s |
    let vars : ACOPFVariables Bus Gen Line M :=
      { pG := fun g _ ↦ s.snd.fst g
        qG := fun g _ ↦ s.snd.snd.fst g
        e := fun i _ ↦ s.snd.snd.snd.fst i
        f := fun i _ ↦ s.snd.snd.snd.snd.fst i
        T := fun _ _ ↦ 0
        ι := fun l _ ↦ s.fst l
        Ire := fun l _ ↦ s.snd.snd.snd.snd.snd.fst l
        Iim := fun l _ ↦ s.snd.snd.snd.snd.snd.snd l }
    IsACFeasibleAt net vars t }

/-- Full `x`-block ACOPF constraint set `\prod_{t \in \mathcal{T}} \mathrm{AC}_t`. -/
def ACFeasibleSet {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M) : Set (ExSpace Bus Gen Line M) :=
  { x | ∀ t : Fin M, exTemporalSlice x t ∈ ACPeriodSetAt net t }

theorem mem_ACFeasibleSet_iff {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch]
    (net : ACOPFNetworkData Bus Gen Branch Line M) (x : ExSpace Bus Gen Line M) :
    x ∈ ACFeasibleSet net ↔ ∀ t : Fin M, IsACFeasibleAt net (exSpaceToVars x) t := by
  refine forall_congr' fun t ↦ ?_
  dsimp only [ACPeriodSetAt]
  exact isACFeasibleAt_congr_ac net _ (exSpaceToVars x) t
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Line-level transient temperature constraint set `\mathrm{Tmp}_{l}` (`eq:ADMM_inner:Tmp:2`). -/
def DevTmpSet {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) (l : Line) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin (M + 1)))) :=
  { p | TransientTempFeasible (net.lineParams l) net.Δ (net.T₀ l) net.Tmax p.fst p.snd }

@[simp]
theorem mem_DevTmpSet_iff {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) (l : Line)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin (M + 1)))) :
    p ∈ DevTmpSet net l ↔
      TransientTempFeasible (net.lineParams l) net.Δ (net.T₀ l) net.Tmax p.fst p.snd := by
  rfl

/-- Generator-level ramping constraint set `\mathrm{Rmp}_g` (`eq:ADMM_inner:Ramping:2`). -/
def DevRmpSet {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) (g : Gen) :
    Set (EuclideanSpace ℝ (Fin M)) :=
  { p | ∀ t : Fin M, ∀ ht : 0 < (t : ℕ),
    net.P_rmp_neg g ≤ p t - p ⟨t.1 - 1, by omega⟩ ∧
      p t - p ⟨t.1 - 1, by omega⟩ ≤ net.P_rmp_pos g }

@[simp]
theorem mem_DevRmpSet_iff {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) (g : Gen)
    (p : EuclideanSpace ℝ (Fin M)) :
    p ∈ DevRmpSet net g ↔
      ∀ t : Fin M, ∀ ht : 0 < (t : ℕ),
        net.P_rmp_neg g ≤ p t - p ⟨t.1 - 1, by omega⟩ ∧
          p t - p ⟨t.1 - 1, by omega⟩ ≤ net.P_rmp_pos g := by
  rfl

/-- Convexity of each generator's ramping set `DevRmpSet net g`. -/
theorem convex_devRmpSet {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) (g : Gen) :
    Convex ℝ (DevRmpSet net g) := by
  intro p hp q hq a b ha hb hab t ht
  obtain ⟨hp_lo, hp_hi⟩ := hp t ht
  obtain ⟨hq_lo, hq_hi⟩ := hq t ht
  have hdiff : (a • p + b • q) t - (a • p + b • q) ⟨t.1 - 1, by omega⟩ =
      a * (p t - p ⟨t.1 - 1, by omega⟩) + b * (q t - q ⟨t.1 - 1, by omega⟩) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hdiff]
  refine ⟨?_, ?_⟩
  · calc net.P_rmp_neg g = a * net.P_rmp_neg g + b * net.P_rmp_neg g := by
          rw [← add_mul, hab, one_mul]
      _ ≤ a * (p t - p ⟨t.1 - 1, by omega⟩) + b * (q t - q ⟨t.1 - 1, by omega⟩) :=
          add_le_add (mul_le_mul_of_nonneg_left hp_lo ha)
            (mul_le_mul_of_nonneg_left hq_lo hb)
  · calc a * (p t - p ⟨t.1 - 1, by omega⟩) + b * (q t - q ⟨t.1 - 1, by omega⟩)
        ≤ a * net.P_rmp_pos g + b * net.P_rmp_pos g :=
          add_le_add (mul_le_mul_of_nonneg_left hp_hi ha)
            (mul_le_mul_of_nonneg_left hq_hi hb)
      _ = net.P_rmp_pos g := by rw [← add_mul, hab, one_mul]

/-- Product ramping constraint set in `RmpProdSpace` for the reduced `y`-space. -/
def RmpFeasibleSetRed {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) : Set (RmpProdSpace Gen M) :=
  WithLp.ofLp ⁻¹' Set.univ.pi fun g ↦ DevRmpSet net g

theorem mem_RmpFeasibleSetRed_iff {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) (r : RmpProdSpace Gen M) :
    r ∈ RmpFeasibleSetRed net ↔ ∀ g : Gen, r g ∈ DevRmpSet net g := by
  simp [RmpFeasibleSetRed]

/-- Convexity of the product ramping set `RmpFeasibleSetRed net` (`hR` in `LicqDescent`). -/
theorem convex_rmpFeasibleSetRed {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) :
    Convex ℝ (RmpFeasibleSetRed net) := by
  intro r₁ hr₁ r₂ hr₂ a b ha hb hab
  rw [mem_RmpFeasibleSetRed_iff] at hr₁ hr₂ ⊢
  intro g
  exact convex_devRmpSet net g (hr₁ g) (hr₂ g) ha hb hab

/-- Full device constraint set `Dev` on `EySpace`. -/
def DevFeasibleSet {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) : Set (EySpace Gen Line M) :=
  { y | (∀ l : Line, WithLp.toLp 2 (y.fst.fst l, y.snd l) ∈ DevTmpSet net l) ∧
    y.fst.snd ∈ RmpFeasibleSetRed net }

theorem mem_DevFeasibleSet_iff {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) (y : EySpace Gen Line M) :
    y ∈ DevFeasibleSet net ↔
      (∀ l : Line, TransientTempFeasible (net.lineParams l) net.Δ (net.T₀ l) net.Tmax
        (y.fst.fst l) (y.snd l)) ∧
      (∀ g : Gen, y.fst.snd g ∈ DevRmpSet net g) := by
  simp [DevFeasibleSet, mem_RmpFeasibleSetRed_iff]

/-- Vectorized objective `C(x)` on `ExSpace` (`eq:compact_original_separable_problem`). -/
def compactObj {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Gen]
    (net : ACOPFNetworkData Bus Gen Branch Line M) (x : ExSpace Bus Gen Line M) : ℝ :=
  ∑ t : Fin M, ∑ g : Gen, net.C_g g ((x.fst.snd g) t)

theorem compactObj_def {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Gen]
    (net : ACOPFNetworkData Bus Gen Branch Line M) :
    compactObj net = fun x ↦ ∑ t : Fin M, ∑ g : Gen, net.C_g g ((x.fst.snd g) t) := by
  rfl

@[simp, grind =]
theorem compactObj_apply {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Gen]
    (net : ACOPFNetworkData Bus Gen Branch Line M) (x : ExSpace Bus Gen Line M) :
    compactObj net x = ∑ t : Fin M, ∑ g : Gen, net.C_g g ((x.fst.snd g) t) := by
  rfl

private def coordPGCLM {Bus Gen Line : Type*} {M : ℕ} (g : Gen) (t : Fin M) :
    ExSpace Bus Gen Line M →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj t).comp
    (EuclideanSpace.equiv (Fin M) ℝ).toContinuousLinearMap).comp
    (((ContinuousLinearMap.proj g).comp
      (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Gen ↦ EuclideanSpace ℝ (Fin M))).toContinuousLinearMap).comp
      (((ContinuousLinearMap.snd ℝ (TmpProdSpace Line M) (RmpProdSpace Gen M)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ
          (TmpProdSpace Line M) (RmpProdSpace Gen M)).toContinuousLinearMap).comp
        ((ContinuousLinearMap.fst ℝ (HSpace Gen Line M) (ExAuxSpace Bus Gen Line M)).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ
            (HSpace Gen Line M) (ExAuxSpace Bus Gen Line M)).toContinuousLinearMap)))

private lemma coordPGCLM_apply {Bus Gen Line : Type*} {M : ℕ} (g : Gen) (t : Fin M)
    (x : ExSpace Bus Gen Line M) :
    coordPGCLM g t x = (x.fst.snd g) t := by
  rfl

/-- Explicit gradient of `compactObj net` at `x` whenever each generator cost `net.C_g g` is
differentiable at `(x.fst.snd g) t` with derivative `dC g t`. -/
theorem hasGradientAt_compactObj {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Bus] [Fintype Gen] [Fintype Line]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ExSpace Bus Gen Line M) (dC : Gen → Fin M → ℝ)
    (hdC : ∀ g t, HasDerivAt (net.C_g g) (dC g t) ((x.fst.snd g) t)) :
    HasGradientAt (compactObj net)
      (WithLp.toLp 2
        (WithLp.toLp 2 (0, WithLp.toLp 2 (fun g ↦ WithLp.toLp 2 (fun t ↦ dC g t))), 0))
      x := by
  let gVec : ExSpace Bus Gen Line M :=
    WithLp.toLp 2 (WithLp.toLp 2 (0, WithLp.toLp 2 (fun g ↦ WithLp.toLp 2 (fun t ↦ dC g t))), 0)
  have hsum : HasFDerivAt (fun z : ExSpace Bus Gen Line M ↦
      ∑ t : Fin M, ∑ g : Gen, net.C_g g (coordPGCLM g t z))
      (∑ t : Fin M, ∑ g : Gen, dC g t • coordPGCLM g t) x := by
    refine HasFDerivAt.fun_sum fun t _ ↦ HasFDerivAt.fun_sum fun g _ ↦ ?_
    exact (hdC g t).comp_hasFDerivAt x (coordPGCLM g t).hasFDerivAt
  have heq_fn : (fun z : ExSpace Bus Gen Line M ↦
      ∑ t : Fin M, ∑ g : Gen, net.C_g g (coordPGCLM g t z)) = compactObj net := by
    ext z
    simp only [compactObj_apply, coordPGCLM_apply]
  have heq_adj : InnerProductSpace.toDual ℝ (ExSpace Bus Gen Line M) gVec =
      ∑ t : Fin M, ∑ g : Gen, dC g t • coordPGCLM g t := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordPGCLM_apply]
    have hinner : ⟪gVec, z⟫ = ∑ g : Gen, ∑ t : Fin M, dC g t * (z.fst.snd g) t := by
      rw [WithLp.prod_inner_apply]
      have hg2 : gVec.ofLp.2 = 0 := rfl
      rw [hg2, inner_zero_left, add_zero, WithLp.prod_inner_apply]
      have hg11 : gVec.ofLp.1.ofLp.1 = 0 := rfl
      rw [hg11, inner_zero_left, zero_add, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      change inner ℝ (dC g t) ((z.fst.snd g) t) = dC g t * (z.fst.snd g) t
      rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
    rw [hinner, Finset.sum_comm]
  rw [heq_fn] at hsum
  rw [hasGradientAt_iff_hasFDerivAt, heq_adj]
  exact hsum

/-- Feasibility predicate for the compact separable problem `(12)`
(`eq:compact_original_separable_problem`). -/
def IsCompactSeparableFeasible {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch] [Fintype Line]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ExSpace Bus Gen Line M) (y : EySpace Gen Line M) : Prop :=
  x ∈ ACFeasibleSet net ∧ y ∈ DevFeasibleSet net ∧ selectA x + selectB y = 0

theorem isCompactSeparableFeasible_iff {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch] [Fintype Line]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ExSpace Bus Gen Line M) (y : EySpace Gen Line M) :
    IsCompactSeparableFeasible net x y ↔
      x ∈ ACFeasibleSet net ∧ y ∈ DevFeasibleSet net ∧ selectA x + selectB y = 0 := by
  rfl

private lemma selectA_add_selectB_eq_zero_iff {Bus Gen Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Line]
    (x : ExSpace Bus Gen Line M) (y : EySpace Gen Line M) :
    selectA x + selectB y = 0 ↔ IsConsensusSplitConsensus (exEyToConsensusSplit x y) := by
  rw [selectA_apply, selectB_apply, neg_add_eq_zero]
  constructor
  · intro h
    constructor
    · ext l t
      exact congrFun (congrArg (fun p : HSpace Gen Line M ↦ (p.fst l).ofLp) h) t
    · ext g t
      exact congrFun (congrArg (fun p : HSpace Gen Line M ↦ (p.snd g).ofLp) h) t
  · rintro ⟨hι, hp⟩
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · refine PiLp.ext fun l ↦ PiLp.ext fun t ↦ ?_
      exact congrFun (congrFun hι l) t
    · refine PiLp.ext fun g ↦ PiLp.ext fun t ↦ ?_
      exact congrFun (congrFun hp g) t

/-- Equivalence between the compact separable problem `(12)` and the consensus-split formulation
`(10)–(11)`. -/
theorem compactSeparableProblem_iff_consensusSplit {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch] [Fintype Line]
    (net : ACOPFNetworkData Bus Gen Branch Line M) (v : ℝ) :
    (∃ (x : ExSpace Bus Gen Line M) (y : EySpace Gen Line M),
        IsCompactSeparableFeasible net x y ∧ compactObj net x = v) ↔
      (∃ z : ConsensusSplitVars Bus Gen Line M,
        IsConsensusSplitFeasible net z ∧ consensusSplitCost net z = v) := by
  constructor
  · rintro ⟨x, y, ⟨hx, hy, hcons⟩, hv⟩
    let z := exEyToConsensusSplit x y
    refine ⟨z, (isConsensusSplitFeasible_iff net z).mpr ⟨?_, ?_, ?_, ?_⟩, hv⟩
    · intro t
      exact (isACFeasibleAt_congr_ac net z.toACVars (exSpaceToVars x) t
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)).mpr ((mem_ACFeasibleSet_iff net x).mp hx t)
    · exact ((mem_DevFeasibleSet_iff net y).mp hy).1
    · intro g
      rw [rmpFeasible_iff]
      intro t ht
      exact ((mem_DevFeasibleSet_iff net y).mp hy).2 g t ht
    · exact (selectA_add_selectB_eq_zero_iff x y).mp hcons
  · rintro ⟨z, hz, hv⟩
    obtain ⟨hAC, hTmp, hRmp, hcons⟩ := (isConsensusSplitFeasible_iff net z).mp hz
    let x := consensusSplitToEx z
    let y := consensusSplitToEy z
    refine ⟨x, y, ⟨?_, ?_, ?_⟩, hv⟩
    · rw [mem_ACFeasibleSet_iff]
      intro t
      exact (isACFeasibleAt_congr_ac net (exSpaceToVars x) z.toACVars t
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)).mpr (hAC t)
    · rw [mem_DevFeasibleSet_iff]
      exact ⟨hTmp, fun g t ht ↦ (rmpFeasible_iff net z.toRmpVars g).mp (hRmp g) t ht⟩
    · rw [selectA_add_selectB_eq_zero_iff, exEyToConsensusSplit_consensusSplitToEx_ToEy]
      exact hcons

/-- Equivalence between the compact separable problem `(12)` and `DLR-ACOPF` `(3)`. -/
theorem compactSeparableProblem_iff_dlrACOPF {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch] [Fintype Line]
    (net : ACOPFNetworkData Bus Gen Branch Line M) (v : ℝ) :
    (∃ (x : ExSpace Bus Gen Line M) (y : EySpace Gen Line M),
        IsCompactSeparableFeasible net x y ∧ compactObj net x = v) ↔
      (∃ x₀ : ACOPFVariables Bus Gen Line M,
        IsDLRACOPFTransientFeasible net x₀ ∧ totalGenCost net x₀ = v) :=
  (compactSeparableProblem_iff_consensusSplit net v).trans
    (dlrACOPF_iff_consensusSplit net v).symm

end HilbertReformulation

/-! ### 3. Three-Block Slack Relaxation `(13)–(14)` -/

section SlackFormulation

/-- Feasibility predicate for the three-block slack relaxation `(14)`
(`eq:compact_augmented_lagrangian`). -/
def IsSlackRelaxationFeasible {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch] [Fintype Line]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (x : ExSpace Bus Gen Line M) (y : EySpace Gen Line M) (u : HSpace Gen Line M) : Prop :=
  x ∈ ACFeasibleSet net ∧ y ∈ DevFeasibleSet net ∧ selectA x + selectB y + u = 0

/-- Objective of the three-block slack relaxation `(14)`:
`C(x) + ⟪w, u⟫ + (θ / 2) * ‖u‖^2`. -/
def slackRelaxationObj {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Line]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (w : HSpace Gen Line M) (θ : ℝ)
    (x : ExSpace Bus Gen Line M) (u : HSpace Gen Line M) : ℝ :=
  compactObj net x + ⟪w, u⟫ + (θ / 2) * ‖u‖ ^ 2

/-- Augmented Lagrangian `L(x, y, u, v, w)` for the DLR-ACOPF compact formulation, instantiating
`AugmentedLagrangian.threeBlockAugLag`. -/
def paperAugLag {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Bus] [Fintype Gen] [Fintype Line]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (w : HSpace Gen Line M) (θ ρ : ℝ)
    (x : ExSpace Bus Gen Line M) (y : EySpace Gen Line M)
    (u v : HSpace Gen Line M) : ℝ :=
  AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectB w θ ρ x y u v

/-- At `u = 0`, the slack relaxation `(14)` reduces identically to `(12)`. -/
theorem slackRelaxation_u_zero_iff_compact {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Gen] [Fintype Branch] [Fintype Line]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (w : HSpace Gen Line M) (θ : ℝ)
    (x : ExSpace Bus Gen Line M) (y : EySpace Gen Line M) :
    (IsSlackRelaxationFeasible net x y 0 ↔ IsCompactSeparableFeasible net x y) ∧
      slackRelaxationObj net w θ x 0 = compactObj net x := by
  constructor
  · simp [IsSlackRelaxationFeasible, IsCompactSeparableFeasible]
  · simp [slackRelaxationObj]

/-- Along `A x + B y + u = 0`, `paperAugLag` coincides with `slackRelaxationObj`. -/
theorem paperAugLag_eq_slackRelaxationObj_of_feasible {Bus Gen Branch Line : Type*} {M : ℕ}
    [Fintype Bus] [Fintype Gen] [Fintype Line]
    (net : ACOPFNetworkData Bus Gen Branch Line M)
    (w : HSpace Gen Line M) (θ ρ : ℝ)
    {x : ExSpace Bus Gen Line M} {y : EySpace Gen Line M} {u v : HSpace Gen Line M}
    (hfeas : selectA x + selectB y + u = 0) :
    paperAugLag net w θ ρ x y u v = slackRelaxationObj net w θ x u :=
  AugmentedLagrangian.threeBlockAugLag_eq_add_of_eq
    (compactObj net) selectA selectB w θ ρ hfeas

end SlackFormulation

/-! ### 4. Inner and Outer ADMM Steps and Algorithm 1/2 Typo Documentation -/

section Algorithms

/-- One faithful inner three-block ADMM step (`alg:inner-iteration`, lines 185–255) for general
Hilbert spaces `(Ex, Ey, H)`, using variational normal-cone stationarity for the `(x, y)` blocks
and closed-form `(u, v)` updates with `ρ = 2 * θ`. -/
structure IsInnerAdmmStep {Ex Ey H : Type*}
    [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    (X : Set Ex) (Y : Set Ey) (w : H) (θ ρ : ℝ)
    (x : Ex) (y : Ey) (u v : H)
    (x' : Ex) (y' : Ey) (u' v' : H) (gC' : Ex) : Prop where
  rho_eq : ρ = 2 * θ
  hx_mem : x' ∈ X
  hy_mem : y' ∈ Y
  hgC : HasGradientAt C gC' x'
  hopt_x : -(gC' + ContinuousLinearMap.adjoint A (v + ρ • (A x' + B y + u))) ∈
    VariationalAnalysis.innerLimitingNormalCone X x'
  hopt_y : -(ContinuousLinearMap.adjoint B (v + ρ • (A x' + B y' + u))) ∈
    VariationalAnalysis.innerLimitingNormalCone Y y'
  hu_step : u' = AugmentedLagrangian.uUpdate A B w θ ρ x' y' v
  hv_step : v' = AugmentedLagrangian.vUpdate A B ρ x' y' u' v

/-- Preservation of the dual invariant `w + θ • u + v = 0` under `IsInnerAdmmStep`. -/
theorem innerAdmmStep_preserves_dualInvariant {Ex Ey H : Type*}
    [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : Ex → ℝ} {A : Ex →L[ℝ] H} {B : Ey →L[ℝ] H}
    {X : Set Ex} {Y : Set Ey} {w : H} {θ ρ : ℝ} (hθ : 0 < θ)
    {x : Ex} {y : Ey} {u v : H} {x' : Ex} {y' : Ey} {u' v' : H} {gC' : Ex}
    (hstep : IsInnerAdmmStep C A B X Y w θ ρ x y u v x' y' u' v' gC') :
    w + θ • u' + v' = 0 := by
  have hρθ : ρ + θ ≠ 0 := by rw [hstep.rho_eq]; linarith
  rw [hstep.hv_step, hstep.hu_step]
  exact AugmentedLagrangian.add_smul_uUpdate_add_vUpdate A B hρθ x' y' v

/-- Net `(u, v)` descent `θ * ‖u' - u‖^2` along any `IsInnerAdmmStep` when `w + θ • u + v = 0`. -/
theorem innerAdmmStep_uv_descent {Ex Ey H : Type*}
    [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : Ex → ℝ} {A : Ex →L[ℝ] H} {B : Ey →L[ℝ] H}
    {X : Set Ex} {Y : Set Ey} {w : H} {θ ρ : ℝ} (hθ : 0 < θ)
    {x : Ex} {y : Ey} {u v : H} {x' : Ex} {y' : Ey} {u' v' : H} {gC' : Ex}
    (hinv : w + θ • u + v = 0)
    (hstep : IsInnerAdmmStep C A B X Y w θ ρ x y u v x' y' u' v' gC') :
    AugmentedLagrangian.threeBlockAugLag C A B w θ ρ x' y' u v -
        AugmentedLagrangian.threeBlockAugLag C A B w θ ρ x' y' u' v' =
      θ * ‖u' - u‖ ^ 2 := by
  rw [hstep.hv_step, hstep.hu_step]
  exact AugmentedLagrangian.threeBlockAugLag_uv_descent_eq_of_eq_two_mul
    C A B hθ hstep.rho_eq x' y' hinv

/-- Safeguarded outer dual and penalty escalation step (`eq:compact_augmented_lagrangian`,
lines 261–273), clamping onto a Euclidean box `[l, u]` via `AugmentedLagrangian.clampBoxLp`. -/
def IsOuterAdmmProjectedStep {ι : Type*} [Fintype ι] (θ₀ γ ω : ℝ)
    (w_lo w_hi : EuclideanSpace ℝ ι)
    (u_out w : ℕ → EuclideanSpace ℝ ι) (level : ℕ → ℕ) (θ : ℕ → ℝ) (k : ℕ) : Prop :=
  w (k + 1) = AugmentedLagrangian.clampBoxLp w_lo w_hi (w k + θ k • u_out (k + 1)) ∧
    level (k + 1) =
      (if ‖u_out (k + 1)‖ ≤ ω * ‖u_out k‖ then level k else level k + 1) ∧
    θ k = θ₀ * γ ^ level k

/-- Unprojected outer dual and penalty escalation step (`alg:outer-iteration`, lines 296–299). -/
def IsOuterAdmmUnprojectedStep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (θ₀ γ ω : ℝ) (u_out w : ℕ → H) (level : ℕ → ℕ) (θ : ℕ → ℝ) (k : ℕ) : Prop :=
  w (k + 1) = w k + θ k • u_out (k + 1) ∧
    level (k + 1) =
      (if ‖u_out (k + 1)‖ ≤ ω * ‖u_out k‖ then level k else level k + 1) ∧
    θ k = θ₀ * γ ^ level k

/-- Algorithm 1/2 dual-initialization sign typo (`IEEE_decomposition.tex:209, 284, 295`):
the literal requirement `w + θ • u = v` contradicts the `u`-stationarity invariant
`w + θ • u + v = 0` whenever `v ≠ 0`, and fails to be a fixed point of `(uUpdate, vUpdate)`
even at a primal-feasible point. -/
theorem alg_literal_dualInit_not_uStationary :
    ∃ (w u v : ℝ) (θ ρ : ℝ),
      0 < θ ∧ ρ = 2 * θ ∧ w + θ * u = v ∧ w + θ * u + v ≠ 0 ∧
      (-( (ρ + θ)⁻¹ * (v + w + ρ * 0) )) ≠ u := by
  refine ⟨1, 0, 1, 1, 2, zero_lt_one, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Algorithm 2 `while`-guard inversion (`IEEE_decomposition.tex:291`):
the literal loop condition `‖A x + B y‖ ≤ ε` evaluates to `False` at an infeasible point
`‖A x + B y‖ = 2 > ε` (exiting immediately) and evaluates to `True` at a primal-feasible point
`A x + B y = 0` when `0 < ε` (failing to terminate). -/
theorem alg2_literal_while_guard_inverted :
    ∀ ε : ℝ, 0 < ε → ε < 2 →
      ¬ ((2 : ℝ) ≤ ε) ∧ ((0 : ℝ) ≤ ε) := by
  intro ε hε_pos hε_lt
  exact ⟨not_le_of_gt hε_lt, hε_pos.le⟩

/-- Algorithm 2 prose penalty-update index typo (`IEEE_decomposition.tex:271`):
the literal equation `θ' = γ * θ'` has no positive solution when `1 < γ`. -/
theorem alg_literal_theta_self_eq_false {γ θ' : ℝ} (hγ : 1 < γ) (hθ' : 0 < θ') :
    θ' ≠ γ * θ' := by
  nlinarith

end Algorithms

/-! ### 5. Non-Vacuity Witness -/

section NonVacuity

/-- Non-vacuity witness for the decomposed compact DLR-ACOPF formulation `(12)` and slack
relaxation `(14)` with nonzero primal variables and nonzero `selectA`/`selectB`. -/
theorem exists_nonvacuous_decomposition_witness :
    ∃ (net : ACOPFNetworkData (Fin 2) (Fin 1) (Fin 1) (Fin 1) 2)
      (x_orig : ACOPFVariables (Fin 2) (Fin 1) (Fin 1) 2)
      (x : ExSpace (Fin 2) (Fin 1) (Fin 1) 2)
      (y : EySpace (Fin 1) (Fin 1) 2),
      IsDLRACOPFTransientFeasible net x_orig ∧
      IsCompactSeparableFeasible net x y ∧
      IsSlackRelaxationFeasible net x y 0 ∧
      selectA x ≠ 0 ∧ selectB y ≠ 0 ∧
      (∀ g t, (x.fst.snd g) t ≠ 0) ∧
      (∀ l t, 0 < (x.fst.fst l) t) ∧
      compactObj net x = totalGenCost net x_orig := by
  obtain ⟨net, x_ss, x_trans, -, -, -, htrans, hpG_ne, -, hι_pos, -,
    hpG_eq, -, -, -, hι_eq, -⟩ := exists_nonvacuous_dlrACOPF_witness
  let z := ConsensusSplitVars.ofACOPFVariables x_trans
  let x := consensusSplitToEx z
  let y := consensusSplitToEy z
  have hz : IsConsensusSplitFeasible net z := (dlrACOPF_to_consensusSplit net x_trans htrans).1
  obtain ⟨hAC, hTmp, hRmp, hcons⟩ := (isConsensusSplitFeasible_iff net z).mp hz
  have hcomp : IsCompactSeparableFeasible net x y := by
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_ACFeasibleSet_iff]
      intro t
      exact (isACFeasibleAt_congr_ac net (exSpaceToVars x) z.toACVars t
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)).mpr (hAC t)
    · rw [mem_DevFeasibleSet_iff]
      exact ⟨hTmp, fun g t ht ↦ (rmpFeasible_iff net z.toRmpVars g).mp (hRmp g) t ht⟩
    · rw [selectA_add_selectB_eq_zero_iff, exEyToConsensusSplit_consensusSplitToEx_ToEy]
      exact hcons
  have hslack : IsSlackRelaxationFeasible net x y 0 :=
    (slackRelaxation_u_zero_iff_compact net 0 1 x y).1.mpr hcomp
  have hι_strict : ∀ l t, 0 < (x.fst.fst l) t := fun l t ↦ by
    change 0 < x_trans.ι l t
    rw [hι_eq]
    exact (hι_pos l t).1
  have hpG_nonzero : ∀ g t, (x.fst.snd g) t ≠ 0 := fun g t ↦ by
    change x_trans.pG g t ≠ 0
    rw [hpG_eq]
    exact (hpG_ne g t).1
  have hAx_ne : selectA x ≠ 0 := by
    intro h0
    have hcoord : -(x.fst.fst 0 0) = 0 := by
      have h := congrFun (congrArg (fun p : HSpace (Fin 1) (Fin 1) 2 ↦ (p.fst 0).ofLp) h0) 0
      simpa [selectA_apply] using h
    linarith [hι_strict 0 0]
  have hBy_ne : selectB y ≠ 0 := by
    intro h0
    have h1 : selectA x = 0 := by
      have := hcomp.2.2
      rw [h0, add_zero] at this
      exact this
    exact hAx_ne h1
  refine ⟨net, x_trans, x, y, htrans, hcomp, hslack, hAx_ne, hBy_ne,
    hpG_nonzero, hι_strict, ?_⟩
  rw [compactObj_apply, totalGenCost_apply]
  rfl

end NonVacuity

end Papers.arxiv_2510_10832

end
