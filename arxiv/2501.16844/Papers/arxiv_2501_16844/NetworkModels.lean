module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Gloppen Johnsen, Lesia Mitridati, Jalal Kazempour, and Line Roald,
"Electricity Market Bidding for Renewable Electrolyzer Plants: An Opportunity Cost Approach",
arXiv:2501.16844 (2025), https://arxiv.org/abs/2501.16844. Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_16844.DcOpf

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Transmission Network Relaxations, Merit-Order Net Demand, and 3-Bus REP Witness

Formalization of the structural comparisons in Section IV.B–F of Andrea Gloppen Johnsen,
Lesia Mitridati, Jalal Kazempour, and Line Roald, *Electricity Market Bidding for Renewable
Electrolyzer Plants: An Opportunity Cost Approach* (`arXiv:2501.16844`), together with a concrete
non-degenerate 3-bus market-bidding REP witness verifying joint satisfiability of all definitions
and theorems:

1. **Adjusted net demand (`adjustedNetDemand`)**: formalizes Section IV.B's merit-order adjusted
   net demand `D - P^{\mathrm{RES}} + \bar{P}^{\mathrm{RES}}`, equal to
   `D + (\bar{P}^{\mathrm{RES}} - P^{\mathrm{RES}})`, proving that it equals inflexible demand plus
   available renewable headroom and lies within `[D, D + \bar{P}^{\mathrm{RES}}]` whenever
   `0 \le P^{\mathrm{RES}} \le \bar{P}^{\mathrm{RES}}`.
2. **Nodal, zonal, and copper-plate transmission relaxations (Section IV.F)**: proves that
   relaxing branch thermal flow limits (`net₁.flowLimit n m ≤ net₂.flowLimit n m`, e.g., relaxing
   intra-regional limits in a zonal model) monotonically expands the DC OPF feasible set and
   weakly lowers the minimum total objective, and that every nodal/zonal DC OPF feasible schedule
   is automatically copper-plate feasible (`IsCopperPlateFeasible`).
3. **Market-bidding vs. fixed-consumption REP benchmark (Section IV.C–E)**: models the paper's
   fixed-consumption REP representation (`fixedLoadNetwork`, adding fixed electrolyzer load
   `pHFixed` to nodal demand while bidding local wind power on `[0, pRES]` at zero marginal cost),
   relates wind-farm nodal power balance of the fixed-consumption network to net market exports
   `p^{\mathrm{DA}} = p^w - p^{\mathrm{h,fix}}` in `net` (`powerBalance_fixedLoadNetwork_iff`), and
   establishes both DC OPF objective dominance (`fixedDispatchNetwork`,
   `isFeasible_of_fixedDispatchNetwork`, `marketBidding_le_fixedDispatchNetwork`) and REP
   operational-profit dominance at cleared LMPs (`rep_profit_ge_fixedConsumption_of_isKKT`).
4. **Non-degenerate 3-bus market-bidding REP witness (`threeBusRepWitness`)**: constructs an
   explicit 3-bus electricity network with a 2-piece concave hydrogen curve (`cap = 500` MW,
   `P^{\mathrm{RES}} = 300` MW, `\lambda^{\mathrm{h}} = 1.5` $/kg) at bus `0`, a thermal generator
   at bus `1`, and load at bus `2`, verifying primal feasibility, dual LMP optimality (`IsKKT`),
   epigraph binding, and strictly positive REP operational profit.

## Main declarations

- `Papers.arxiv_2501_16844.adjustedNetDemand`,
  `Papers.arxiv_2501_16844.adjustedNetDemand_def`,
  `Papers.arxiv_2501_16844.adjustedNetDemand_mem_Icc`.
- `Papers.arxiv_2501_16844.DcOpfNetwork.isFeasible_of_relaxedLimits`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.optCost_le_of_relaxedLimits`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.IsCopperPlateFeasible`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.copperPlate_feasible_of_nodal`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.optCopperPlate_le_nodal`.
- `Papers.arxiv_2501_16844.DcOpfNetwork.fixedDispatchNetwork`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.gen_eq_of_isFeasible_fixedDispatchNetwork`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.isFeasible_of_fixedDispatchNetwork`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.marketBidding_le_fixedDispatchNetwork`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.fixedLoadNetwork`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.powerBalance_fixedLoadNetwork_iff`,
  `Papers.arxiv_2501_16844.DcOpfNetwork.rep_profit_ge_fixedConsumption_of_isKKT`.
- `Papers.arxiv_2501_16844.threeBusRepWitness`.

## Source correspondence

Corresponds to `3_Results.tex` (Section IV.B–F):

- Section IV.B (adjusted net demand on the merit-order stack): `adjustedNetDemand`,
  `adjustedNetDemand_mem_Icc`.
- Section IV.C–E (market-bidding vs. fixed-consumption REP representations, generation cost, and
  operational profit): `DcOpfNetwork.fixedDispatchNetwork`,
  `DcOpfNetwork.isFeasible_of_fixedDispatchNetwork`,
  `DcOpfNetwork.marketBidding_le_fixedDispatchNetwork`,
  `DcOpfNetwork.fixedLoadNetwork`, `DcOpfNetwork.powerBalance_fixedLoadNetwork_iff`,
  `DcOpfNetwork.rep_profit_ge_fixedConsumption_of_isKKT`.
- Section IV.F (nodal, zonal, and copper-plate transmission network models):
  `DcOpfNetwork.isFeasible_of_relaxedLimits`, `DcOpfNetwork.optCost_le_of_relaxedLimits`,
  `DcOpfNetwork.IsCopperPlateFeasible`, `DcOpfNetwork.copperPlate_feasible_of_nodal`,
  `DcOpfNetwork.optCopperPlate_le_nodal`.
-/

@[expose] public section

namespace Papers.arxiv_2501_16844

attribute [local instance] DcOpfNetwork.pieceFintype DcOpfNetwork.pieceNonempty

/-! ### Adjusted net demand -/

section MeritOrder

/-- Adjusted net demand of an hour: total system demand `totalDemand` minus hourly renewable
availability `availRES`, adjusted by adding installed renewable capacity `capRES`. -/
def adjustedNetDemand (totalDemand availRES capRES : ℝ) : ℝ :=
  totalDemand - availRES + capRES

/-- Definitional unfolding of `adjustedNetDemand`. -/
theorem adjustedNetDemand_def (totalDemand availRES capRES : ℝ) :
    adjustedNetDemand totalDemand availRES capRES = totalDemand - availRES + capRES :=
  rfl

/-- Whenever hourly renewable production satisfies `0 ≤ availRES ≤ capRES`, the adjusted net demand
lies in `[totalDemand, totalDemand + capRES]`. -/
theorem adjustedNetDemand_mem_Icc {totalDemand availRES capRES : ℝ}
    (h0 : 0 ≤ availRES) (hcap : availRES ≤ capRES) :
    adjustedNetDemand totalDemand availRES capRES ∈
      Set.Icc totalDemand (totalDemand + capRES) := by
  rw [adjustedNetDemand]
  exact ⟨by linarith, by linarith⟩

end MeritOrder

/-! ### Transmission network relaxations & fixed-consumption comparisons -/

namespace DcOpfNetwork

section Relaxations

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Relaxing branch thermal flow limits (`net₁.flowLimit n m ≤ net₂.flowLimit n m` while keeping
all other network data identical, e.g., relaxing intra-regional constraints in a zonal model)
preserves primal DC OPF feasibility. -/
theorem isFeasible_of_relaxedLimits {net₁ net₂ : DcOpfNetwork N}
    (hPiece : net₁.Piece = net₂.Piece)
    (hSlope : ∀ n i, net₁.slope n i = net₂.slope n (cast (congrFun hPiece n) i))
    (hInt : ∀ n i, net₁.intercept n i = net₂.intercept n (cast (congrFun hPiece n) i))
    (hDem : net₁.demand = net₂.demand)
    (hMin : net₁.genMin = net₂.genMin)
    (hMax : net₁.genMax = net₂.genMax)
    (hSusc : net₁.susceptance = net₂.susceptance)
    (hRef : net₁.refNode = net₂.refNode)
    (hLim : ∀ n m, net₁.flowLimit n m ≤ net₂.flowLimit n m)
    {s : DcOpfSchedule N} (hs : net₁.IsFeasible s) :
    net₂.IsFeasible s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n j
    let i : net₁.Piece n := cast (congrFun hPiece n).symm j
    have hcast : cast (congrFun hPiece n) i = j := cast_cast _ _ _
    have h := hs.epigraph n i
    rw [hSlope n i, hInt n i, hcast] at h
    exact h
  · intro n
    have h := hs.powerBalance n
    simp only [branchFlow_def, hSusc, hDem] at h ⊢
    exact h
  · intro n m
    have h := hs.flowLower n m
    have hl := hLim n m
    simp only [branchFlow_def, hSusc] at h ⊢
    linarith
  · intro n m
    have h := hs.flowUpper n m
    have hl := hLim n m
    simp only [branchFlow_def, hSusc] at h ⊢
    linarith
  · intro n; rw [← hMin]; exact hs.genLower n
  · intro n; rw [← hMax]; exact hs.genUpper n
  · rw [← hRef]; exact hs.refAngle

/-- **Relaxation monotonicity (nodal vs. zonal)**: relaxing branch thermal flow limits can only
lower or maintain the optimal total DC OPF objective. -/
theorem optCost_le_of_relaxedLimits {net₁ net₂ : DcOpfNetwork N}
    (hPiece : net₁.Piece = net₂.Piece)
    (hSlope : ∀ n i, net₁.slope n i = net₂.slope n (cast (congrFun hPiece n) i))
    (hInt : ∀ n i, net₁.intercept n i = net₂.intercept n (cast (congrFun hPiece n) i))
    (hDem : net₁.demand = net₂.demand)
    (hMin : net₁.genMin = net₂.genMin)
    (hMax : net₁.genMax = net₂.genMax)
    (hSusc : net₁.susceptance = net₂.susceptance)
    (hRef : net₁.refNode = net₂.refNode)
    (hLim : ∀ n m, net₁.flowLimit n m ≤ net₂.flowLimit n m)
    {s₁ s₂ : DcOpfSchedule N} (hs₁ : net₁.IsFeasible s₁) (hopt₂ : net₂.IsOptimal s₂) :
    s₂.totalCost ≤ s₁.totalCost :=
  hopt₂.2 s₁ (isFeasible_of_relaxedLimits hPiece hSlope hInt hDem hMin hMax hSusc hRef hLim hs₁)

/-- Copper-plate feasibility predicate: drops all transmission branch thermal and voltage-angle
constraints, requiring only aggregate balance `\sum_n p_n^{\mathrm{G}} = \sum_n P_n^{\mathrm{D}}`,
generator bounds, and epigraph cost inequalities. -/
structure IsCopperPlateFeasible (net : DcOpfNetwork N) (s : DcOpfSchedule N) : Prop where
  /-- Epigraph linear cost lower bounds at every bus and piece. -/
  epigraph : ∀ n (i : net.Piece n), net.slope n i * s.gen n + net.intercept n i ≤ s.cost n
  /-- System-wide copper-plate power balance. -/
  totalBalance : ∑ n : N, s.gen n = ∑ n : N, net.demand n
  /-- Lower generation capacity bounds. -/
  genLower : ∀ n, net.genMin n ≤ s.gen n
  /-- Upper generation capacity bounds. -/
  genUpper : ∀ n, s.gen n ≤ net.genMax n

/-- Every nodal (or zonal) DC OPF feasible schedule is automatically copper-plate feasible. -/
theorem copperPlate_feasible_of_nodal (net : DcOpfNetwork N)
    {s : DcOpfSchedule N} (hs : net.IsFeasible s) :
    net.IsCopperPlateFeasible s where
  epigraph := hs.epigraph
  totalBalance := net.sum_gen_eq_sum_demand hs
  genLower := hs.genLower
  genUpper := hs.genUpper

/-- Any copper-plate optimal schedule achieves total cost less than or equal to every nodal/zonal
DC OPF feasible schedule. -/
theorem optCopperPlate_le_nodal (net : DcOpfNetwork N)
    {sNodal sCopper : DcOpfSchedule N}
    (hsNodal : net.IsFeasible sNodal)
    (hoptCopper : ∀ s', net.IsCopperPlateFeasible s' → sCopper.totalCost ≤ s'.totalCost) :
    sCopper.totalCost ≤ sNodal.totalCost :=
  hoptCopper sNodal (net.copperPlate_feasible_of_nodal hsNodal)

/-- Modified DC OPF network fixing the net day-ahead generation at bus `repBus` to `pFixed` by
tightening both `genMin repBus` and `genMax repBus` to `pFixed`, leaving all other buses and
network parameters unchanged. -/
def fixedDispatchNetwork (net : DcOpfNetwork N) (repBus : N) (pFixed : ℝ) : DcOpfNetwork N :=
  { net with
    genMin := fun n ↦ if n = repBus then pFixed else net.genMin n
    genMax := fun n ↦ if n = repBus then pFixed else net.genMax n }

/-- Every feasible schedule `s` of `net.fixedDispatchNetwork repBus pFixed` satisfies
`s.gen repBus = pFixed`. -/
theorem gen_eq_of_isFeasible_fixedDispatchNetwork (net : DcOpfNetwork N) (repBus : N)
    (pFixed : ℝ) {s : DcOpfSchedule N}
    (hs : (net.fixedDispatchNetwork repBus pFixed).IsFeasible s) :
    s.gen repBus = pFixed := by
  have hlo := hs.genLower repBus
  have hhi := hs.genUpper repBus
  simp only [fixedDispatchNetwork, ↓reduceIte] at hlo hhi
  linarith

/-- Whenever `pFixed ∈ [net.genMin repBus, net.genMax repBus]`, every feasible schedule of
`net.fixedDispatchNetwork repBus pFixed` is also feasible for the flexible market-bidding network
`net`. -/
theorem isFeasible_of_fixedDispatchNetwork (net : DcOpfNetwork N) (repBus : N) {pFixed : ℝ}
    (hpMin : net.genMin repBus ≤ pFixed) (hpMax : pFixed ≤ net.genMax repBus)
    {s : DcOpfSchedule N} (hs : (net.fixedDispatchNetwork repBus pFixed).IsFeasible s) :
    net.IsFeasible s := by
  refine ⟨hs.epigraph, hs.powerBalance, hs.flowLower, hs.flowUpper, ?_, ?_, hs.refAngle⟩
  · intro n
    have hlo := hs.genLower n
    simp only [fixedDispatchNetwork] at hlo
    split_ifs at hlo with hn
    · subst hn; linarith
    · exact hlo
  · intro n
    have hhi := hs.genUpper n
    simp only [fixedDispatchNetwork] at hhi
    split_ifs at hhi with hn
    · subst hn; linarith
    · exact hhi

/-- **Market-bidding vs. fixed-dispatch DC OPF dominance**: when `pFixed` lies within
`[net.genMin repBus, net.genMax repBus]`, an optimal schedule `sBid` of the market-bidding DC OPF
`net` achieves total objective less than or equal to every feasible schedule `sFix` of
`net.fixedDispatchNetwork repBus pFixed`. -/
theorem marketBidding_le_fixedDispatchNetwork (net : DcOpfNetwork N) (repBus : N) {pFixed : ℝ}
    (hpMin : net.genMin repBus ≤ pFixed) (hpMax : pFixed ≤ net.genMax repBus)
    {sBid sFix : DcOpfSchedule N}
    (hoptBid : net.IsOptimal sBid)
    (hFixFeas : (net.fixedDispatchNetwork repBus pFixed).IsFeasible sFix) :
    sBid.totalCost ≤ sFix.totalCost :=
  hoptBid.2 sFix (net.isFeasible_of_fixedDispatchNetwork repBus hpMin hpMax hFixFeas)

/-- Fixed-consumption REP benchmark network: models the electrolyzer as an additional inflexible
load `pHFixed` added to `net.demand repBus`, while the co-located wind farm at `repBus` bids zero
marginal cost (`slope = 0`, `intercept = 0`) over `[0, pRES]`. -/
def fixedLoadNetwork (net : DcOpfNetwork N) (repBus : N) (pRES pHFixed : ℝ) : DcOpfNetwork N where
  Piece n := if n = repBus then Unit else net.Piece n
  pieceFintype n := by split_ifs <;> infer_instance
  pieceNonempty n := by split_ifs <;> infer_instance
  slope n := if h : n = repBus then fun _ ↦ 0 else fun i ↦ net.slope n (cast (by simp [h]) i)
  intercept n :=
    if h : n = repBus then fun _ ↦ 0 else fun i ↦ net.intercept n (cast (by simp [h]) i)
  demand n := if n = repBus then net.demand n + pHFixed else net.demand n
  genMin n := if n = repBus then 0 else net.genMin n
  genMax n := if n = repBus then pRES else net.genMax n
  susceptance := net.susceptance
  susceptance_symm := net.susceptance_symm
  flowLimit := net.flowLimit
  flowLimit_nonneg := net.flowLimit_nonneg
  refNode := net.refNode

/-- Nodal power balance on `net.fixedLoadNetwork repBus pRES pHFixed` at `repBus` is equivalent to
nodal power balance on `net` at net day-ahead export `s.gen repBus - pHFixed`. -/
theorem powerBalance_fixedLoadNetwork_iff (net : DcOpfNetwork N) (repBus : N)
    (pRES pHFixed : ℝ) (s : DcOpfSchedule N) :
    s.gen repBus - (net.fixedLoadNetwork repBus pRES pHFixed).demand repBus =
        ∑ m : N, (net.fixedLoadNetwork repBus pRES pHFixed).branchFlow s.angle repBus m ↔
      (s.gen repBus - pHFixed) - net.demand repBus =
        ∑ m : N, net.branchFlow s.angle repBus m := by
  simp only [fixedLoadNetwork, branchFlow_def, ↓reduceIte]
  constructor <;> intro h <;> linarith

/-- **Market-bidding vs. fixed-consumption REP operational profit comparison**: if `sFix` is a
feasible schedule of `net.fixedLoadNetwork repBus pRES pHFixed` with fixed electrolyzer consumption
`pHFixed ∈ [0, C.cap]` (where the co-located wind farm dispatches `sFix.gen repBus ∈ [0, pRES]`,
resulting in net grid export `sFix.gen repBus - pHFixed` and hydrogen revenue
`hydrogenRevenue C.eval lamH C.cap pHFixed`), then at any nonnegative cleared LMP `0 ≤ d.lmp repBus`
of the market-bidding DC OPF `net` (with `0 ≤ pRES`), the market-bidding REP achieves weakly higher
operational profit than the fixed-consumption REP's combined electricity and hydrogen profit
`d.lmp repBus * (sFix.gen repBus - pHFixed) + hydrogenRevenue C.eval lamH C.cap pHFixed`. -/
theorem rep_profit_ge_fixedConsumption_of_isKKT {k : ℕ} {net : DcOpfNetwork N} {repBus : N}
    {C : ConcavePwlCurve k} {lamH pRES pHFixed : ℝ} {j : Fin (k + 1)}
    (hrep : net.IsRepBus repBus C lamH pRES j)
    (hlam : 0 ≤ lamH) (hRES : 0 ≤ pRES) (hj : C.IsActiveExtPiece j pRES)
    (hpH_nonneg : 0 ≤ pHFixed) (hpH_le_cap : pHFixed ≤ C.cap)
    {sBid sFix : DcOpfSchedule N} {d : DcOpfDual N net}
    (hkkt : net.IsKKT sBid d) (hlmp : 0 ≤ d.lmp repBus)
    (hFix : (net.fixedLoadNetwork repBus pRES pHFixed).IsFeasible sFix) :
    d.lmp repBus * (sFix.gen repBus - pHFixed) +
        hydrogenRevenue C.eval lamH C.cap pHFixed ≤
      operationalProfit C.eval lamH C.cap pRES (d.lmp repBus) (sBid.gen repBus) := by
  have hhi := hFix.genUpper repBus
  simp only [fixedLoadNetwork, ↓reduceIte] at hhi
  set pAlt : ℝ := if pRES ≤ C.cap then pRES - pHFixed else max (pRES - pHFixed) 0
  have hpAlt_mem : pAlt ∈ bidDomain pRES C.cap := by
    rw [mem_bidDomain_iff]
    by_cases hle : pRES ≤ C.cap
    · simp only [pAlt, hle, ↓reduceIte, bidLowerBound_of_le hle]
      exact ⟨by linarith, by linarith⟩
    · have hgt : C.cap < pRES := lt_of_not_ge hle
      simp only [pAlt, hle, ↓reduceIte, bidLowerBound_of_gt hgt]
      exact ⟨le_max_right _ _, max_le (by linarith) hRES⟩
  have hgen_le : sFix.gen repBus - pHFixed ≤ pAlt := by
    by_cases hle : pRES ≤ C.cap
    · simp only [pAlt, hle, ↓reduceIte]; linarith
    · simp only [pAlt, hle, ↓reduceIte]
      exact le_trans (by linarith) (le_max_left _ _)
  have hmul_le : d.lmp repBus * (sFix.gen repBus - pHFixed) ≤ d.lmp repBus * pAlt :=
    mul_le_mul_of_nonneg_left hgen_le hlmp
  have hrev_eq :
      hydrogenRevenue C.eval lamH C.cap pHFixed =
        hydrogenRevenue C.eval lamH C.cap (pRES - pAlt) := by
    by_cases hle : pRES ≤ C.cap
    · have hpAlt_eq : pRES - pAlt = pHFixed := by simp [pAlt, hle]
      rw [hpAlt_eq]
    · have hgt : C.cap < pRES := lt_of_not_ge hle
      have hpAlt_eq : pRES - pAlt = pHFixed := by
        simp [pAlt, hle, max_eq_left (show 0 ≤ pRES - pHFixed by linarith)]
      rw [hpAlt_eq]
  calc d.lmp repBus * (sFix.gen repBus - pHFixed) +
        hydrogenRevenue C.eval lamH C.cap pHFixed
      ≤ d.lmp repBus * pAlt + hydrogenRevenue C.eval lamH C.cap (pRES - pAlt) := by
        rw [hrev_eq]; linarith
    _ = operationalProfit C.eval lamH C.cap pRES (d.lmp repBus) pAlt :=
        (operationalProfit_def C.eval lamH C.cap pRES (d.lmp repBus) pAlt).symm
    _ ≤ operationalProfit C.eval lamH C.cap pRES (d.lmp repBus) (sBid.gen repBus) :=
        net.rep_profit_max_of_isKKT hrep hlam hj hkkt hpAlt_mem

end Relaxations

end DcOpfNetwork

/-! ### Non-degenerate 3-bus REP witness (intended-domain joint satisfiability) -/

private def witnessCurve : ConcavePwlCurve 2 where
  pos_pieces := by omega
  knot k := if k.val = 0 then 0 else if k.val = 1 then 200 else 500
  slope i := if i.val = 0 then 20 else 15
  intercept i := if i.val = 0 then 0 else 1000
  knot_zero := rfl
  knot_strictMono := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num
  slope_antitone := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num
  slope_nonneg := by
    intro a
    fin_cases a <;> norm_num
  knot_cont := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    norm_num
  intercept_zero_nonneg := by norm_num

private noncomputable def witnessNet : DcOpfNetwork (Fin 3) where
  Piece _ := Fin 3
  pieceFintype _ := inferInstance
  pieceNonempty _ := inferInstance
  slope n i :=
    if n.val = 0 then witnessCurve.oppSlope (3 / 2 : ℝ) i
    else if n.val = 1 then 25
    else 0
  intercept n i :=
    if n.val = 0 then witnessCurve.oppIntercept (3 / 2 : ℝ) 300 1 i
    else 0
  demand n := if n.val = 2 then 100 else 0
  genMin n := if n.val = 0 then bidLowerBound 300 witnessCurve.cap else 0
  genMax n := if n.val = 0 then 300 else if n.val = 1 then 400 else 0
  susceptance n m := if n = m then 0 else 1
  susceptance_symm := by
    intro a b
    fin_cases a <;> fin_cases b <;> norm_num
  flowLimit n m := if n = m then 0 else 200
  flowLimit_nonneg := by
    intro a b
    fin_cases a <;> fin_cases b <;> norm_num
  refNode := 0

private noncomputable def witnessSched : DcOpfSchedule (Fin 3) where
  cost n := if n.val = 0 then 2250 else 0
  gen n := if n.val = 0 then 100 else 0
  angle n := if n.val = 0 then 0 else if n.val = 1 then -(100 / 3 : ℝ) else -(200 / 3 : ℝ)

private noncomputable def witnessDual : DcOpfDual (Fin 3) witnessNet where
  epiMult n i :=
    if n.val = 0 then
      (if i.val = 0 then 1 / 3 else if i.val = 1 then 2 / 3 else 0)
    else
      (if i.val = 0 then 1 else 0)
  lmp _ := 25
  flowMinMult _ _ := 0
  flowMaxMult _ _ := 0
  genMinMult _ := 0
  genMaxMult n := if n.val = 2 then 25 else 0
  refMult := 0

/-- Concrete 3-bus electricity market network with a co-located Renewable Electrolyzer Plant
(2-piece concave hydrogen curve, capacity `500` MW, available renewable power `300` MW, hydrogen
price `1.5` $/kg) at bus `0`, a conventional thermal generator at bus `1`, and a load bus `2`.
Verifies joint non-vacuity of `ConcavePwlCurve`, `DcOpfNetwork.IsRepBus`, `DcOpfNetwork.IsFeasible`,
`DcOpfNetwork.IsKKT`, `DcOpfNetwork.IsOptimal`, exact epigraph binding, and strictly positive REP
operational profit. -/
theorem threeBusRepWitness :
    ∃ (C : ConcavePwlCurve 2) (net : DcOpfNetwork (Fin 3))
      (s : DcOpfSchedule (Fin 3)) (d : DcOpfDual (Fin 3) net) (j : Fin 3),
      C.cap = 500 ∧
      C.IsActiveExtPiece j 300 ∧
      net.IsRepBus 0 C (3 / 2 : ℝ) 300 j ∧
      net.IsKKT s d ∧
      net.IsOptimal s ∧
      0 < operationalProfit C.eval (3 / 2 : ℝ) C.cap 300 (d.lmp 0) (s.gen 0) := by
  have hcap : witnessCurve.cap = 500 := by simp [ConcavePwlCurve.cap_def, witnessCurve]
  have hj : witnessCurve.IsActiveExtPiece 1 300 := by
    have h1 : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
    rw [h1, witnessCurve.isActiveExtPiece_castSucc]
    simp [ConcavePwlCurve.lo_def, ConcavePwlCurve.hi_def, witnessCurve]
    norm_num
  have hrep : witnessNet.IsRepBus 0 witnessCurve (3 / 2 : ℝ) 300 1 :=
    ⟨by simp [witnessNet], by simp [witnessNet], Equiv.refl (Fin 3),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hs_feas : witnessNet.IsFeasible witnessSched := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n i
      fin_cases n <;> fin_cases i <;>
        simp [witnessNet, witnessSched, witnessCurve, ConcavePwlCurve.oppSlope_def,
          ConcavePwlCurve.oppIntercept_def, ConcavePwlCurve.extSlope_def,
          ConcavePwlCurve.extIntercept_def, ConcavePwlCurve.evalPiece_def,
          ConcavePwlCurve.cap_def] <;> norm_num
    · intro n
      fin_cases n <;>
        simp [witnessNet, witnessSched, DcOpfNetwork.branchFlow_def, Fin.sum_univ_three] <;>
        norm_num
    · intro n m
      fin_cases n <;> fin_cases m <;>
        simp [witnessNet, witnessSched, DcOpfNetwork.branchFlow_def] <;> norm_num
    · intro n m
      fin_cases n <;> fin_cases m <;>
        simp [witnessNet, witnessSched, DcOpfNetwork.branchFlow_def] <;> norm_num
    · intro n
      fin_cases n
      · simp [witnessNet, witnessSched, hcap,
          bidLowerBound_of_le (show (300 : ℝ) ≤ 500 by norm_num)]
        norm_num
      · simp [witnessNet, witnessSched]
      · simp [witnessNet, witnessSched]
    · intro n
      fin_cases n
      · simp [witnessNet, witnessSched]; norm_num
      · simp [witnessNet, witnessSched]
      · simp [witnessNet, witnessSched]
    · simp [witnessNet, witnessSched]
  have hd_feas : witnessNet.IsDualFeasible witnessDual := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n i
      fin_cases n <;> fin_cases i <;>
        first | (simp [witnessDual]; done) | (simp [witnessDual]; norm_num)
    · intro n m; simp [witnessDual]
    · intro n m; simp [witnessDual]
    · intro n; simp [witnessDual]
    · intro n; fin_cases n <;> simp [witnessDual]
    · intro n
      have h1 : (∑ i : witnessNet.Piece n, witnessDual.epiMult n i) =
          witnessDual.epiMult n (0 : Fin 3) + witnessDual.epiMult n (1 : Fin 3) +
            witnessDual.epiMult n (2 : Fin 3) :=
        Fin.sum_univ_three (fun i : Fin 3 ↦ witnessDual.epiMult n i)
      rw [h1]
      fin_cases n
      · simp [witnessDual]; norm_num
      · simp [witnessDual]
      · simp [witnessDual]
    · intro n
      have h1 : (∑ i : witnessNet.Piece n, witnessDual.epiMult n i * witnessNet.slope n i) =
          witnessDual.epiMult n (0 : Fin 3) * witnessNet.slope n (0 : Fin 3) +
            witnessDual.epiMult n (1 : Fin 3) * witnessNet.slope n (1 : Fin 3) +
            witnessDual.epiMult n (2 : Fin 3) * witnessNet.slope n (2 : Fin 3) :=
        Fin.sum_univ_three (fun i : Fin 3 ↦ witnessDual.epiMult n i * witnessNet.slope n i)
      rw [h1]
      fin_cases n
      · simp [witnessDual, witnessNet, witnessCurve, ConcavePwlCurve.oppSlope_def,
          ConcavePwlCurve.extSlope_def]
        norm_num
      · simp [witnessDual, witnessNet]
      · simp [witnessDual, witnessNet]
    · intro n
      rw [Fin.sum_univ_three]
      fin_cases n <;> simp [witnessDual, witnessNet]
  have hkkt : witnessNet.IsKKT witnessSched witnessDual := by
    refine ⟨hs_feas, hd_feas, ?_, ?_, ?_, ?_, ?_⟩
    · intro n i
      fin_cases n <;> fin_cases i <;>
        simp [witnessDual, witnessNet, witnessSched, witnessCurve, ConcavePwlCurve.oppSlope_def,
          ConcavePwlCurve.oppIntercept_def, ConcavePwlCurve.extSlope_def,
          ConcavePwlCurve.extIntercept_def, ConcavePwlCurve.evalPiece_def,
          ConcavePwlCurve.cap_def] <;> norm_num
    · intro n m; simp [witnessDual]
    · intro n m; simp [witnessDual]
    · intro n; simp [witnessDual]
    · intro n; fin_cases n <;> simp [witnessDual, witnessNet, witnessSched]
  have hopt : witnessNet.IsOptimal witnessSched := witnessNet.isOptimal_of_isKKT hkkt
  have hprofit : 0 < operationalProfit witnessCurve.eval (3 / 2 : ℝ) witnessCurve.cap 300
      (witnessDual.lmp 0) (witnessSched.gen 0) := by
    rw [operationalProfit_def, hydrogenRevenue_eq_of_le (by simp [witnessSched, hcap]; norm_num)]
    have hmem : (200 : ℝ) ∈ Set.Icc (witnessCurve.lo 0) (witnessCurve.hi 0) := by
      simp [ConcavePwlCurve.lo_def, ConcavePwlCurve.hi_def, witnessCurve]
    have hev : witnessCurve.eval (300 - witnessSched.gen 0) = 4000 := by
      have hsub : (300 : ℝ) - witnessSched.gen 0 = 200 := by simp [witnessSched]; norm_num
      rw [hsub, witnessCurve.eval_eq_piece_of_mem hmem]
      simp [ConcavePwlCurve.evalPiece_def, witnessCurve]
      norm_num
    rw [hev]
    simp [witnessDual, witnessSched]
    norm_num
  exact ⟨witnessCurve, witnessNet, witnessSched, witnessDual, 1,
    hcap, hj, hrep, hkkt, hopt, hprofit⟩

end Papers.arxiv_2501_16844
