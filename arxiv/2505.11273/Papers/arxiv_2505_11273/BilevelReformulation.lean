module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxin Xia, Yihong Zhou, Iacopo Savelli,
   Thomas Morstyn, "Bilevel Transmission Expansion Planning with Joint Chance-Constrained
   Dispatch", arXiv:2505.11273, https://arxiv.org/abs/2505.11273. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.Complementarity
public import PaperLib.Optimization.Convex.McCormick.BinaryProduct
public import Papers.arxiv_2505_11273.BilevelTEPDefs
public import Papers.arxiv_2505_11273.WDRJCCDefs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilevel Reformulation, KKT Optimality, and Exact Linearization

Single-level MPEC/MIQCP reformulation of the bilevel transmission expansion planning (TEP) model
with RHS-WDRJCC market clearing under SLA, LA, and W-CVaR approximations (`arXiv:2505.11273`,
Section 3.4 and Appendices F–G), proved under standard Lean axioms.

## Main declarations

* `configQuantile_eq_windErrorFlow_quantile`, `isLowerLevelSLAFeasible_iff_flowMargins`:
  Specialization of abstract SLA (`eq:SLA`) to bilevel TEP line-flow limits (`eq:bilevel:SLA`).
* `isKKTSLA_optimal`, `isKKTLA_optimal`, `isKKTWCVaR_optimal`: Global optimality (KKT sufficiency)
  for the lower-level SLA, LA, and W-CVaR market-clearing LPs.
* `lmp_mul_dem_eq`, `lmp_mul_gen_eq`, `lmp_mul_pwSch_eq`,
  `merchandisingSurplus_add_volumetricRevenue_eq_gross`,
  `merchandisingSurplus_sla_eq`, `merchandisingSurplus_la_eq`,
  `merchandisingSurplus_wcvar_eq`, `revenueAdequacy_iff_singleLevel`:
  Merchandising surplus identities (`eq:ms1`–`eq:ms3`), volumetric offset (Appendix F.3),
  SLA/LA/W-CVaR surplus formulas (Appendices G.1–G.2), and single-level revenue adequacy.
* `erratum_complementarity_bigM_sign_disproof`, `complementarity_bigM_repair_iff`: Counterexample
  to the sign-reversed Big-M complementarity inequality in Appendix F.3 and exact Big-M repair.
* `congestionDualSLA_eq_linearized`, `congestionDualLA_eq_linearized`,
  `congestionDualWCVaR_eq_linearized`, `netFlow_eq_linearized`,
  `busVolumetricTariff_eq_linearized`, `volumetricRevenueR_eq_linearized`,
  `volumetricRevenueP_eq_linearized`: Exact Big-M bilinear product linearizations via canonical
  `Optimization.IsGloverProd` (`linearization:o`–`linearization:tau`, `eq:SLAterm`,
  `eq:SLAXiterm`, `eq:LAterm_updated`, `eq:WCVARterm`).
* `bilevelTEP_sla_nonvacuous_witness`: Concrete 2-bus, 1-line, 2-sample joint non-vacuity witness.
-/

public section

namespace Papers.arxiv_2505_11273

open scoped BigOperators

/-! ### Bilevel SLA Specialization -/

section BilevelSLASpecialization

variable {nT N nL : ℕ} {S B L C ΩG ΩD ΩW : Type*}
variable [Fintype S] [Fintype B] [Fintype L] [Fintype C]

/-- When upper-level binary configuration indicator `ul.o t` selects a unique active configuration
`cStar`, pre-computed configuration quantiles `Q^{max}_{t,s,l,c}` and `Q^{min}_{t,s,l,c}` combine
linearly via `∑ c, ul.o t c * Q_{t,s,l,c}` to recover the exact order statistics of
`-windErrorFlow` and `+windErrorFlow` (`manuscript.tex`, Section 3.4). -/
theorem configQuantile_eq_windErrorFlow_quantile
    (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
    (hN : 0 < N) (hε : net.riskLevel ∈ Set.Ioo (0 : ℝ) 1)
    (t : Fin nT) (s : S) (l : L) (cStar : C)
    (ho1 : ul.o t cStar = 1) (ho0 : ∀ c, c ≠ cStar → ul.o t c = 0)
    (hqMax : net.qMax t s l cStar = TauCeti.orderStatistic (rankIdx hN hε)
      (fun i ↦ -∑ b : B, ∑ k ∈ net.windAt t s b, net.ptdf b l cStar * net.windErr t s b k i))
    (hqMin : net.qMin t s l cStar = TauCeti.orderStatistic (rankIdx hN hε)
      (fun i ↦ ∑ b : B, ∑ k ∈ net.windAt t s b, net.ptdf b l cStar * net.windErr t s b k i)) :
    (∑ c : C, ul.o t c * net.qMax t s l c =
      TauCeti.orderStatistic (rankIdx hN hε) (fun i ↦ -windErrorFlow net ul t s l i)) ∧
    (∑ c : C, ul.o t c * net.qMin t s l c =
      TauCeti.orderStatistic (rankIdx hN hε) (fun i ↦ windErrorFlow net ul t s l i)) := by
  have hflow : ∀ i : Fin N, windErrorFlow net ul t s l i =
      ∑ b : B, ∑ k ∈ net.windAt t s b, net.ptdf b l cStar * net.windErr t s b k i := fun i ↦ by
    rw [windErrorFlow_def, Finset.sum_eq_single cStar (fun c _ hc ↦ by simp [ho0 c hc])
      (fun h ↦ absurd (Finset.mem_univ cStar) h)]; simp [ho1]
  have hsel : ∀ f : C → ℝ, ∑ c : C, ul.o t c * f c = f cStar := fun f ↦ by
    rw [Finset.sum_eq_single cStar (fun c _ hc ↦ by simp [ho0 c hc])
      (fun h ↦ absurd (Finset.mem_univ cStar) h)]; simp [ho1]
  exact ⟨by rw [hsel, hqMax]; congr 1; funext i; rw [hflow i],
    by rw [hsel, hqMin]; congr 1; funext i; rw [hflow i]⟩

/-- Decision-space coefficient vectors `a_p ∈ ℝ^{nL}` (`+e_l` upper, `-e_l` lower). -/
noncomputable def flowDirA (nL : ℕ) (p : Fin (nL + nL)) : EuclideanSpace ℝ (Fin nL) :=
  (finSumFinEquiv.symm p).elim (fun l ↦ EuclideanSpace.single l 1)
    (fun l ↦ -EuclideanSpace.single l 1)

theorem flowDirA_def (nL : ℕ) (p : Fin (nL + nL)) :
    flowDirA nL p = (finSumFinEquiv.symm p).elim (fun l ↦ EuclideanSpace.single l 1)
      (fun l ↦ -EuclideanSpace.single l 1) := by rfl

/-- Uncertainty-space unit dual functionals `b_p ∈ (ℝ^{nL})^*` with `‖b_p‖ = 1`
(`manuscript.tex`, Section 3.4). -/
noncomputable def flowDirB (nL : ℕ) (p : Fin (nL + nL)) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin nL)) :=
  (finSumFinEquiv.symm p).elim (fun l ↦ innerSL ℝ (-EuclideanSpace.single l (1 : ℝ)))
    (fun l ↦ innerSL ℝ (EuclideanSpace.single l (1 : ℝ)))

theorem flowDirB_def (nL : ℕ) (p : Fin (nL + nL)) :
    flowDirB nL p = (finSumFinEquiv.symm p).elim
      (fun l ↦ innerSL ℝ (-EuclideanSpace.single l (1 : ℝ)))
      (fun l ↦ innerSL ℝ (EuclideanSpace.single l (1 : ℝ))) := by rfl

/-- Effective thermal line capacity vector `d_p` duplicated across upper and lower flow limits. -/
def flowCapD (net : TransmissionNetwork nT N S B (Fin nL) C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B (Fin nL) C ΩG ΩD ΩW) (t : Fin nT)
    (p : Fin (nL + nL)) : ℝ :=
  (finSumFinEquiv.symm p).elim (lineCapacity net ul t) (lineCapacity net ul t)

theorem flowCapD_def (net : TransmissionNetwork nT N S B (Fin nL) C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B (Fin nL) C ΩG ΩD ΩW) (t : Fin nT) (p : Fin (nL + nL)) :
    flowCapD net ul t p =
      (finSumFinEquiv.symm p).elim (lineCapacity net ul t) (lineCapacity net ul t) := by rfl

/-- Sample vector of wind-error-induced line flows in `EuclideanSpace ℝ (Fin nL)`. -/
def windErrVec (net : TransmissionNetwork nT N S B (Fin nL) C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B (Fin nL) C ΩG ΩD ΩW) (t : Fin nT) (s : S)
    (i : Fin N) : EuclideanSpace ℝ (Fin nL) :=
  WithLp.toLp 2 (fun l : Fin nL ↦ windErrorFlow net ul t s l i)

theorem windErrVec_def (net : TransmissionNetwork nT N S B (Fin nL) C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B (Fin nL) C ΩG ΩD ΩW) (t : Fin nT) (s : S) (i : Fin N) :
    windErrVec net ul t s i = WithLp.toLp 2 (fun l : Fin nL ↦ windErrorFlow net ul t s l i) := by
  rfl

/-- Vector of scheduled deterministic line flows in `EuclideanSpace ℝ (Fin nL)`. -/
def netFlowVec (net : TransmissionNetwork nT N S B (Fin nL) C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B (Fin nL) C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (t : Fin nT) (s : S) :
    EuclideanSpace ℝ (Fin nL) :=
  WithLp.toLp 2 (fun l : Fin nL ↦ netFlow net ul disp t s l)

theorem netFlowVec_def (net : TransmissionNetwork nT N S B (Fin nL) C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B (Fin nL) C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (t : Fin nT) (s : S) :
    netFlowVec net ul disp t s = WithLp.toLp 2 (fun l : Fin nL ↦ netFlow net ul disp t s l) := by
  rfl

private lemma norm_flowDirB (nL : ℕ) (p : Fin (nL + nL)) : ‖flowDirB nL p‖ = 1 := by
  have h1 : ∀ l : Fin nL, ‖EuclideanSpace.single l (1 : ℝ)‖ = 1 := fun l ↦ by
    have hsq : ‖EuclideanSpace.single l (1 : ℝ)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp
    nlinarith [norm_nonneg (EuclideanSpace.single l (1 : ℝ))]
  rw [flowDirB_def]
  cases finSumFinEquiv.symm p with
  | inl l => simp [innerSL_apply_norm, h1]
  | inr l => simp [innerSL_apply_norm, h1]

private lemma margin_flow_eval
    (net : TransmissionNetwork nT N S B (Fin nL) C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B (Fin nL) C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (t : Fin nT) (s : S) (i : Fin N) (l : Fin nL) :
    (margin (flowDirA nL) (flowDirB nL) (flowCapD net ul t) (windErrVec net ul t s)
        (netFlowVec net ul disp t s) i (finSumFinEquiv (Sum.inl l)) =
      lineCapacity net ul t l - windErrorFlow net ul t s l i - netFlow net ul disp t s l) ∧
    (margin (flowDirA nL) (flowDirB nL) (flowCapD net ul t) (windErrVec net ul t s)
        (netFlowVec net ul disp t s) i (finSumFinEquiv (Sum.inr l)) =
      lineCapacity net ul t l + windErrorFlow net ul t s l i + netFlow net ul disp t s l) := by
  constructor <;>
  · rw [margin_def, norm_flowDirB, div_one, flowDirA_def, flowDirB_def, flowCapD_def,
      windErrVec_def, netFlowVec_def]
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, innerSL_apply_apply,
      inner_neg_left, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]; ring

private lemma quantileMargin_flow_eval
    (net : TransmissionNetwork nT N S B (Fin nL) C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B (Fin nL) C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW)
    (hN : 0 < N) (hε : net.riskLevel ∈ Set.Ioo (0 : ℝ) 1) (t : Fin nT) (s : S) (l : Fin nL)
    (hqMax : ∑ c : C, ul.o t c * net.qMax t s l c =
      TauCeti.orderStatistic (rankIdx hN hε) (fun i ↦ -windErrorFlow net ul t s l i))
    (hqMin : ∑ c : C, ul.o t c * net.qMin t s l c =
      TauCeti.orderStatistic (rankIdx hN hε) (fun i ↦ windErrorFlow net ul t s l i)) :
    (quantileMargin hN hε (flowDirA nL) (flowDirB nL) (flowCapD net ul t) (windErrVec net ul t s)
        (netFlowVec net ul disp t s) (finSumFinEquiv (Sum.inl l)) =
      lineCapacity net ul t l + (∑ c : C, ul.o t c * net.qMax t s l c) -
        netFlow net ul disp t s l) ∧
    (quantileMargin hN hε (flowDirA nL) (flowDirB nL) (flowCapD net ul t) (windErrVec net ul t s)
        (netFlowVec net ul disp t s) (finSumFinEquiv (Sum.inr l)) =
      lineCapacity net ul t l + (∑ c : C, ul.o t c * net.qMin t s l c) +
        netFlow net ul disp t s l) := by
  constructor <;>
  · rw [quantileMargin_def, norm_flowDirB, div_one, quantile_def, flowDirA_def, flowDirB_def,
      flowCapD_def, netFlowVec_def]
    simp only [windErrVec_def, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      innerSL_apply_apply, inner_neg_left, EuclideanSpace.inner_single_left, starRingEnd_apply,
      star_one, one_mul]
    first | (rw [← hqMax]; ring) | (rw [← hqMin]; ring)

/-- Equivalence between the lower-level SLA feasibility predicate `IsLowerLevelSLAFeasible` and
per-`(t, s)` membership of the scheduled line-flow vector in the abstract SLA feasible set
`slaFeasibleSet` (`eq:SLA`) for the `2 * nL` upper and lower thermal margins with unit dual norm
(`manuscript.tex`, Section 3.4 and Appendix F.1). -/
theorem isLowerLevelSLAFeasible_iff_flowMargins
    (net : TransmissionNetwork nT N S B (Fin nL) C ΩG ΩD ΩW)
    (ul : UpperLevelDecision nT S B (Fin nL) C ΩG ΩD ΩW)
    (disp : MarketDispatch nT S B ΩG ΩD ΩW)
    (hN : 0 < N) (hε : net.riskLevel ∈ Set.Ioo (0 : ℝ) 1) (cStar : Fin nT → C)
    (ho1 : ∀ t, ul.o t (cStar t) = 1) (ho0 : ∀ t c, c ≠ cStar t → ul.o t c = 0)
    (hqMax : ∀ t s l, net.qMax t s l (cStar t) = TauCeti.orderStatistic (rankIdx hN hε)
      (fun i ↦ -∑ b : B, ∑ k ∈ net.windAt t s b, net.ptdf b l (cStar t) * net.windErr t s b k i))
    (hqMin : ∀ t s l, net.qMin t s l (cStar t) = TauCeti.orderStatistic (rankIdx hN hε)
      (fun i ↦ ∑ b : B, ∑ k ∈ net.windAt t s b, net.ptdf b l (cStar t) * net.windErr t s b k i)) :
    (∃ aux : SLAAuxiliary nT N S, IsLowerLevelSLAFeasible net ul disp aux) ↔
      IsLowerLevelBaseFeasible net disp ∧
      ∀ t s, netFlowVec net ul disp t s ∈
        slaFeasibleSet hN hε Set.univ (flowDirA nL) (flowDirB nL) (flowCapD net ul t)
          (windErrVec net ul t s) net.wassRadius net.kappa := by
  have hq := fun t s l ↦ configQuantile_eq_windErrorFlow_quantile net ul hN hε t s l (cStar t)
    (ho1 t) (ho0 t) (hqMax t s l) (hqMin t s l)
  constructor
  · rintro ⟨aux, hSLA⟩
    rw [isLowerLevelSLAFeasible_iff] at hSLA
    rcases hSLA with ⟨hBase, hu, hv, hW, hUp, hLo, hQMax, hQMin⟩
    refine ⟨hBase, fun t s ↦ mem_slaFeasibleSet_iff.mpr
      ⟨Set.mem_univ _, aux.u t s, aux.v t s, hu t s, hv t s, hW t s, fun i p ↦ ?_, fun p ↦ ?_⟩⟩
    · obtain ⟨q, rfl⟩ := finSumFinEquiv.surjective p
      rcases q with l | l
      · rw [(margin_flow_eval net ul disp t s i l).1]; linarith [hUp t s l i]
      · rw [(margin_flow_eval net ul disp t s i l).2]; linarith [hLo t s l i]
    · obtain ⟨q, rfl⟩ := finSumFinEquiv.surjective p
      rcases q with l | l
      · rw [(quantileMargin_flow_eval net ul disp hN hε t s l (hq t s l).1 (hq t s l).2).1]
        linarith [hQMax t s l]
      · rw [(quantileMargin_flow_eval net ul disp hN hε t s l (hq t s l).1 (hq t s l).2).2]
        linarith [hQMin t s l]
  · rintro ⟨hBase, hMem⟩
    choose u v hu hv hW hM hQ using fun t s ↦ (mem_slaFeasibleSet_iff.mp (hMem t s)).2
    refine ⟨⟨u, v⟩, (isLowerLevelSLAFeasible_iff _ _ _ _).mpr ⟨hBase, hu, hv, hW,
      fun t s l i ↦ ?_, fun t s l i ↦ ?_, fun t s l ↦ ?_, fun t s l ↦ ?_⟩⟩
    · have h1 := hM t s i (finSumFinEquiv (Sum.inl l))
      rw [(margin_flow_eval net ul disp t s i l).1] at h1; linarith
    · have h1 := hM t s i (finSumFinEquiv (Sum.inr l))
      rw [(margin_flow_eval net ul disp t s i l).2] at h1; linarith
    · linarith [hQ t s (finSumFinEquiv (Sum.inl l)),
        (quantileMargin_flow_eval net ul disp hN hε t s l (hq t s l).1 (hq t s l).2).1]
    · linarith [hQ t s (finSumFinEquiv (Sum.inr l)),
        (quantileMargin_flow_eval net ul disp hN hε t s l (hq t s l).1 (hq t s l).2).2]

end BilevelSLASpecialization

/-! ### KKT Sufficiency and Global Optimality for Lower-Level LPs -/

section KKTSufficiency

variable {nT N : ℕ} {S B L C ΩG ΩD ΩW : Type*}
variable [Fintype S] [Fintype B] [Fintype L] [Fintype C]
variable (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
variable (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)

private def netInjection (disp : MarketDispatch nT S B ΩG ΩD ΩW)
    (t : Fin nT) (s : S) (b : B) : ℝ :=
  (∑ k ∈ net.genAt t s b, disp.gen t s b k) +
  (∑ k ∈ net.windAt t s b, disp.pwSch t s b k) -
  (∑ k ∈ net.demAt t s b, disp.dem t s b k)

private lemma box_stationarity_bound {c p lo hi x x' φMin φMax : ℝ}
    (hStat : c - p + φMax - φMin = 0)
    (hMin0 : 0 ≤ φMin) (hMinC : (x - lo) * φMin = 0)
    (hMax0 : 0 ≤ φMax) (hMaxC : (hi - x) * φMax = 0)
    (hlo' : lo ≤ x') (hhi' : x' ≤ hi) :
    -(c * x' - c * x) ≤ -p * (x' - x) := by
  have h1 := mul_nonpos_of_nonneg_of_nonpos hMax0 (sub_nonpos.mpr hhi')
  have h2 := mul_nonpos_of_nonneg_of_nonpos hMin0 (sub_nonpos.mpr hlo')
  have hEq : -(c * x' - c * x) = -p * (x' - x) + φMax * (x' - hi) + φMin * (lo - x') +
      (hi - x) * φMax + (x - lo) * φMin - (x' - x) * (c - p + φMax - φMin) := by ring
  rw [hEq, hStat, hMaxC, hMinC]; linarith

private lemma sum_ptdf_mul_netInjection_sub
    (disp disp' : MarketDispatch nT S B ΩG ΩD ΩW) (t : Fin nT) (s : S) (w : L → ℝ) :
    ∑ b : B, (∑ c : C, ∑ l : L, net.ptdf b l c * ul.o t c * w l) *
        (netInjection net disp' t s b - netInjection net disp t s b) =
      ∑ l : L, w l * (netFlow net ul disp' t s l - netFlow net ul disp t s l) := by
  have h1 : ∀ b : B, (∑ c : C, ∑ l : L, net.ptdf b l c * ul.o t c * w l) *
      (netInjection net disp' t s b - netInjection net disp t s b) =
      ∑ l : L, ∑ c : C, w l * (net.ptdf b l c * ul.o t c *
        (netInjection net disp' t s b - netInjection net disp t s b)) := fun b ↦ by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm, netFlow_def, netFlow_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [netInjection]; ring

private lemma sum_kappa_mu23_swap
    (disp disp' : MarketDispatch nT S B ΩG ΩD ΩW) (sd : SLADuals nT N S L) (t : Fin nT) (s : S) :
    ∑ b : B, (∑ i : Fin N, net.kappa i * ∑ c : C, ∑ l : L,
        net.ptdf b l c * ul.o t c * (sd.mu2 t s l i - sd.mu3 t s l i)) *
        (netInjection net disp' t s b - netInjection net disp t s b) =
      ∑ i : Fin N, ∑ l : L, net.kappa i * (sd.mu2 t s l i - sd.mu3 t s l i) *
        (netFlow net ul disp' t s l - netFlow net ul disp t s l) := by
  have hS : ∀ b : B, (∑ i : Fin N, net.kappa i * ∑ c : C, ∑ l : L,
        net.ptdf b l c * ul.o t c * (sd.mu2 t s l i - sd.mu3 t s l i)) *
        (netInjection net disp' t s b - netInjection net disp t s b) =
      ∑ i : Fin N, net.kappa i * ((∑ c : C, ∑ l : L, net.ptdf b l c * ul.o t c *
        (sd.mu2 t s l i - sd.mu3 t s l i)) *
        (netInjection net disp' t s b - netInjection net disp t s b)) := fun b ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hS]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum,
    sum_ptdf_mul_netInjection_sub net ul disp disp' t s (fun l ↦ sd.mu2 t s l i - sd.mu3 t s l i),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma lowerLevelObj_sub_le_congDual
    (disp disp' : MarketDispatch nT S B ΩG ΩD ΩW)
    (md : MarketDuals nT S B ΩG ΩD ΩW) (congDual : Fin nT → S → B → ℝ)
    (hKKT : IsMarketKKT net ul disp md congDual)
    (hFeas' : IsLowerLevelBaseFeasible net disp') :
    lowerLevelObj net ul disp' - lowerLevelObj net ul disp ≤
      ∑ t : Fin nT, ∑ s : S, ∑ b : B,
        congDual t s b * (netInjection net disp' t s b - netInjection net disp t s b) := by
  rw [isMarketKKT_iff] at hKKT
  rcases hKKT with
    ⟨hBase, hStatG, hStatD, hStatWS, hStatWC, hGMin, hGMax, hDMin, hDMax, hWCMin, hWCMax⟩
  rw [isLowerLevelBaseFeasible_iff] at hBase hFeas'
  rcases hBase with ⟨hBal, _, _, hWBal, _⟩
  rcases hFeas' with ⟨hBal', hGBnd', hDBnd', hWBal', hWCBnd'⟩
  rw [lowerLevelObj_def, lowerLevelObj_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  have hBalInj : ∀ d : MarketDispatch nT S B ΩG ΩD ΩW,
      (∑ b : B, ((∑ k ∈ net.demAt t s b, d.dem t s b k) - (∑ k ∈ net.genAt t s b, d.gen t s b k) -
        ∑ k ∈ net.windAt t s b, d.pwSch t s b k)) = 0 →
      ∑ b : B, netInjection net d t s b = 0 := fun d h ↦ by
    have : ∑ b : B, netInjection net d t s b = -(∑ b : B,
        ((∑ k ∈ net.demAt t s b, d.dem t s b k) - (∑ k ∈ net.genAt t s b, d.gen t s b k) -
          ∑ k ∈ net.windAt t s b, d.pwSch t s b k)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [netInjection]; ring
    linarith
  have hPiZero : ∑ b : B, (-md.pi t s) *
      (netInjection net disp' t s b - netInjection net disp t s b) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hBalInj disp' (hBal' t s),
      hBalInj disp (hBal t s), sub_self, mul_zero]
  refine (Finset.sum_le_sum fun b _ ↦ (?_ : _ ≤
      (-md.pi t s) * (netInjection net disp' t s b - netInjection net disp t s b) +
      congDual t s b * (netInjection net disp' t s b - netInjection net disp t s b))).trans_eq
    (by rw [Finset.sum_add_distrib, hPiZero, zero_add])
  have hDem : (∑ k ∈ net.demAt t s b, ul.demBidHat t s b k * disp'.dem t s b k) -
      (∑ k ∈ net.demAt t s b, ul.demBidHat t s b k * disp.dem t s b k) ≤
      (md.pi t s - congDual t s b) *
        ∑ k ∈ net.demAt t s b, (disp'.dem t s b k - disp.dem t s b k) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ by
      linarith [box_stationarity_bound (c := -ul.demBidHat t s b k)
        (p := -(md.pi t s - congDual t s b)) (by linarith [hStatD t s b k hk])
        (hDMin t s b k hk).1 (hDMin t s b k hk).2 (hDMax t s b k hk).1 (hDMax t s b k hk).2
        (hDBnd' t s b k hk).1 (hDBnd' t s b k hk).2]
  have hGen : -((∑ k ∈ net.genAt t s b, ul.genCostHat t s b k * disp'.gen t s b k) -
        (∑ k ∈ net.genAt t s b, ul.genCostHat t s b k * disp.gen t s b k)) ≤
      -(md.pi t s - congDual t s b) *
        ∑ k ∈ net.genAt t s b, (disp'.gen t s b k - disp.gen t s b k) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ box_stationarity_bound
      (by linarith [hStatG t s b k hk]) (hGMin t s b k hk).1 (hGMin t s b k hk).2
      (hGMax t s b k hk).1 (hGMax t s b k hk).2 (hGBnd' t s b k hk).1 (hGBnd' t s b k hk).2
  have hWind : -((∑ k ∈ net.windAt t s b, ul.windCostHat t s b k * disp'.pwSch t s b k) -
        (∑ k ∈ net.windAt t s b, ul.windCostHat t s b k * disp.pwSch t s b k)) -
      ((∑ k ∈ net.windAt t s b, net.curtailCost t s b k * disp'.pwCur t s b k) -
       (∑ k ∈ net.windAt t s b, net.curtailCost t s b k * disp.pwCur t s b k)) ≤
      -(md.pi t s - congDual t s b) *
        ∑ k ∈ net.windAt t s b, (disp'.pwSch t s b k - disp.pwSch t s b k) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hC := box_stationarity_bound (c := net.curtailCost t s b k + md.phiWSch t s b k) (p := 0)
      (by linarith [hStatWC t s b k hk]) (hWCMin t s b k hk).1
      (by simpa using (hWCMin t s b k hk).2) (hWCMax t s b k hk).1 (hWCMax t s b k hk).2
      (hWCBnd' t s b k hk).1 (hWCBnd' t s b k hk).2
    have hS : ul.windCostHat t s b k = md.pi t s - congDual t s b - md.phiWSch t s b k := by
      linarith [hStatWS t s b k hk]
    have hwd : disp'.pwSch t s b k - disp.pwSch t s b k =
        -(disp'.pwCur t s b k - disp.pwCur t s b k) := by
      linarith [hWBal t s b k hk, hWBal' t s b k hk]
    have hEq : -(ul.windCostHat t s b k * disp'.pwSch t s b k -
          ul.windCostHat t s b k * disp.pwSch t s b k) -
        (net.curtailCost t s b k * disp'.pwCur t s b k -
          net.curtailCost t s b k * disp.pwCur t s b k) =
        -(md.pi t s - congDual t s b) * (disp'.pwSch t s b k - disp.pwSch t s b k) -
        ((net.curtailCost t s b k + md.phiWSch t s b k) * disp'.pwCur t s b k -
         (net.curtailCost t s b k + md.phiWSch t s b k) * disp.pwCur t s b k) := by
      rw [hS]; linear_combination md.phiWSch t s b k * hwd
    linarith
  have hInj : netInjection net disp' t s b - netInjection net disp t s b =
      (∑ k ∈ net.genAt t s b, (disp'.gen t s b k - disp.gen t s b k)) +
      (∑ k ∈ net.windAt t s b, (disp'.pwSch t s b k - disp.pwSch t s b k)) -
      (∑ k ∈ net.demAt t s b, (disp'.dem t s b k - disp.dem t s b k)) := by
    simp only [netInjection, Finset.sum_sub_distrib]; ring
  rw [hInj]; linarith

private lemma sum_mul_const_add_vec {α β : Type*} [Fintype α] [Fintype β]
    (w : α → β → ℝ) (c : ℝ) (f : α → ℝ) :
    ∑ i : α, ∑ l : β, w i l * (c + f i) =
      c * (∑ i : α, ∑ l : β, w i l) + ∑ i : α, f i * (∑ l : β, w i l) := by
  have h : ∑ i : α, ∑ l : β, w i l * (c + f i) =
      (∑ i : α, ∑ l : β, w i l * c) + ∑ i : α, ∑ l : β, w i l * f i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _
  rw [h]; congr 1
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul, mul_comm]
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul, mul_comm]

private lemma sla_la_dual_cancellation
    (u u' : ℝ) (v v' : Fin N → ℝ) (ε θ muU mu1 : ℝ)
    (muV : Fin N → ℝ) (mu23 : L → Fin N → ℝ) (mu45 : L → ℝ)
    (hu' : 0 ≤ u') (hv' : ∀ i, 0 ≤ v' i)
    (hW' : θ * (N : ℝ) ≤ ε * (N : ℝ) * u' - ∑ i : Fin N, v' i)
    (hStatV : ∀ i, -muV i + mu1 - ∑ l : L, mu23 l i = 0)
    (hStatU : -muU - ε * (N : ℝ) * mu1 + ∑ l : L, ((∑ i : Fin N, mu23 l i) + mu45 l) = 0)
    (hMuU : 0 ≤ muU ∧ u * muU = 0) (hMuV : ∀ i, 0 ≤ muV i ∧ v i * muV i = 0)
    (hMu1 : 0 ≤ mu1 ∧ (-θ * (N : ℝ) + ε * (N : ℝ) * u - ∑ i : Fin N, v i) * mu1 = 0) :
    (∑ i : Fin N, ∑ l : L, mu23 l i * (-(u' - u) + (v' i - v i))) +
    (∑ l : L, mu45 l * (-(u' - u))) ≤ 0 := by
  rw [sum_mul_const_add_vec (fun i l ↦ mu23 l i)]
  have hU : -(u' - u) * (∑ i : Fin N, ∑ l : L, mu23 l i) + ∑ l : L, mu45 l * -(u' - u) =
      -(u' - u) * (muU + ε * (N : ℝ) * mu1) := by
    have hS : (∑ i : Fin N, ∑ l : L, mu23 l i) + ∑ l : L, mu45 l = muU + ε * (N : ℝ) * mu1 := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]; linarith
    rw [← Finset.sum_mul, mul_comm (∑ l, mu45 l), ← mul_add, hS]
  have hV : ∑ i : Fin N, (v' i - v i) * ∑ l : L, mu23 l i =
      (∑ i : Fin N, -(v' i - v i) * muV i) + mu1 * ∑ i : Fin N, (v' i - v i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have : ∑ l : L, mu23 l i = -muV i + mu1 := by linarith [hStatV i]
      rw [this]; ring
  have h1 : -(u' - u) * muU ≤ 0 := by nlinarith [hMuU.1, hMuU.2]
  have h2 : ∑ i : Fin N, -(v' i - v i) * muV i ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ by nlinarith [(hMuV i).1, (hMuV i).2, hv' i]
  have h3 : mu1 * (-ε * (N : ℝ) * (u' - u) + ∑ i : Fin N, (v' i - v i)) ≤ 0 := by
    rw [Finset.sum_sub_distrib]
    have := mul_nonpos_of_nonneg_of_nonpos hMu1.1 (sub_nonpos.mpr hW')
    nlinarith [hMu1.2]
  linarith

/-- Global optimality (KKT sufficiency) for the lower-level SLA market-clearing LP
(`manuscript.tex`, Appendix F.2, eq. `KKT:SLA`): any KKT point `(disp, aux, md, sd)` achieves at
least as much lower-level social welfare as every SLA-feasible dispatch `(disp', aux')`. -/
theorem isKKTSLA_optimal
    (disp disp' : MarketDispatch nT S B ΩG ΩD ΩW) (aux aux' : SLAAuxiliary nT N S)
    (md : MarketDuals nT S B ΩG ΩD ΩW) (sd : SLADuals nT N S L)
    (hKKT : IsKKTSLA net ul disp aux md sd)
    (hFeas' : IsLowerLevelSLAFeasible net ul disp' aux') :
    lowerLevelObj net ul disp' ≤ lowerLevelObj net ul disp := by
  rw [isKKTSLA_iff] at hKKT
  rcases hKKT with ⟨_, hMKT, hStatV, hStatU, hMuU, hMuV, hMu1, hMu2, hMu3, hMu4, hMu5⟩
  rw [isLowerLevelSLAFeasible_iff] at hFeas'
  rcases hFeas' with ⟨hBase', hu', hv', hW', hUp', hLo', hQMax', hQMin'⟩
  have hDiff := lowerLevelObj_sub_le_congDual net ul disp disp' md
    (congestionDualSLA net ul sd) hMKT hBase'
  have hCong : ∑ t : Fin nT, ∑ s : S, ∑ b : B, congestionDualSLA net ul sd t s b *
      (netInjection net disp' t s b - netInjection net disp t s b) ≤ 0 := by
    refine Finset.sum_nonpos fun t _ ↦ Finset.sum_nonpos fun s _ ↦ ?_
    simp_rw [congestionDualSLA_def, add_mul, Finset.sum_add_distrib]
    rw [sum_kappa_mu23_swap, sum_ptdf_mul_netInjection_sub]
    refine (add_le_add (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ ?_)
        (Finset.sum_le_sum fun l _ ↦ ?_)).trans
      (sla_la_dual_cancellation (aux.u t s) (aux'.u t s) (aux.v t s) (aux'.v t s)
        net.riskLevel net.wassRadius (sd.muUMin t s) (sd.mu1 t s) (sd.muVMin t s)
        (fun l i ↦ sd.mu2 t s l i + sd.mu3 t s l i) (fun l ↦ sd.mu4 t s l + sd.mu5 t s l)
        (hu' t s) (hv' t s) (hW' t s)
        (fun i ↦ by rw [Finset.sum_add_distrib]; linarith [hStatV t s i]) ?_
        (hMuU t s) (hMuV t s) (hMu1 t s))
    · have h2 := mul_nonpos_of_nonneg_of_nonpos (hMu2 t s l i).1 (sub_nonpos.mpr (hUp' t s l i))
      have h3 := mul_nonpos_of_nonneg_of_nonpos (hMu3 t s l i).1 (sub_nonpos.mpr (hLo' t s l i))
      nlinarith [(hMu2 t s l i).2, (hMu3 t s l i).2]
    · have h4 := mul_nonpos_of_nonneg_of_nonpos (hMu4 t s l).1 (sub_nonpos.mpr (hQMax' t s l))
      have h5 := mul_nonpos_of_nonneg_of_nonpos (hMu5 t s l).1 (sub_nonpos.mpr (hQMin' t s l))
      nlinarith [(hMu4 t s l).2, (hMu5 t s l).2]
    · have hS : ∑ l : L, ((∑ i : Fin N, (sd.mu2 t s l i + sd.mu3 t s l i)) +
          (sd.mu4 t s l + sd.mu5 t s l)) = ∑ l : L, ((∑ i : Fin N, sd.mu2 t s l i) +
          (∑ i : Fin N, sd.mu3 t s l i) + sd.mu4 t s l + sd.mu5 t s l) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_add_distrib]; ring
      rw [hS]; exact hStatU t s
  linarith

/-- Global optimality (KKT sufficiency) for the lower-level LA market-clearing LP
(`manuscript.tex`, Appendix G.1, eq. `KKT:LA`). -/
theorem isKKTLA_optimal
    (disp disp' : MarketDispatch nT S B ΩG ΩD ΩW) (aux aux' : SLAAuxiliary nT N S)
    (md : MarketDuals nT S B ΩG ΩD ΩW) (sd : SLADuals nT N S L)
    (hKKT : IsKKTLA net ul disp aux md sd)
    (hFeas' : IsLowerLevelLAFeasible net ul disp' aux') :
    lowerLevelObj net ul disp' ≤ lowerLevelObj net ul disp := by
  rw [isKKTLA_iff] at hKKT
  rcases hKKT with ⟨_, hMKT, hStatV, hStatU, hMuU, hMuV, hMu1, hMu2, hMu3⟩
  rw [isLowerLevelLAFeasible_iff] at hFeas'
  rcases hFeas' with ⟨hBase', hu', hv', hW', hUp', hLo'⟩
  have hDiff := lowerLevelObj_sub_le_congDual net ul disp disp' md
    (congestionDualLA net ul sd) hMKT hBase'
  have hCong : ∑ t : Fin nT, ∑ s : S, ∑ b : B, congestionDualLA net ul sd t s b *
      (netInjection net disp' t s b - netInjection net disp t s b) ≤ 0 := by
    refine Finset.sum_nonpos fun t _ ↦ Finset.sum_nonpos fun s _ ↦ ?_
    simp_rw [congestionDualLA_def]; rw [sum_kappa_mu23_swap]
    have hBound : ∑ i : Fin N, ∑ l : L, net.kappa i * (sd.mu2 t s l i - sd.mu3 t s l i) *
          (netFlow net ul disp' t s l - netFlow net ul disp t s l) ≤
        (∑ i : Fin N, ∑ l : L, (sd.mu2 t s l i + sd.mu3 t s l i) *
          (-(aux'.u t s - aux.u t s) + (aux'.v t s i - aux.v t s i))) +
        ∑ _l : L, (0 : ℝ) * -(aux'.u t s - aux.u t s) := by
      simp only [zero_mul, Finset.sum_const_zero, add_zero]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
      have h2 := mul_nonpos_of_nonneg_of_nonpos (hMu2 t s l i).1 (sub_nonpos.mpr (hUp' t s l i))
      have h3 := mul_nonpos_of_nonneg_of_nonpos (hMu3 t s l i).1 (sub_nonpos.mpr (hLo' t s l i))
      nlinarith [(hMu2 t s l i).2, (hMu3 t s l i).2]
    exact hBound.trans (sla_la_dual_cancellation (aux.u t s) (aux'.u t s) (aux.v t s) (aux'.v t s)
      net.riskLevel net.wassRadius (sd.muUMin t s) (sd.mu1 t s) (sd.muVMin t s)
      (fun l i ↦ sd.mu2 t s l i + sd.mu3 t s l i) (fun _ ↦ 0) (hu' t s) (hv' t s) (hW' t s)
      (fun i ↦ by rw [Finset.sum_add_distrib]; linarith [hStatV t s i])
      (by simp only [add_zero]; exact hStatU t s) (hMuU t s) (hMuV t s) (hMu1 t s))
  linarith

/-- Global optimality (KKT sufficiency) for the lower-level W-CVaR market-clearing LP
(`manuscript.tex`, Appendix G.2, eq. `KKT:WCVAR`). -/
theorem isKKTWCVaR_optimal
    (disp disp' : MarketDispatch nT S B ΩG ΩD ΩW) (aux aux' : WCVaRAuxiliary nT N S)
    (md : MarketDuals nT S B ΩG ΩD ΩW) (wd : WCVaRDuals nT N S L)
    (hε : 0 < net.riskLevel) (hN : 0 < N)
    (hKKT : IsKKTWCVaR net ul disp aux md wd)
    (hFeas' : IsLowerLevelWCVaRFeasible net ul disp' aux') :
    lowerLevelObj net ul disp' ≤ lowerLevelObj net ul disp := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [isKKTWCVaR_iff] at hKKT
  rcases hKKT with ⟨_, hMKT, hStatAlpha, hStatBeta, hStatTau, hMuA, hMu1, hMu2, hMu3, hMu4, hMu5⟩
  rw [isLowerLevelWCVaRFeasible_iff] at hFeas'
  rcases hFeas' with ⟨hBase', hAlpha', hBudg', hUp', hLo', hBMax', hBMin'⟩
  have hDiff := lowerLevelObj_sub_le_congDual net ul disp disp' md
    (congestionDualWCVaR net ul wd) hMKT hBase'
  have hCong : ∑ t : Fin nT, ∑ s : S, ∑ b : B, congestionDualWCVaR net ul wd t s b *
      (netInjection net disp' t s b - netInjection net disp t s b) ≤ 0 := by
    refine Finset.sum_nonpos fun t _ ↦ Finset.sum_nonpos fun s _ ↦ ?_
    have hSwap : ∑ b : B, congestionDualWCVaR net ul wd t s b *
        (netInjection net disp' t s b - netInjection net disp t s b) =
        ∑ i : Fin N, ∑ l : L, (net.wMax t s l * wd.mu2 t s l i - net.wMin t s l * wd.mu3 t s l i) *
          (netFlow net ul disp' t s l - netFlow net ul disp t s l) := by
      simp_rw [congestionDualWCVaR_def]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ sum_ptdf_mul_netInjection_sub net ul disp disp' t s
        (fun l ↦ net.wMax t s l * wd.mu2 t s l i - net.wMin t s l * wd.mu3 t s l i)
    rw [hSwap]
    have hTerm : ∑ i : Fin N, ∑ l : L,
        (net.wMax t s l * wd.mu2 t s l i - net.wMin t s l * wd.mu3 t s l i) *
          (netFlow net ul disp' t s l - netFlow net ul disp t s l) ≤
        ∑ i : Fin N, ∑ l : L, (wd.mu2 t s l i + wd.mu3 t s l i) *
          ((aux'.tau t s - aux.tau t s) + (aux'.alpha t s i - aux.alpha t s i)) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ by
        have h2 := mul_nonpos_of_nonneg_of_nonpos (hMu2 t s l i).1 (sub_nonpos.mpr (hUp' t s l i))
        have h3 := mul_nonpos_of_nonneg_of_nonpos (hMu3 t s l i).1 (sub_nonpos.mpr (hLo' t s l i))
        nlinarith [(hMu2 t s l i).2, (hMu3 t s l i).2]
    have hBeta : 0 ≤ (net.wassRadius / net.riskLevel) * wd.mu1 t s *
        (aux'.beta t s - aux.beta t s) := by
      have hB : ∑ l : L, (wd.mu4 t s l + wd.mu5 t s l) =
          (net.wassRadius / net.riskLevel) * wd.mu1 t s := by linarith [hStatBeta t s]
      rw [← hB, Finset.sum_mul]
      exact Finset.sum_nonneg fun l _ ↦ by
        have h4 := mul_nonpos_of_nonneg_of_nonpos (hMu4 t s l).1 (hBMax' t s l)
        have h5 := mul_nonpos_of_nonneg_of_nonpos (hMu5 t s l).1 (hBMin' t s l)
        nlinarith [(hMu4 t s l).2, (hMu5 t s l).2]
    have hT : ∑ i : Fin N, ∑ l : L, (wd.mu2 t s l i + wd.mu3 t s l i) = wd.mu1 t s := by
      linarith [hStatTau t s]
    have hA : ∑ i : Fin N, (aux'.alpha t s i - aux.alpha t s i) *
          ∑ l : L, (wd.mu2 t s l i + wd.mu3 t s l i) =
        (∑ i : Fin N, -(aux'.alpha t s i - aux.alpha t s i) * wd.muAlphaMin t s i) +
        (net.riskLevel * (N : ℝ))⁻¹ * wd.mu1 t s *
          ∑ i : Fin N, (aux'.alpha t s i - aux.alpha t s i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        have : ∑ l : L, (wd.mu2 t s l i + wd.mu3 t s l i) =
            -wd.muAlphaMin t s i + (net.riskLevel * (N : ℝ))⁻¹ * wd.mu1 t s := by
          linarith [hStatAlpha t s i]
        rw [this]; ring
    have hATerm : ∑ i : Fin N, -(aux'.alpha t s i - aux.alpha t s i) * wd.muAlphaMin t s i ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ by nlinarith [(hMuA t s i).1, (hMuA t s i).2, hAlpha' t s i]
    have h1Term : wd.mu1 t s * ((aux'.tau t s - aux.tau t s) +
          (net.wassRadius / net.riskLevel) * (aux'.beta t s - aux.beta t s) +
          (net.riskLevel * (N : ℝ))⁻¹ * ∑ i : Fin N, (aux'.alpha t s i - aux.alpha t s i)) ≤ 0 := by
      have hF : (aux'.tau t s - aux.tau t s) +
            (net.wassRadius / net.riskLevel) * (aux'.beta t s - aux.beta t s) +
            (net.riskLevel * (N : ℝ))⁻¹ * ∑ i : Fin N, (aux'.alpha t s i - aux.alpha t s i) =
          (aux'.tau t s + (net.riskLevel)⁻¹ *
            (net.wassRadius * aux'.beta t s + (N : ℝ)⁻¹ * ∑ i : Fin N, aux'.alpha t s i)) +
          (-(aux.tau t s + (net.riskLevel)⁻¹ *
            (net.wassRadius * aux.beta t s + (N : ℝ)⁻¹ * ∑ i : Fin N, aux.alpha t s i))) := by
        rw [Finset.sum_sub_distrib]; field_simp [hε.ne', hNpos.ne']; ring
      rw [hF, mul_add]
      have := mul_nonpos_of_nonneg_of_nonpos (hMu1 t s).1 (hBudg' t s)
      linarith [(hMu1 t s).2]
    rw [sum_mul_const_add_vec (fun i l ↦ wd.mu2 t s l i + wd.mu3 t s l i), hT, hA] at hTerm
    linarith
  linarith

end KKTSufficiency

/-! ### Merchandising Surplus Identities and Single-Level Revenue Adequacy -/

section MerchandisingSurplus

variable {nT N : ℕ} {S B L C ΩG ΩD ΩW : Type*}
variable [Fintype S] [Fintype B] [Fintype L] [Fintype C]
variable (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
variable (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)
variable (disp : MarketDispatch nT S B ΩG ΩD ΩW)

/-- Consumer LMP payment identity (`manuscript.tex`, eq. `eq:ms1`). -/
theorem lmp_mul_dem_eq
    (md : MarketDuals nT S B ΩG ΩD ΩW) (congDual : Fin nT → S → B → ℝ)
    (hKKT : IsMarketKKT net ul disp md congDual) (hBids : HasActualBids net ul)
    {t : Fin nT} {s : S} {b : B} {k : ΩD} (hk : k ∈ net.demAt t s b) :
    lmp md.pi congDual t s b * disp.dem t s b k =
      -busVolumetricTariff net ul t b * disp.dem t s b k +
      net.demBid t s b k * disp.dem t s b k -
      md.phiDMax t s b k * net.dMax t s b k + md.phiDMin t s b k * net.dMin t s b k := by
  rw [isMarketKKT_iff] at hKKT; rw [hasActualBids_iff] at hBids; rw [lmp_def]
  have h1 : md.pi t s - congDual t s b =
      ul.demBidHat t s b k - md.phiDMax t s b k + md.phiDMin t s b k := by
    linarith [hKKT.2.2.1 t s b k hk]
  rw [h1, hBids.1 t s b k hk]
  linear_combination (hKKT.2.2.2.2.2.2.2.2.1 t s b k hk).2 + (hKKT.2.2.2.2.2.2.2.1 t s b k hk).2

/-- Generator LMP revenue identity (`manuscript.tex`, eq. `eq:ms2`). -/
theorem lmp_mul_gen_eq
    (md : MarketDuals nT S B ΩG ΩD ΩW) (congDual : Fin nT → S → B → ℝ)
    (hKKT : IsMarketKKT net ul disp md congDual) (hBids : HasActualBids net ul)
    {t : Fin nT} {s : S} {b : B} {k : ΩG} (hk : k ∈ net.genAt t s b) :
    lmp md.pi congDual t s b * disp.gen t s b k =
      busVolumetricTariff net ul t b * disp.gen t s b k +
      net.genCost t s b k * disp.gen t s b k +
      md.phiGMax t s b k * net.gMax t s b k - md.phiGMin t s b k * net.gMin t s b k := by
  rw [isMarketKKT_iff] at hKKT; rw [hasActualBids_iff] at hBids; rw [lmp_def]
  have h1 : md.pi t s - congDual t s b =
      ul.genCostHat t s b k + md.phiGMax t s b k - md.phiGMin t s b k := by
    linarith [hKKT.2.1 t s b k hk]
  rw [h1, hBids.2.1 t s b k hk]
  linear_combination -(hKKT.2.2.2.2.2.2.1 t s b k hk).2 - (hKKT.2.2.2.2.2.1 t s b k hk).2

/-- Wind farm LMP revenue identity (`manuscript.tex`, eq. `eq:ms3`). -/
theorem lmp_mul_pwSch_eq
    (md : MarketDuals nT S B ΩG ΩD ΩW) (congDual : Fin nT → S → B → ℝ)
    (hKKT : IsMarketKKT net ul disp md congDual) (hBids : HasActualBids net ul)
    {t : Fin nT} {s : S} {b : B} {k : ΩW} (hk : k ∈ net.windAt t s b) :
    lmp md.pi congDual t s b * disp.pwSch t s b k =
      busVolumetricTariff net ul t b * disp.pwSch t s b k +
      md.phiWSch t s b k * net.pwFore t s b k +
      md.phiWCurMax t s b k * net.pwFore t s b k +
      net.curtailCost t s b k * disp.pwCur t s b k := by
  rw [isMarketKKT_iff] at hKKT; rw [hasActualBids_iff] at hBids; rw [lmp_def]
  have hWBal := ((isLowerLevelBaseFeasible_iff net disp).mp hKKT.1).2.2.2.1 t s b k hk
  have h1 : md.pi t s - congDual t s b = ul.windCostHat t s b k + md.phiWSch t s b k := by
    linarith [hKKT.2.2.2.1 t s b k hk]
  rw [h1, hBids.2.2 t s b k hk]
  linear_combination md.phiWSch t s b k * hWBal - disp.pwCur t s b k * hKKT.2.2.2.2.1 t s b k hk -
    (hKKT.2.2.2.2.2.2.2.2.2.2 t s b k hk).2 - (hKKT.2.2.2.2.2.2.2.2.2.1 t s b k hk).2

private lemma volumetricRevenue_eq_busVolumetricTariff_sum (t : Fin nT) :
    volumetricRevenue net ul disp t =
      net.scaleFactor * ∑ s : S, ∑ b : B,
        busVolumetricTariff net ul t b *
          ((∑ k ∈ net.genAt t s b, disp.gen t s b k) +
           (∑ k ∈ net.demAt t s b, disp.dem t s b k) +
           (∑ k ∈ net.windAt t s b, disp.pwSch t s b k)) := by
  rw [volumetricRevenue_def]
  simp_rw [volumetricRevenueR_def, volumetricRevenueP_def, ← Finset.mul_sum]
  rw [← mul_add]; congr 1
  rw [Finset.sum_comm (s := net.linesR), Finset.sum_comm (s := net.linesP),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm (s := net.linesR), Finset.sum_comm (s := net.linesP),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [busVolumetricTariff_def, add_mul, Finset.sum_mul, Finset.sum_mul]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm

/-- Exact offset proposition (`manuscript.tex`, Appendix F.3): `MS_t + VC_t` equals
`grossMerchandisingSurplus_t`, invariant across congestion duals (SLA, LA, W-CVaR). -/
theorem merchandisingSurplus_add_volumetricRevenue_eq_gross
    (md : MarketDuals nT S B ΩG ΩD ΩW) (congDual : Fin nT → S → B → ℝ)
    (hKKT : IsMarketKKT net ul disp md congDual) (hBids : HasActualBids net ul) (t : Fin nT) :
    merchandisingSurplus net disp (lmp md.pi congDual) t + volumetricRevenue net ul disp t =
      grossMerchandisingSurplus net disp md t := by
  rw [merchandisingSurplus_def, volumetricRevenue_eq_busVolumetricTariff_sum,
    grossMerchandisingSurplus_def, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hD : ∑ k ∈ net.demAt t s b, lmp md.pi congDual t s b * disp.dem t s b k =
      -busVolumetricTariff net ul t b * (∑ k ∈ net.demAt t s b, disp.dem t s b k) +
      ∑ k ∈ net.demAt t s b, (net.demBid t s b k * disp.dem t s b k -
        md.phiDMax t s b k * net.dMax t s b k + md.phiDMin t s b k * net.dMin t s b k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [lmp_mul_dem_eq net ul disp md congDual hKKT hBids hk]; ring
  have hG : ∑ k ∈ net.genAt t s b, lmp md.pi congDual t s b * disp.gen t s b k =
      busVolumetricTariff net ul t b * (∑ k ∈ net.genAt t s b, disp.gen t s b k) +
      ∑ k ∈ net.genAt t s b, (net.genCost t s b k * disp.gen t s b k +
        md.phiGMax t s b k * net.gMax t s b k - md.phiGMin t s b k * net.gMin t s b k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [lmp_mul_gen_eq net ul disp md congDual hKKT hBids hk]; ring
  have hW : ∑ k ∈ net.windAt t s b, lmp md.pi congDual t s b * disp.pwSch t s b k =
      busVolumetricTariff net ul t b * (∑ k ∈ net.windAt t s b, disp.pwSch t s b k) +
      ∑ k ∈ net.windAt t s b, (md.phiWSch t s b k * net.pwFore t s b k +
        md.phiWCurMax t s b k * net.pwFore t s b k +
        net.curtailCost t s b k * disp.pwCur t s b k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [lmp_mul_pwSch_eq net ul disp md congDual hKKT hBids hk]; ring
  rw [hD, hG, hW]; ring

/-- Merchandising surplus equals gross merchandising surplus minus volumetric charge revenue. -/
theorem merchandisingSurplus_eq_gross_sub_volumetricRevenue
    (md : MarketDuals nT S B ΩG ΩD ΩW) (congDual : Fin nT → S → B → ℝ)
    (hKKT : IsMarketKKT net ul disp md congDual) (hBids : HasActualBids net ul) (t : Fin nT) :
    merchandisingSurplus net disp (lmp md.pi congDual) t =
      grossMerchandisingSurplus net disp md t - volumetricRevenue net ul disp t :=
  eq_sub_of_add_eq (merchandisingSurplus_add_volumetricRevenue_eq_gross net ul disp md
    congDual hKKT hBids t)

/-- Non-negative volumetric revenue weakly reduces merchandising surplus relative to gross. -/
theorem merchandisingSurplus_le_gross_of_nonneg
    (md : MarketDuals nT S B ΩG ΩD ΩW) (congDual : Fin nT → S → B → ℝ)
    (hKKT : IsMarketKKT net ul disp md congDual) (hBids : HasActualBids net ul) (t : Fin nT)
    (hVC : 0 ≤ volumetricRevenue net ul disp t) :
    merchandisingSurplus net disp (lmp md.pi congDual) t ≤
      grossMerchandisingSurplus net disp md t := by
  linarith [merchandisingSurplus_add_volumetricRevenue_eq_gross net ul disp md
    congDual hKKT hBids t]

/-- Non-negativity of volumetric network charge revenue. -/
theorem volumetricRevenue_nonneg (t : Fin nT)
    (hPsi : 0 ≤ net.scaleFactor) (hTauV : ∀ l, 0 ≤ ul.tauV l)
    (hZR : ∀ l, 0 ≤ ul.zR t l) (hZP : ∀ l m, 0 ≤ ul.zP t l m)
    (hAlloc : ∀ l b, 0 ≤ net.allocFactor l b)
    (hGen : ∀ s b, ∀ k ∈ net.genAt t s b, 0 ≤ disp.gen t s b k)
    (hDem : ∀ s b, ∀ k ∈ net.demAt t s b, 0 ≤ disp.dem t s b k)
    (hWind : ∀ s b, ∀ k ∈ net.windAt t s b, 0 ≤ disp.pwSch t s b k) :
    0 ≤ volumetricRevenue net ul disp t := by
  rw [volumetricRevenue_eq_busVolumetricTariff_sum]
  refine mul_nonneg hPsi (Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun b _ ↦ mul_nonneg ?_ ?_)
  · rw [busVolumetricTariff_def]
    exact add_nonneg
      (Finset.sum_nonneg fun l _ ↦ mul_nonneg (mul_nonneg (hZR l) (hTauV l)) (hAlloc l b))
      (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun m _ ↦
        mul_nonneg (mul_nonneg (hZP l m) (hTauV l)) (hAlloc l b))
  · exact add_nonneg (add_nonneg (Finset.sum_nonneg fun k hk ↦ hGen s b k hk)
      (Finset.sum_nonneg fun k hk ↦ hDem s b k hk)) (Finset.sum_nonneg fun k hk ↦ hWind s b k hk)

/-- Merchandising surplus under the SLA KKT system eliminates `Λ^{SLA}` into the single-level
formula `grossMerchandisingSurplus - volumetricRevenue` (`manuscript.tex`, Appendix F.3). -/
theorem merchandisingSurplus_sla_eq
    (aux : SLAAuxiliary nT N S) (md : MarketDuals nT S B ΩG ΩD ΩW) (sd : SLADuals nT N S L)
    (hKKT : IsKKTSLA net ul disp aux md sd) (hBids : HasActualBids net ul) (t : Fin nT) :
    merchandisingSurplus net disp (lmp md.pi (congestionDualSLA net ul sd)) t =
      grossMerchandisingSurplus net disp md t - volumetricRevenue net ul disp t :=
  merchandisingSurplus_eq_gross_sub_volumetricRevenue net ul disp md (congestionDualSLA net ul sd)
    ((isKKTSLA_iff net ul disp aux md sd).mp hKKT).2.1 hBids t

/-- Merchandising surplus under the LA KKT system eliminates `Λ^{LA}` into the exact same
single-level formula as under SLA (`manuscript.tex`, Appendix G.1, line 1405). -/
theorem merchandisingSurplus_la_eq
    (aux : SLAAuxiliary nT N S) (md : MarketDuals nT S B ΩG ΩD ΩW) (sd : SLADuals nT N S L)
    (hKKT : IsKKTLA net ul disp aux md sd) (hBids : HasActualBids net ul) (t : Fin nT) :
    merchandisingSurplus net disp (lmp md.pi (congestionDualLA net ul sd)) t =
      grossMerchandisingSurplus net disp md t - volumetricRevenue net ul disp t :=
  merchandisingSurplus_eq_gross_sub_volumetricRevenue net ul disp md (congestionDualLA net ul sd)
    ((isKKTLA_iff net ul disp aux md sd).mp hKKT).2.1 hBids t

/-- Merchandising surplus under the W-CVaR KKT system eliminates `Λ^{WCVaR}` into the exact same
single-level formula as under SLA (`manuscript.tex`, Appendix G.2, line 1495). -/
theorem merchandisingSurplus_wcvar_eq
    (aux : WCVaRAuxiliary nT N S) (md : MarketDuals nT S B ΩG ΩD ΩW) (wd : WCVaRDuals nT N S L)
    (hKKT : IsKKTWCVaR net ul disp aux md wd) (hBids : HasActualBids net ul) (t : Fin nT) :
    merchandisingSurplus net disp (lmp md.pi (congestionDualWCVaR net ul wd)) t =
      grossMerchandisingSurplus net disp md t - volumetricRevenue net ul disp t :=
  merchandisingSurplus_eq_gross_sub_volumetricRevenue net ul disp md (congestionDualWCVaR net ul wd)
    ((isKKTWCVaR_iff net ul disp aux md wd).mp hKKT).2.1 hBids t

/-- Exact equivalence between bilevel revenue adequacy (`eq:upperl`) and its single-level
reformulation (`eq:MIQCPSLAg`). -/
theorem revenueAdequacy_iff_singleLevel
    (md : MarketDuals nT S B ΩG ΩD ΩW) (congDual : Fin nT → S → B → ℝ)
    (hKKT : IsMarketKKT net ul disp md congDual) (hBids : HasActualBids net ul) :
    (0 ≤ ∑ t : Fin nT, discountFactor net.discountRate t *
      (merchandisingSurplus net disp (lmp md.pi congDual) t +
        volumetricRevenue net ul disp t + capacityRevenue net ul t -
        investmentCost net ul t)) ↔
    (0 ≤ ∑ t : Fin nT, discountFactor net.discountRate t *
      (grossMerchandisingSurplus net disp md t + capacityRevenue net ul t -
        investmentCost net ul t)) := by
  simp_rw [merchandisingSurplus_add_volumetricRevenue_eq_gross net ul disp md congDual hKKT hBids]

end MerchandisingSurplus

/-! ### Big-M Complementarity Erratum Disproof and Repair -/

section ComplementarityErratum

/-- Disproof of the literal sign-reversed Big-M complementarity inequality `b ≥ M * (1 - u)` in
Appendix F.3: `(a, b, u, M) = (1, 1, 1, 2)` satisfies all stated inequalities with `a * b ≠ 0`. -/
theorem erratum_complementarity_bigM_sign_disproof :
    ∃ a b u M : ℝ, 0 < M ∧ Optimization.IsBinary u ∧ 0 ≤ a ∧ 0 ≤ b ∧
      a ≤ M * u ∧ M * (1 - u) ≤ b ∧ a * b ≠ 0 :=
  ⟨1, 1, 1, 2, by norm_num, Optimization.isBinary_one, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Exact bounded complementarity equivalence for the repaired Fortuny-Amat–McCarl Big-M system
`0 ≤ a`, `0 ≤ b`, `a ≤ M * u`, `b ≤ M * (1 - u)` (`Optimization.SatisfiesComplBigM`). -/
theorem complementarity_bigM_repair_iff {M a b : ℝ} (hM : 0 ≤ M) :
    (∃ u : ℝ, Optimization.IsBinary u ∧ Optimization.SatisfiesComplBigM M M a b u) ↔
      0 ≤ a ∧ 0 ≤ b ∧ a ≤ M ∧ b ≤ M ∧ a * b = 0 :=
  Optimization.exists_isBinary_satisfiesComplBigM_iff hM hM

end ComplementarityErratum

/-! ### Exact Big-M Bilinear Product Linearizations -/

section BilinearLinearizations

open PaperLib

variable {nT N : ℕ} {S B L C ΩG ΩD ΩW : Type*}
variable [Fintype S] [Fintype B] [Fintype L] [Fintype C]
variable (net : TransmissionNetwork nT N S B L C ΩG ΩD ΩW)
variable (ul : UpperLevelDecision nT S B L C ΩG ΩD ΩW)

/-- Exact Big-M linearization of `congestionDualSLA` (`eq:Xi_SLA_original` = `eq:SLAterm`) via
canonical `Optimization.IsGloverProd` (`linearization:o`). -/
theorem congestionDualSLA_eq_linearized
    (sd : SLADuals nT N S L) (M : ℝ)
    (η2 η3 : Fin nT → S → L → C → Fin N → ℝ) (η4 η5 : Fin nT → S → L → C → ℝ)
    (t : Fin nT) (s : S) (b : B) (ho : ∀ c, Optimization.IsBinary (ul.o t c))
    (hη2 : ∀ l c i, Optimization.IsGloverProd 0 M (ul.o t c) (sd.mu2 t s l i) (η2 t s l c i))
    (hη3 : ∀ l c i, Optimization.IsGloverProd 0 M (ul.o t c) (sd.mu3 t s l i) (η3 t s l c i))
    (hη4 : ∀ l c, Optimization.IsGloverProd 0 M (ul.o t c) (sd.mu4 t s l) (η4 t s l c))
    (hη5 : ∀ l c, Optimization.IsGloverProd 0 M (ul.o t c) (sd.mu5 t s l) (η5 t s l c)) :
    congestionDualSLA net ul sd t s b =
      (∑ i : Fin N, net.kappa i * ∑ c : C, ∑ l : L,
        net.ptdf b l c * (η2 t s l c i - η3 t s l c i)) +
      (∑ c : C, ∑ l : L, net.ptdf b l c * (η4 t s l c - η5 t s l c)) := by
  rw [congestionDualSLA_def]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [(hη2 l c i).eq_mul ((Optimization.isBinary_iff _).mp (ho c)),
      (hη3 l c i).eq_mul ((Optimization.isBinary_iff _).mp (ho c))]; ring
  · refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [(hη4 l c).eq_mul ((Optimization.isBinary_iff _).mp (ho c)),
      (hη5 l c).eq_mul ((Optimization.isBinary_iff _).mp (ho c))]; ring

/-- Exact Big-M linearization of `congestionDualLA` (`eq:Xi_LA_original` = `eq:LAterm_updated`)
via canonical `Optimization.IsGloverProd`. -/
theorem congestionDualLA_eq_linearized
    (sd : SLADuals nT N S L) (M : ℝ) (η2 η3 : Fin nT → S → L → C → Fin N → ℝ)
    (t : Fin nT) (s : S) (b : B) (ho : ∀ c, Optimization.IsBinary (ul.o t c))
    (hη2 : ∀ l c i, Optimization.IsGloverProd 0 M (ul.o t c) (sd.mu2 t s l i) (η2 t s l c i))
    (hη3 : ∀ l c i, Optimization.IsGloverProd 0 M (ul.o t c) (sd.mu3 t s l i) (η3 t s l c i)) :
    congestionDualLA net ul sd t s b =
      ∑ i : Fin N, net.kappa i * ∑ c : C, ∑ l : L,
        net.ptdf b l c * (η2 t s l c i - η3 t s l c i) := by
  rw [congestionDualLA_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [(hη2 l c i).eq_mul ((Optimization.isBinary_iff _).mp (ho c)),
    (hη3 l c i).eq_mul ((Optimization.isBinary_iff _).mp (ho c))]; ring

/-- Exact Big-M linearization of `congestionDualWCVaR` (`eq:WCVARterm`) via canonical
`Optimization.IsGloverProd`. -/
theorem congestionDualWCVaR_eq_linearized
    (wd : WCVaRDuals nT N S L) (M : ℝ) (η2 η3 : Fin nT → S → L → C → Fin N → ℝ)
    (t : Fin nT) (s : S) (b : B) (ho : ∀ c, Optimization.IsBinary (ul.o t c))
    (hη2 : ∀ l c i, Optimization.IsGloverProd 0 M (ul.o t c) (wd.mu2 t s l i) (η2 t s l c i))
    (hη3 : ∀ l c i, Optimization.IsGloverProd 0 M (ul.o t c) (wd.mu3 t s l i) (η3 t s l c i)) :
    congestionDualWCVaR net ul wd t s b =
      ∑ i : Fin N, ∑ c : C, ∑ l : L,
        net.ptdf b l c * (net.wMax t s l * η2 t s l c i - net.wMin t s l * η3 t s l c i) := by
  rw [congestionDualWCVaR_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun l _ ↦ ?_
  rw [(hη2 l c i).eq_mul ((Optimization.isBinary_iff _).mp (ho c)),
    (hη3 l c i).eq_mul ((Optimization.isBinary_iff _).mp (ho c))]; ring

/-- Exact Big-M linearization of scheduled line flow `netFlow` (`eq:Xi` = `eq:SLAXiterm`) via
canonical `Optimization.IsGloverProd` (`linearization:ogwd`). -/
theorem netFlow_eq_linearized
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (M : ℝ)
    (ηg : Fin nT → S → B → ΩG → C → ℝ)
    (ηw : Fin nT → S → B → ΩW → C → ℝ) (ηd : Fin nT → S → B → ΩD → C → ℝ)
    (t : Fin nT) (s : S) (l : L) (ho : ∀ c, Optimization.IsBinary (ul.o t c))
    (hηg : ∀ b c, ∀ k ∈ net.genAt t s b,
      Optimization.IsGloverProd 0 M (ul.o t c) (disp.gen t s b k) (ηg t s b k c))
    (hηw : ∀ b c, ∀ k ∈ net.windAt t s b,
      Optimization.IsGloverProd 0 M (ul.o t c) (disp.pwSch t s b k) (ηw t s b k c))
    (hηd : ∀ b c, ∀ k ∈ net.demAt t s b,
      Optimization.IsGloverProd 0 M (ul.o t c) (disp.dem t s b k) (ηd t s b k c)) :
    netFlow net ul disp t s l =
      ∑ c : C, ∑ b : B,
        ((∑ k ∈ net.genAt t s b, net.ptdf b l c * ηg t s b k c) +
         (∑ k ∈ net.windAt t s b, net.ptdf b l c * ηw t s b k c) -
         (∑ k ∈ net.demAt t s b, net.ptdf b l c * ηd t s b k c)) := by
  rw [netFlow_def]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [(hηg b c k hk).eq_mul ((Optimization.isBinary_iff _).mp (ho c))]; ring
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [(hηw b c k hk).eq_mul ((Optimization.isBinary_iff _).mp (ho c))]; ring
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [(hηd b c k hk).eq_mul ((Optimization.isBinary_iff _).mp (ho c))]; ring

/-- Exact Big-M linearization of `busVolumetricTariff`
(`eq:upperb`–`eq:upperd` ↔ `eq:MIQCPSLAb`–`eq:MIQCPSLAd`) via canonical
`Optimization.IsGloverProd` (`linearization:tau`). -/
theorem busVolumetricTariff_eq_linearized
    (M : ℝ) (ηR : Fin nT → L → ℝ) (ηP : Fin nT → L → ℕ → ℝ) (t : Fin nT) (b : B)
    (hzR : ∀ l ∈ net.linesR, Optimization.IsBinary (ul.zR t l))
    (hzP : ∀ l ∈ net.linesP, ∀ m ∈ net.circuitCounts, Optimization.IsBinary (ul.zP t l m))
    (hηR : ∀ l ∈ net.linesR,
      Optimization.IsGloverProd 0 M (ul.zR t l) (ul.tauV l) (ηR t l))
    (hηP : ∀ l ∈ net.linesP, ∀ m ∈ net.circuitCounts,
      Optimization.IsGloverProd 0 M (ul.zP t l m) (ul.tauV l) (ηP t l m)) :
    busVolumetricTariff net ul t b =
      (∑ l ∈ net.linesR, ηR t l * net.allocFactor l b) +
      (∑ l ∈ net.linesP, ∑ m ∈ net.circuitCounts, ηP t l m * net.allocFactor l b) := by
  rw [busVolumetricTariff_def]; congr 1
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [(hηR l hl).eq_mul ((Optimization.isBinary_iff _).mp (hzR l hl))]
  · refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun m hm ↦ ?_
    rw [(hηP l hl m hm).eq_mul ((Optimization.isBinary_iff _).mp (hzP l hl m hm))]

/-- Exact Big-M reformulation of `volumetricRevenueR` (`eq:upperg` ↔ `eq:MIQCPSLAe`) via
canonical `Optimization.IsGloverProd`. -/
theorem volumetricRevenueR_eq_linearized
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (M : ℝ) (ηR : Fin nT → L → ℝ) (t : Fin nT) (l : L)
    (hzR : Optimization.IsBinary (ul.zR t l))
    (hηR : Optimization.IsGloverProd 0 M (ul.zR t l) (ul.tauV l) (ηR t l)) :
    volumetricRevenueR net ul disp t l =
      net.scaleFactor * ∑ s : S, ∑ b : B,
        ((∑ k ∈ net.genAt t s b, net.allocFactor l b * ηR t l * disp.gen t s b k) +
         (∑ k ∈ net.demAt t s b, net.allocFactor l b * ηR t l * disp.dem t s b k) +
         (∑ k ∈ net.windAt t s b, net.allocFactor l b * ηR t l * disp.pwSch t s b k)) := by
  have eR := hηR.eq_mul ((Optimization.isBinary_iff _).mp hzR)
  rw [volumetricRevenueR_def]; congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [eR, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; congr 1
  · congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact Big-M reformulation of `volumetricRevenueP` (`eq:upperh` ↔ `eq:MIQCPSLAf`) via
canonical `Optimization.IsGloverProd`. -/
theorem volumetricRevenueP_eq_linearized
    (disp : MarketDispatch nT S B ΩG ΩD ΩW) (M : ℝ) (ηP : Fin nT → L → ℕ → ℝ) (t : Fin nT) (l : L)
    (hzP : ∀ m ∈ net.circuitCounts, Optimization.IsBinary (ul.zP t l m))
    (hηP : ∀ m ∈ net.circuitCounts,
      Optimization.IsGloverProd 0 M (ul.zP t l m) (ul.tauV l) (ηP t l m)) :
    volumetricRevenueP net ul disp t l =
      net.scaleFactor * ∑ s : S, ∑ b : B, ∑ m ∈ net.circuitCounts,
        ((∑ k ∈ net.genAt t s b, net.allocFactor l b * ηP t l m * disp.gen t s b k) +
         (∑ k ∈ net.demAt t s b, net.allocFactor l b * ηP t l m * disp.dem t s b k) +
         (∑ k ∈ net.windAt t s b, net.allocFactor l b * ηP t l m * disp.pwSch t s b k)) := by
  rw [volumetricRevenueP_def]; congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun m hm ↦ ?_
  have eP := (hηP m hm).eq_mul ((Optimization.isBinary_iff _).mp (hzP m hm))
  rw [eP, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; congr 1
  · congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

end BilinearLinearizations

/-! ### Concrete Joint Non-Vacuity Witness for Bilevel TEP under SLA -/

section NonVacuityWitness

/-- Concrete nontrivial 2-bus, 1-line, 1-period, 1-scenario, 1-configuration, 2-sample joint
non-vacuity witness for the bilevel TEP model under SLA: with a generator and wind farm at bus 0,
a consumer at bus 1, positive reconductoring investment (`b^R = 1, z^R = 1`), and positive
volumetric tariff (`τ^V = 2`), all upper-level logical feasibility, actual-bid, and lower-level
SLA KKT conditions hold jointly with strictly positive volumetric revenue, strict
merchandising-surplus reduction, and strict revenue adequacy. -/
theorem bilevelTEP_sla_nonvacuous_witness :
    ∃ (net : TransmissionNetwork 1 2 Unit (Fin 2) (Fin 1) Unit Unit Unit Unit)
      (ul : UpperLevelDecision 1 Unit (Fin 2) (Fin 1) Unit Unit Unit Unit)
      (disp : MarketDispatch 1 Unit (Fin 2) Unit Unit Unit)
      (aux : SLAAuxiliary 1 2 Unit)
      (md : MarketDuals 1 Unit (Fin 2) Unit Unit Unit)
      (sd : SLADuals 1 2 Unit (Fin 1)),
      IsUpperLevelLogicalFeasible net ul ∧
      HasActualBids net ul ∧
      IsKKTSLA net ul disp aux md sd ∧
      0 < volumetricRevenue net ul disp 0 ∧
      merchandisingSurplus net disp (lmp md.pi (congestionDualSLA net ul sd)) 0 <
        grossMerchandisingSurplus net disp md 0 ∧
      0 < ∑ t : Fin 1, discountFactor net.discountRate t *
        (merchandisingSurplus net disp (lmp md.pi (congestionDualSLA net ul sd)) t +
          volumetricRevenue net ul disp t + capacityRevenue net ul t -
          investmentCost net ul t) := by
  classical
  let net : TransmissionNetwork 1 2 Unit (Fin 2) (Fin 1) Unit Unit Unit Unit := {
    linesR := {0}, linesP := ∅, capFactors := {0, 1}, circuitCounts := ∅
    genAt := fun _ _ b ↦ if b = 0 then {()} else ∅
    demAt := fun _ _ b ↦ if b = 1 then {()} else ∅
    windAt := fun _ _ b ↦ if b = 0 then {()} else ∅
    circuitsOf := fun _ _ ↦ 0, discountRate := 0, scaleFactor := 1
    demBid := fun _ _ _ _ ↦ 20, genCost := fun _ _ _ _ ↦ 4, curtailCost := fun _ _ _ _ ↦ 1
    fixedCost := fun _ ↦ 5, varCost := fun _ ↦ 1, baseCap := fun _ ↦ 10, candCap := fun _ ↦ 0
    allocFactor := fun _ _ ↦ 1, capToVolRatio := 1
    gMin := fun _ _ _ _ ↦ 0, gMax := fun _ _ _ _ ↦ 10
    dMin := fun _ _ _ _ ↦ 0, dMax := fun _ _ _ _ ↦ 6
    pwMax := fun _ _ _ _ ↦ 2, pwFore := fun _ _ _ _ ↦ 2
    ptdf := fun b _ _ ↦ if b = 0 then 1 else 0
    windErr := fun _ _ _ _ i ↦ if i = 0 then -1 else 1
    qMax := fun _ _ _ _ ↦ -1, qMin := fun _ _ _ _ ↦ -1
    riskLevel := 1 / 4, wassRadius := 1 / 2, kappa := fun _ ↦ 1
    wMax := fun _ _ _ ↦ 1, wMin := fun _ _ _ ↦ 1
  }
  let ul : UpperLevelDecision 1 Unit (Fin 2) (Fin 1) Unit Unit Unit Unit := {
    bR := fun _ _ j ↦ if j = 1 then 1 else 0, zR := fun _ _ ↦ 1, o := fun _ _ ↦ 1
    zP := fun _ _ _ ↦ 0, tauC := 1, tauV := fun _ ↦ 2
    demBidHat := fun _ _ _ _ ↦ 18, genCostHat := fun _ _ _ _ ↦ 6, windCostHat := fun _ _ _ _ ↦ 2
  }
  let disp : MarketDispatch 1 Unit (Fin 2) Unit Unit Unit := {
    dem := fun _ _ _ _ ↦ 6, gen := fun _ _ _ _ ↦ 4
    pwSch := fun _ _ _ _ ↦ 2, pwCur := fun _ _ _ _ ↦ 0
  }
  let aux : SLAAuxiliary 1 2 Unit := { u := fun _ _ ↦ 4, v := fun _ _ _ ↦ 0 }
  let md : MarketDuals 1 Unit (Fin 2) Unit Unit Unit := {
    pi := fun _ _ ↦ 6, phiGMin := fun _ _ _ _ ↦ 0, phiGMax := fun _ _ _ _ ↦ 0
    phiDMin := fun _ _ _ _ ↦ 0, phiDMax := fun _ _ _ _ ↦ 12, phiWSch := fun _ _ _ _ ↦ 4
    phiWCurMin := fun _ _ _ _ ↦ 5, phiWCurMax := fun _ _ _ _ ↦ 0
  }
  let sd : SLADuals 1 2 Unit (Fin 1) := {
    muUMin := fun _ _ ↦ 0, muVMin := fun _ _ _ ↦ 0, mu1 := fun _ _ ↦ 0
    mu2 := fun _ _ _ _ ↦ 0, mu3 := fun _ _ _ _ ↦ 0
    mu4 := fun _ _ _ ↦ 0, mu5 := fun _ _ _ ↦ 0
  }
  have hfilt : (Finset.univ : Finset (Fin 1)).filter (· ≤ (0 : Fin 1)) = {0} := by
    ext x; fin_cases x; simp
  have herase : ({(0 : ℝ), 1} : Finset ℝ).erase 0 = {1} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne, fun h ↦ ⟨by rw [h]; norm_num, Or.inr h⟩⟩
  have hTariff : ∀ t b, busVolumetricTariff net ul t b = 2 := fun _ _ ↦ by
    rw [busVolumetricTariff_def]; simp [net, ul]
  have hCong : ∀ t s b, congestionDualSLA net ul sd t s b = 0 := fun _ _ _ ↦ by
    rw [congestionDualSLA_def]; simp [sd]
  have hFlow : ∀ t s l, netFlow net ul disp t s l = 6 := fun _ _ _ ↦ by
    rw [netFlow_def]; simp [net, ul, disp]; norm_num
  have hEFlow : ∀ t s l i, windErrorFlow net ul t s l i = if i = 0 then -1 else 1 := by
    intro _ _ _ i; rw [windErrorFlow_def]; fin_cases i <;> simp [net, ul]
  have hCap : ∀ t l, lineCapacity net ul t l = 20 := fun t _ ↦ by
    have ht : t = 0 := Subsingleton.elim t 0; subst ht; rw [lineCapacity_def, hfilt]
    simp [net, ul]; norm_num
  have hLogical : IsUpperLevelLogicalFeasible net ul := (isUpperLevelLogicalFeasible_iff _ _).mpr
    ⟨fun _ _ ↦ by simp [net, ul],
     fun t _ _ ↦ by
       have ht : t = 0 := Subsingleton.elim t 0; subst ht
       simp only [net, ul]; rw [hfilt, herase]; simp,
     fun _ _ hl _ _ ↦ by simp [net] at hl, fun _ _ hl ↦ by simp [net] at hl,
     fun _ _ _ hl ↦ by simp [net] at hl, fun _ _ hl ↦ by simp [net] at hl,
     fun _ ↦ by norm_num [ul], by norm_num [ul],
     fun _ _ ↦ Optimization.isBinary_one, fun _ _ _ ↦ Optimization.isBinary_zero,
     fun _ _ ↦ Optimization.isBinary_one⟩
  have hBids : HasActualBids net ul := (hasActualBids_iff _ _).mpr
    ⟨fun _ _ _ _ _ ↦ by rw [hTariff]; norm_num [net, ul],
     fun _ _ _ _ _ ↦ by rw [hTariff]; norm_num [net, ul], fun _ _ _ _ _ ↦ by rw [hTariff]⟩
  have hBase : IsLowerLevelBaseFeasible net disp := (isLowerLevelBaseFeasible_iff _ _).mpr
    ⟨fun _ _ ↦ by simp [net, disp, Fin.sum_univ_two]; norm_num,
     fun _ _ _ _ _ ↦ by norm_num [net, disp], fun _ _ _ _ _ ↦ by norm_num [net, disp],
     fun _ _ _ _ _ ↦ by norm_num [net, disp], fun _ _ _ _ _ ↦ by norm_num [net, disp]⟩
  have hSLA : IsLowerLevelSLAFeasible net ul disp aux := (isLowerLevelSLAFeasible_iff _ _ _ _).mpr
    ⟨hBase, fun _ _ ↦ by norm_num [aux], fun _ _ _ ↦ by norm_num [aux],
     fun _ _ ↦ by simp [net, aux]; norm_num,
     fun _ _ _ i ↦ by rw [hFlow, hCap, hEFlow]; fin_cases i <;> norm_num [net, aux],
     fun _ _ _ i ↦ by rw [hFlow, hCap, hEFlow]; fin_cases i <;> norm_num [net, aux],
     fun _ _ _ ↦ by rw [hFlow, hCap]; simp [net, ul, aux]; norm_num,
     fun _ _ _ ↦ by rw [hFlow, hCap]; simp [net, ul, aux]; norm_num⟩
  have hMKT : IsMarketKKT net ul disp md (congestionDualSLA net ul sd) :=
    (isMarketKKT_iff _ _ _ _ _).mpr ⟨hBase,
      fun _ _ _ _ _ ↦ by rw [hCong]; norm_num [ul, md],
      fun _ _ _ _ _ ↦ by rw [hCong]; norm_num [ul, md],
      fun _ _ _ _ _ ↦ by rw [hCong]; norm_num [ul, md],
      fun _ _ _ _ _ ↦ by norm_num [net, md],
      fun _ _ _ _ _ ↦ by norm_num [net, disp, md], fun _ _ _ _ _ ↦ by norm_num [net, disp, md],
      fun _ _ _ _ _ ↦ by norm_num [net, disp, md], fun _ _ _ _ _ ↦ by norm_num [net, disp, md],
      fun _ _ _ _ _ ↦ by norm_num [net, disp, md], fun _ _ _ _ _ ↦ by norm_num [net, disp, md]⟩
  have hKKT : IsKKTSLA net ul disp aux md sd := (isKKTSLA_iff _ _ _ _ _ _).mpr
    ⟨hSLA, hMKT, fun _ _ _ ↦ by simp [sd], fun _ _ ↦ by simp [sd], fun _ _ ↦ by simp [sd],
     fun _ _ _ ↦ by simp [sd], fun _ _ ↦ by simp [sd], fun _ _ _ _ ↦ by simp [sd],
     fun _ _ _ _ ↦ by simp [sd], fun _ _ _ ↦ by simp [sd], fun _ _ _ ↦ by simp [sd]⟩
  have hVC : volumetricRevenue net ul disp 0 = 24 := by
    rw [volumetricRevenue_eq_busVolumetricTariff_sum]
    simp only [hTariff]; simp [net, disp, Fin.sum_univ_two]; norm_num
  have hMS : merchandisingSurplus net disp (lmp md.pi (congestionDualSLA net ul sd)) 0 = 0 := by
    rw [merchandisingSurplus_def]
    simp only [lmp_def, hCong]; simp [net, disp, md, Fin.sum_univ_two]; norm_num
  have hGross : grossMerchandisingSurplus net disp md 0 = 24 := by
    linarith [merchandisingSurplus_add_volumetricRevenue_eq_gross net ul disp md
      (congestionDualSLA net ul sd) hMKT hBids 0]
  have hCC : capacityRevenue net ul 0 = 18 := by
    rw [capacityRevenue_def]; simp [net, ul, Fin.sum_univ_two]; norm_num
  have hInv : investmentCost net ul 0 = 15 := by
    rw [investmentCost_def]; simp only [net, ul]; rw [herase]; simp; norm_num
  refine ⟨net, ul, disp, aux, md, sd, hLogical, hBids, hKKT, by linarith, by linarith, ?_⟩
  rw [Fin.sum_univ_one, discountFactor_def, hMS, hVC, hCC, hInv]; norm_num [net]

end NonVacuityWitness

end Papers.arxiv_2505_11273

end
