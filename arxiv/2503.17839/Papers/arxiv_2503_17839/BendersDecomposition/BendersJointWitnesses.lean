module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando García-Muñoz, Cristian
   Duran-Mateluna, "Adaptive Robust Optimization Models for DER Planning in Distribution
   Networks under Long- and Short-Term Uncertainties", arXiv:2503.17839 (v1),
   https://arxiv.org/abs/2503.17839. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17839.BendersDecomposition.BendersConvergence

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint Finite-Termination Non-Vacuity Witness for ARO and ARSO Benders Decomposition

Joint two-bus radial distribution network non-vacuity witness at strictly positive load and PV
uncertainty budgets (`kpl = 1`, `kpv = 1`) for the finite-termination hypotheses of both
`aroBenders_finite_termination` and `arsoBenders_finite_termination` (`Article.tex:473, 506`,
Section 5.1 Algorithms 1 and 2).

## Main declarations

- `exists_finiteTermination_joint_satisfiable_twoBus`
-/

@[expose] public section

namespace Papers.arxiv_2503_17839

section FiniteTerminationWitness

/-- Joint non-vacuity witness on the two-bus radial network (`Fin 2`, `Fin 1`, `2` time slots, `2`
scenarios) with strictly positive uncertainty budgets `kpl = 1, kpv = 1`, constructing explicit
initial cuts `initCut`, constant optimal sequences `(p t, η t)`, and extreme-point subproblem cuts
`cutIdx t` satisfying all hypotheses (`hPL`, `hPV`, `hProb`, `hInit`, `hMaster`, `hSub`) of both
`aroBenders_finite_termination` and `arsoBenders_finite_termination` simultaneously. -/
theorem exists_finiteTermination_joint_satisfiable_twoBus :
    let G : DistributionGrid (Fin 2) (Fin 1) 2 (Fin 4) := {
      fromBus := Optimization.radialFrom 1, toBus := Optimization.radialTo 1
      lineRes := ![1 / 100], lineReact := ![1 / 100]
      thermA := ![1, -1, 0, 0], thermB := ![0, 0, 1, -1], thermC := ![-1, -1, -1, -1]
      lineSmax := ![10], loadP := ![ ![1, 1], ![2, 2] ], loadQ := ![ ![0, 0], ![0, 0] ]
      genPmax := ![10, 0], genQmin := ![-10, 0], genQmax := ![10, 0]
      voltMin := ![3 / 4, 3 / 4], voltMax := ![5 / 4, 5 / 4]
      angleMin := ![-1, -1], angleMax := ![1, 1], pvAvail := ![2, 1]
      socMin := 1 / 5, socMax := 1, socInit := 1 / 2, effCh := 1, effDs := 1
      maxBatPower := 2, deltaT := 1, capMin := 1 / 2, capMax := 5
      maxPvCount := 1, maxBatCount := 1, pvMargCost := ![100, 100], pvInstCost := ![50, 50]
      batMargCost := ![80, 80], batInstCost := ![40, 40]
      gridPrice := ![ ![10, 20], ![10, 20] ], pvOpCost := 1, batOpCost := 2 }
    let U : ForecastDeviation (Fin 2) 2 := {
      nomPL := ![ ![1, 1], ![2, 2] ], devPL := ![ ![1 / 2, 1 / 2], ![1, 1] ]
      nomPV := ![2, 1], devPV := ![1, 1 / 2] }
    let sc : ScenarioEnsemble (Fin 2) (Fin 2) 2 := {
      prob := ![1 / 2, 1 / 2], loadP := ![ ![ ![1, 1], ![2, 2] ], ![ ![1, 1], ![2, 2] ] ]
      loadQ := ![ ![ ![0, 0], ![0, 0] ], ![ ![0, 0], ![0, 0] ] ], pvAvail := ![ ![1, 1], ![3, 1] ]
      gridPrice := ![ ![ ![10, 20], ![10, 20] ], ![ ![10, 20], ![10, 20] ] ] }
    (∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t) ∧
    (∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t) ∧
    Optimization.IsProbWeights sc.prob ∧
    (∃ (initAro : (InvestmentPlan (Fin 2) × (Fin 2 → Fin 2 → ℝ)) → ℝ)
       (pAro : ℕ → InvestmentPlan (Fin 2) × (Fin 2 → Fin 2 → ℝ)) (ηAro : ℕ → ℝ)
       (cutAro : ℕ → BinaryUncChoice (Fin 2) 2 × AroDualVars (Fin 2) (Fin 1) 2 (Fin 4)),
       Optimization.IsBendersCut (AroMasterDomain G U 1 1)
         (fun q ↦ aroLpRecourse G U 1 1 q.1 q.2) initAro ∧
       (∀ t : ℕ,
         let cuts : Option (Fin t) → (InvestmentPlan (Fin 2) × (Fin 2 → Fin 2 → ℝ)) → ℝ :=
           Option.elim' initAro fun r ↦
             aroBendersCut G (realizeBinaryUnc U (cutAro r).1) (cutAro r).2
         Optimization.BendersMasterFeasible (AroMasterDomain G U 1 1) cuts (pAro t) (ηAro t) ∧
         IsMinOn (fun q : (InvestmentPlan (Fin 2) × (Fin 2 → Fin 2 → ℝ)) × ℝ ↦
             Optimization.bendersMasterObj (fun q' ↦ totalInvCost G q'.1) q.1 q.2)
           (Optimization.bendersMasterFeasibleSet (AroMasterDomain G U 1 1) cuts)
           (pAro t, ηAro t)) ∧
       (∀ t : ℕ,
         IsBudgetedBinaryChoice (1 : ℝ) (1 : ℝ) (cutAro t).1 ∧
         (cutAro t).2 ∈ aroDualExtremePoints G ∧
         aroBendersCut G (realizeBinaryUnc U (cutAro t).1) (cutAro t).2 (pAro t) =
           aroLpRecourse G U 1 1 (pAro t).1 (pAro t).2)) ∧
    (∃ (initArso : (InvestmentPlan (Fin 2) × (Fin 2 → Fin 2 → Fin 2 → ℝ)) → ℝ)
       (pArso : ℕ → InvestmentPlan (Fin 2) × (Fin 2 → Fin 2 → Fin 2 → ℝ)) (ηArso : ℕ → ℝ)
       (cutArso :
         ℕ → BinaryUncChoice (Fin 2) 2 × (Fin 2 → AroDualVars (Fin 2) (Fin 1) 2 (Fin 4))),
       Optimization.IsBendersCut (ArsoMasterDomain G sc U 1)
         (fun q ↦ arsoLpRecourse G sc U 1 q.1 q.2) initArso ∧
       (∀ t : ℕ,
         let cuts : Option (Fin t) →
             (InvestmentPlan (Fin 2) × (Fin 2 → Fin 2 → Fin 2 → ℝ)) → ℝ :=
           Option.elim' initArso fun r ↦
             arsoBendersCut G sc (realizeBinaryUnc U (cutArso r).1).pl (cutArso r).2
         Optimization.BendersMasterFeasible (ArsoMasterDomain G sc U 1) cuts (pArso t) (ηArso t) ∧
         IsMinOn (fun q : (InvestmentPlan (Fin 2) × (Fin 2 → Fin 2 → Fin 2 → ℝ)) × ℝ ↦
             Optimization.bendersMasterObj (fun q' ↦ totalInvCost G q'.1) q.1 q.2)
           (Optimization.bendersMasterFeasibleSet (ArsoMasterDomain G sc U 1) cuts)
           (pArso t, ηArso t)) ∧
       (∀ t : ℕ,
         IsBudgetedBinaryChoice (1 : ℝ) ((0 : ℕ) : ℝ) (cutArso t).1 ∧
         (cutArso t).2 ∈ arsoDualExtremePoints G sc ∧
         arsoBendersCut G sc (realizeBinaryUnc U (cutArso t).1).pl (cutArso t).2 (pArso t) =
           arsoLpRecourse G sc U 1 (pArso t).1 (pArso t).2)) := by
  intro G U sc
  classical
  have hProb : Optimization.IsProbWeights sc.prob := by
    rw [Optimization.isProbWeights_iff]
    exact ⟨fun s ↦ by fin_cases s <;> norm_num [sc], by simp [Fin.sum_univ_two, sc]; norm_num⟩
  have hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t :=
    fun i t ↦ by fin_cases i <;> fin_cases t <;> (simp only [U]; norm_num)
  have hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t :=
    fun t ↦ by fin_cases t <;> (simp only [U]; norm_num)
  let x₀ : InvestmentPlan (Fin 2) := { nuPv := 0, nuBat := 0, gammaPv := 0, gammaBat := 0 }
  let w₀Aro : Fin 2 → Fin 2 → ℝ := 0
  have hx₀ : IsInvestmentFeasible G x₀ := by
    refine ⟨fun _ ↦ Optimization.isBinary_zero, fun _ ↦ Optimization.isBinary_zero,
      fun i ↦ by fin_cases i <;> simp [G, x₀], by simp [G, x₀],
      fun i ↦ by fin_cases i <;> simp [G, x₀], by simp [G, x₀]⟩
  have hw₀Aro : ∀ i t, Optimization.IsBinary (w₀Aro i t) :=
    fun _ _ ↦ Optimization.isBinary_zero
  have hInvZero : totalInvCost G x₀ = 0 := by
    rw [totalInvCost_eq, Fin.sum_univ_two]
    simp [busInvCost_apply, G, x₀]
  have hInvBound : ∀ x : InvestmentPlan (Fin 2), IsInvestmentFeasible G x →
      ∑ i : Fin 2, (37 * x.gammaPv i + 52 * x.nuBat i) ≤ totalInvCost G x := by
    intro x hx
    rw [isInvestmentFeasible_iff] at hx
    rcases hx with ⟨hnuPv, hnuBat, hgamPv, -, hgamBat, -⟩
    rw [totalInvCost_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpv0 : 0 ≤ x.nuPv i := (hnuPv i).nonneg
    have hbt0 : 0 ≤ x.nuBat i := (hnuBat i).nonneg
    have hgpv : (1 / 2 : ℝ) * x.nuPv i ≤ x.gammaPv i := by
      simpa only [G] using (hgamPv i).1
    have hgbt : (1 / 2 : ℝ) * x.nuBat i ≤ x.gammaBat i := by
      simpa only [G] using (hgamBat i).1
    have hCostEq : busInvCost G x i =
        100 * x.gammaPv i + 50 * x.nuPv i + 80 * x.gammaBat i + 40 * x.nuBat i := by
      fin_cases i <;> simp [busInvCost_apply, G] <;> ring
    rw [hCostEq]
    linarith
  have hPlCostLe : ∀ pl ∈ decomposedLoadSet U 1,
      10 * (pl 0 0 + pl 1 0) + 20 * (pl 0 1 + pl 1 1) ≤ 120 := by
    intro pl hpl
    rw [mem_decomposedLoadSet_iff] at hpl
    have h0 := hpl.2.2 0
    have h1 := hpl.2.2 1
    rw [Fin.sum_univ_two] at h0 h1
    simp only [U, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have h0a : (pl 0 0 - 1) + 2 * (pl 0 1 - 1) ≤ 1 := by
      have ha0 : |(pl 0 0 - 1) / (1 / 2)| = 2 * |pl 0 0 - 1| := by
        rw [div_eq_mul_inv, abs_mul]; norm_num; ring
      have ha1 : |(pl 0 1 - 1) / (1 / 2)| = 2 * |pl 0 1 - 1| := by
        rw [div_eq_mul_inv, abs_mul]; norm_num; ring
      linarith [le_abs_self (pl 0 0 - 1), le_abs_self (pl 0 1 - 1), abs_nonneg (pl 0 0 - 1)]
    have h1a : (pl 1 0 - 2) + 2 * (pl 1 1 - 2) ≤ 2 := by
      have hb0 : |(pl 1 0 - 2) / 1| = |pl 1 0 - 2| := by rw [div_one]
      have hb1 : |(pl 1 1 - 2) / 1| = |pl 1 1 - 2| := by rw [div_one]
      linarith [le_abs_self (pl 1 0 - 2), le_abs_self (pl 1 1 - 2), abs_nonneg (pl 1 0 - 2)]
    linarith
  have hFeasY₀ : ∀ (pl : Fin 2 → Fin 2 → ℝ) (pv : Fin 2 → ℝ),
      pl ∈ decomposedLoadSet U 1 →
      ∃ y : DispatchSchedule (Fin 2) (Fin 1) 2,
        IsContinuousDispatchFeasible (G.withLoadsAndPv pl pv) x₀ y ∧ y.w = w₀Aro ∧
        totalOpCost (G.withLoadsAndPv pl pv) y =
          10 * (pl 0 0 + pl 1 0) + 20 * (pl 0 1 + pl 1 1) := by
    intro pl pv hpl
    rw [mem_decomposedLoadSet_iff] at hpl
    rcases hpl with ⟨hpl0, hplBox, -⟩
    have hBnd : (1 / 2 ≤ pl 0 0 ∧ pl 0 0 ≤ 3 / 2) ∧ (1 / 2 ≤ pl 0 1 ∧ pl 0 1 ≤ 3 / 2) ∧
        (1 ≤ pl 1 0 ∧ pl 1 0 ≤ 3) ∧ (1 ≤ pl 1 1 ∧ pl 1 1 ≤ 3) := by
      have a00 := abs_le.mp (hplBox 0 0); have a01 := abs_le.mp (hplBox 0 1)
      have a10 := abs_le.mp (hplBox 1 0); have a11 := abs_le.mp (hplBox 1 1)
      simp only [U, Matrix.cons_val_zero, Matrix.cons_val_one] at a00 a01 a10 a11
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    let y : DispatchSchedule (Fin 2) (Fin 1) 2 := {
      pg := ![ ![pl 0 0 + pl 1 0, pl 0 1 + pl 1 1], ![0, 0] ]
      pv := 0, ch := 0, ds := 0, soc := 0, w := w₀Aro
      v := ![ ![1, 1], ![1 - (2 / 100) * pl 1 0, 1 - (2 / 100) * pl 1 1] ]
      angle := ![ ![(1 / 100) * pl 1 0, (1 / 100) * pl 1 1], ![0, 0] ]
      qg := 0, lineP := ![ ![pl 1 0, pl 1 1] ], lineQ := 0 }
    refine ⟨y, ?_, rfl, ?_⟩
    · rw [isContinuousDispatchFeasible_iff]
      refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
        fun l t ↦ ?_, fun l t r ↦ ?_, fun l t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i ht ↦ ?_,
        fun i t ht ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
        fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_⟩
      · fin_cases i <;> fin_cases t <;> simp [G, y, netActiveInj_apply, Fin.ext_iff]
      · fin_cases i <;> fin_cases t <;> simp [G, y, netReactiveInj_apply]
      · fin_cases i <;> fin_cases t <;> simp [G, y] <;> linarith
      · fin_cases i <;> fin_cases t <;> simp [G, y]
      · fin_cases i <;> fin_cases t <;> simp [G, y] <;> constructor <;> linarith
      · fin_cases l; fin_cases t <;> simp [G, y] <;> ring
      · fin_cases l; fin_cases t <;> fin_cases r <;> simp [G, y] <;> linarith
      · fin_cases l; fin_cases t <;> simp [G, y]
      · fin_cases i <;> fin_cases t <;> simp [G, y] <;> constructor <;> linarith
      · fin_cases i <;> fin_cases t <;> simp [x₀, y]
      · fin_cases i <;> simp [G, x₀, y]
      · obtain rfl : t = 0 := by omega
        fin_cases i <;> simp [G, y]
      · fin_cases i <;> fin_cases t <;> simp [G, x₀, y]
      · fin_cases i <;> fin_cases t <;> simp [G, w₀Aro, y]
      · fin_cases i <;> fin_cases t <;> simp [G, x₀, w₀Aro, y]
      · fin_cases i <;> fin_cases t <;> simp [x₀, w₀Aro, y]
      · fin_cases i <;> fin_cases t <;> simp [y] <;> linarith
      all_goals (fin_cases i <;> fin_cases t <;> simp [w₀Aro, y])
    · rw [totalOpCost_eq, Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, slotOpCost_apply, DistributionGrid.withLoadsAndPv_gridPrice,
        DistributionGrid.withLoadsAndPv_pvOpCost, DistributionGrid.withLoadsAndPv_batOpCost,
        G, y, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
  have hDomAro₀ : (x₀, w₀Aro) ∈ AroMasterDomain G U 1 1 :=
    ⟨hx₀, hw₀Aro, fun u hu ↦ by
      obtain ⟨y, hy, hyw, _⟩ := hFeasY₀ u.pl u.pv (mem_decomposedBudgetedSet_iff.mp hu).1
      exact ⟨y, hy, hyw⟩⟩
  let cMax : BinaryUncChoice (Fin 2) 2 :=
    { uPlus := 0, uMinus := 0, vPlus := ![![0, 1], ![0, 1]], vMinus := 0 }
  have hcMax : IsBudgetedBinaryChoice (1 : ℝ) (1 : ℝ) cMax := by
    rw [isBudgetedBinaryChoice_iff]
    refine ⟨fun _ ↦ Optimization.isBinary_zero, fun _ ↦ Optimization.isBinary_zero,
      fun i t ↦ by fin_cases i <;> fin_cases t <;>
        first | exact Optimization.isBinary_zero | exact Optimization.isBinary_one,
      fun _ _ ↦ Optimization.isBinary_zero, fun _ ↦ by simp [cMax],
      fun i t ↦ by fin_cases i <;> fin_cases t <;> norm_num [cMax], by simp [cMax],
      fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two, cMax]⟩
  let μInit : AroDualVars (Fin 2) (Fin 1) 2 (Fin 4) := {
    a := ![![-10, -20], ![-10, -20]], b := 0, c := 0, d := 0, e := 0, f := 0,
    gMin := 0, gMax := 0, hMin := 0, hMax := 0,
    iDual := ![![-9, -19], ![-9, -19]], j := 0, kMin := 0, kMax := 0, lDual := 0,
    mDual := ![![-8, -18], ![-8, -18]], nMin := 0, nMax := 0 }
  have hμInit : AroDualFeasible G μInit := by
    rw [aroDualFeasible_iff]
    refine ⟨fun _ _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun i t ↦ by fin_cases i <;> fin_cases t <;> norm_num [μInit],
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun i t ↦ by fin_cases i <;> fin_cases t <;> norm_num [μInit],
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun i t ↦ by fin_cases i <;> fin_cases t <;> norm_num [G, μInit],
      fun i t ↦ by fin_cases i <;> fin_cases t <;> norm_num [G, μInit],
      fun i t ↦ by fin_cases i <;> fin_cases t <;> norm_num [G, μInit],
      fun i t ↦ by fin_cases i <;> fin_cases t <;> norm_num [G, μInit],
      fun _ _ ↦ by split_ifs <;> simp [μInit],
      fun _ _ ↦ by simp [μInit], fun _ _ ↦ by simp [μInit], fun _ _ ↦ by simp [μInit],
      fun l t ↦ by fin_cases l; fin_cases t <;> simp [G, μInit],
      fun l t ↦ by fin_cases l; fin_cases t <;> simp [G, μInit]⟩
  let initAro : (InvestmentPlan (Fin 2) × (Fin 2 → Fin 2 → ℝ)) → ℝ :=
    aroBendersCut G (realizeBinaryUnc U cMax) μInit
  have hInitAro : Optimization.IsBendersCut (AroMasterDomain G U 1 1)
      (fun q ↦ aroLpRecourse G U 1 1 q.1 q.2) initAro :=
    isBendersCut_aroBendersCut G U 1 1 (by simpa only [Nat.cast_one] using
      realizeBinaryUnc_mem_decomposedBudgetedSet hPL hPV (by simpa only [Nat.cast_one] using hcMax))
      hμInit
  have hInitAroFormula : ∀ x : InvestmentPlan (Fin 2), ∀ w : Fin 2 → Fin 2 → ℝ,
      initAro (x, w) = 120 - (∑ i : Fin 2, (37 * x.gammaPv i + 52 * x.nuBat i)) +
        ∑ i : Fin 2, (16 * w i 0 + 36 * w i 1) := by
    intro x w
    dsimp only [initAro]
    rw [aroBendersCut_apply, aroDualObj_apply, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Nat.zero_lt_two, ↓reduceDIte, μInit, U, cMax,
      realizeBinaryUnc_pl, realizeBinaryUnc_pv, G, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero, sub_zero, Finset.sum_const_zero]
    ring
  have hInitAroZero : initAro (x₀, w₀Aro) = 120 := by
    rw [hInitAroFormula]
    simp [x₀, w₀Aro]
  have hAroRecZero : aroLpRecourse G U 1 1 x₀ w₀Aro = 120 := by
    refine le_antisymm ?_ ?_
    · rw [aroLpRecourse_apply]
      refine csSup_le ⟨_, realizeBinaryUnc U cMax,
        by simpa only [Nat.cast_one] using
          realizeBinaryUnc_mem_decomposedBudgetedSet hPL hPV (by simpa using hcMax), rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      dsimp only
      obtain ⟨y, hy, hyw, hCost⟩ := hFeasY₀ u.pl u.pv (mem_decomposedBudgetedSet_iff.mp hu).1
      exact (lpRecourse_le (bddBelow_lpRecourse_set _ x₀ w₀Aro) hy hyw).trans
        (hCost.symm ▸ hPlCostLe u.pl (mem_decomposedBudgetedSet_iff.mp hu).1)
    · simpa only [hInitAroZero] using hInitAro (x₀, w₀Aro) hDomAro₀
  obtain ⟨cAro, μAro, hcAro, hμAro, hAttAro⟩ :=
    aroLpRecourse_attained_by_extreme_cut G U hPL hPV 1 1 x₀ w₀Aro
      (by simpa only [Nat.cast_one] using hDomAro₀.2.2)
  have hAroMinAll : ∀ q : InvestmentPlan (Fin 2) × (Fin 2 → Fin 2 → ℝ),
      q ∈ AroMasterDomain G U 1 1 → 120 ≤ totalInvCost G q.1 + initAro q := by
    intro q hq
    rw [hInitAroFormula q.1 q.2]
    have hInv := hInvBound q.1 hq.1
    have hwPos : 0 ≤ ∑ i : Fin 2, (16 * q.2 i 0 + 36 * q.2 i 1) :=
      Finset.sum_nonneg fun i _ ↦ by linarith [(hq.2.1 i 0).nonneg, (hq.2.1 i 1).nonneg]
    linarith
  have hMasterAro : ∀ t : ℕ,
      let cuts : Option (Fin t) → (InvestmentPlan (Fin 2) × (Fin 2 → Fin 2 → ℝ)) → ℝ :=
        Option.elim' initAro fun _ ↦ aroBendersCut G (realizeBinaryUnc U cAro) μAro
      Optimization.BendersMasterFeasible (AroMasterDomain G U 1 1) cuts (x₀, w₀Aro) 120 ∧
      IsMinOn (fun q : (InvestmentPlan (Fin 2) × (Fin 2 → Fin 2 → ℝ)) × ℝ ↦
          Optimization.bendersMasterObj (fun q' ↦ totalInvCost G q'.1) q.1 q.2)
        (Optimization.bendersMasterFeasibleSet (AroMasterDomain G U 1 1) cuts) ((x₀, w₀Aro), 120) :=
    fun t ↦ by
    dsimp only
    have hFeas : Optimization.BendersMasterFeasible (AroMasterDomain G U 1 1)
        (Option.elim' initAro fun _ : Fin t ↦ aroBendersCut G (realizeBinaryUnc U cAro) μAro)
        (x₀, w₀Aro) 120 := by
      refine ⟨hDomAro₀, fun k ↦ ?_⟩
      cases k with
      | none => exact hInitAroZero.le
      | some _ =>
        dsimp only [Option.elim']
        rw [aroBendersCut_apply, ← hAttAro]
        simpa only [Nat.cast_one] using hAroRecZero.le
    refine ⟨hFeas, fun ⟨q, ηq⟩ hq ↦ ?_⟩
    rw [Optimization.mem_bendersMasterFeasibleSet_iff] at hq
    have hInitLe : initAro q ≤ ηq := hq.2 none
    have h120 : 120 ≤ totalInvCost G q.1 + initAro q := hAroMinAll q hq.1
    change totalInvCost G (x₀, w₀Aro).1 + 120 ≤
      Optimization.bendersMasterObj (fun q' ↦ totalInvCost G q'.1) q ηq
    rw [Optimization.bendersMasterObj_apply, hInvZero, zero_add]
    linarith
  have hSubAro : ∀ _ : ℕ, IsBudgetedBinaryChoice (1 : ℝ) (1 : ℝ) cAro ∧
      μAro ∈ aroDualExtremePoints G ∧
      aroBendersCut G (realizeBinaryUnc U cAro) μAro (x₀, w₀Aro) =
        aroLpRecourse G U 1 1 x₀ w₀Aro := fun _ ↦ by
    refine ⟨by simpa only [Nat.cast_one] using hcAro, hμAro, ?_⟩
    rw [aroBendersCut_apply]
    simpa only [Nat.cast_one] using hAttAro.symm
  let w₀Arso : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ ↦ w₀Aro
  have hw₀Arso : ∀ s i t, Optimization.IsBinary (w₀Arso s i t) :=
    fun _ i t ↦ hw₀Aro i t
  have hScenGridEq : ∀ (pl : Fin 2 → Fin 2 → ℝ) (s : Fin 2),
      G.withLoadAndScenarioPv pl sc s = G.withLoadsAndPv pl (sc.pvAvail s) := fun pl s ↦ by
    rw [DistributionGrid.withLoadAndScenarioPv_eq_withLoadsAndPv]
    · fin_cases s <;> rfl
    · fin_cases s <;> rfl
  have hDomArso₀ : (x₀, w₀Arso) ∈ ArsoMasterDomain G sc U 1 :=
    ⟨hx₀, hw₀Arso, fun pl hpl s ↦ by
      rw [hScenGridEq pl s]
      obtain ⟨y, hy, hyw, _⟩ := hFeasY₀ pl (sc.pvAvail s) hpl
      exact ⟨y, hy, hyw⟩⟩
  let μArsoInit : Fin 2 → AroDualVars (Fin 2) (Fin 1) 2 (Fin 4) := fun _ ↦ {
    a := ![![-5, -10], ![-5, -10]], b := 0, c := 0, d := 0, e := 0, f := 0,
    gMin := 0, gMax := 0, hMin := 0, hMax := 0,
    iDual := ![![-9 / 2, -19 / 2], ![-9 / 2, -19 / 2]],
    j := 0, kMin := 0, kMax := 0, lDual := 0,
    mDual := ![![-4, -9], ![-4, -9]], nMin := 0, nMax := 0 }
  have hμArsoInit : ArsoDualFeasible G sc μArsoInit := fun s ↦ by
    rw [aroDualFeasible_iff]
    refine ⟨fun _ _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun i t ↦ by fin_cases i <;> fin_cases t <;> norm_num [μArsoInit],
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun i t ↦ by fin_cases i <;> fin_cases t <;> norm_num [μArsoInit],
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun i t ↦ by fin_cases s <;> fin_cases i <;> fin_cases t <;> norm_num [G, sc, μArsoInit],
      fun i t ↦ by fin_cases s <;> fin_cases i <;> fin_cases t <;> norm_num [G, sc, μArsoInit],
      fun i t ↦ by fin_cases s <;> fin_cases i <;> fin_cases t <;> norm_num [G, sc, μArsoInit],
      fun i t ↦ by fin_cases i <;> fin_cases t <;> norm_num [G, μArsoInit],
      fun _ _ ↦ by split_ifs <;> simp [μArsoInit],
      fun _ _ ↦ by simp [μArsoInit], fun _ _ ↦ by simp [μArsoInit],
      fun _ _ ↦ by simp [μArsoInit],
      fun l t ↦ by fin_cases l; fin_cases t <;> simp [G, μArsoInit],
      fun l t ↦ by fin_cases l; fin_cases t <;> simp [G, μArsoInit]⟩
  have hPlMaxMem : (realizeBinaryUnc U cMax).pl ∈ decomposedLoadSet U (1 : ℝ) := by
    have h := (mem_decomposedBudgetedSet_iff.mp
      (realizeBinaryUnc_mem_decomposedBudgetedSet hPL hPV
        (by simpa only [Nat.cast_one] using hcMax))).1
    exact h
  let initArso : (InvestmentPlan (Fin 2) × (Fin 2 → Fin 2 → Fin 2 → ℝ)) → ℝ :=
    arsoBendersCut G sc (realizeBinaryUnc U cMax).pl μArsoInit
  have hInitArso : Optimization.IsBendersCut (ArsoMasterDomain G sc U 1)
      (fun q ↦ arsoLpRecourse G sc U 1 q.1 q.2) initArso :=
    isBendersCut_arsoBendersCut G sc U 1 hProb.nonneg hPlMaxMem hμArsoInit
  have hInitArsoFormula : ∀ x : InvestmentPlan (Fin 2), ∀ w : Fin 2 → Fin 2 → Fin 2 → ℝ,
      initArso (x, w) = 120 - (∑ i : Fin 2, (37 * x.gammaPv i + 52 * x.nuBat i)) +
        ∑ s : Fin 2, ∑ i : Fin 2, (8 * w s i 0 + 18 * w s i 1) := by
    intro x w
    dsimp only [initArso]
    rw [arsoBendersCut_apply, arsoDualObj_apply, Fin.sum_univ_two]
    simp only [aroDualObj_apply, Fin.sum_univ_two, Nat.zero_lt_two, ↓reduceDIte, μArsoInit, U,
      cMax, sc, realizeBinaryUnc_pl, G, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, sub_zero, Finset.sum_const_zero,
      DistributionGrid.withLoadAndScenarioPv_loadQ,
      DistributionGrid.withLoadAndScenarioPv_genPmax,
      DistributionGrid.withLoadAndScenarioPv_genQmin,
      DistributionGrid.withLoadAndScenarioPv_genQmax,
      DistributionGrid.withLoadAndScenarioPv_voltMin,
      DistributionGrid.withLoadAndScenarioPv_voltMax,
      DistributionGrid.withLoadAndScenarioPv_angleMin,
      DistributionGrid.withLoadAndScenarioPv_angleMax,
      DistributionGrid.withLoadAndScenarioPv_socMin, DistributionGrid.withLoadAndScenarioPv_socMax,
      DistributionGrid.withLoadAndScenarioPv_socInit,
      DistributionGrid.withLoadAndScenarioPv_maxBatPower,
      DistributionGrid.withLoadAndScenarioPv_lineSmax,
      DistributionGrid.withLoadAndScenarioPv_thermC]
    ring
  have hInitArsoZero : initArso (x₀, w₀Arso) = 120 := by
    rw [hInitArsoFormula]
    simp [x₀, w₀Arso, w₀Aro]
  have hArsoRecZero : arsoLpRecourse G sc U 1 x₀ w₀Arso = 120 := by
    refine le_antisymm ?_ ?_
    · rw [arsoLpRecourse_apply]
      refine csSup_le ⟨_, (realizeBinaryUnc U cMax).pl, hPlMaxMem, rfl⟩ ?_
      rintro _ ⟨pl, hpl, rfl⟩
      dsimp only
      have hScLe : ∀ s : Fin 2,
          lpRecourse (G.withLoadAndScenarioPv pl sc s) x₀ (w₀Arso s) ≤ 120 := fun s ↦ by
        rw [hScenGridEq pl s]
        obtain ⟨y, hy, hyw, hCost⟩ := hFeasY₀ pl (sc.pvAvail s) hpl
        exact (lpRecourse_le (bddBelow_lpRecourse_set _ x₀ (w₀Arso s)) hy hyw).trans
          (hCost.symm ▸ hPlCostLe pl hpl)
      rw [Fin.sum_univ_two]
      simp only [sc, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [hScLe 0, hScLe 1]
    · simpa only [hInitArsoZero] using hInitArso (x₀, w₀Arso) hDomArso₀
  obtain ⟨cArso, μArso, hcArso, hμArso, hAttArso⟩ :=
    arsoLpRecourse_attained_by_extreme_cut G sc U hPL 1 x₀ w₀Arso hProb.nonneg
      (by simpa only [Nat.cast_one] using hDomArso₀.2.2)
  have hArsoMinAll : ∀ q : InvestmentPlan (Fin 2) × (Fin 2 → Fin 2 → Fin 2 → ℝ),
      q ∈ ArsoMasterDomain G sc U 1 → 120 ≤ totalInvCost G q.1 + initArso q := by
    intro q hq
    rw [hInitArsoFormula q.1 q.2]
    have hInv := hInvBound q.1 hq.1
    have hwPos : 0 ≤ ∑ s : Fin 2, ∑ i : Fin 2, (8 * q.2 s i 0 + 18 * q.2 s i 1) :=
      Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun i _ ↦ by
        linarith [(hq.2.1 s i 0).nonneg, (hq.2.1 s i 1).nonneg]
    linarith
  have hMasterArso : ∀ t : ℕ,
      let cuts : Option (Fin t) →
          (InvestmentPlan (Fin 2) × (Fin 2 → Fin 2 → Fin 2 → ℝ)) → ℝ :=
        Option.elim' initArso fun _ ↦ arsoBendersCut G sc (realizeBinaryUnc U cArso).pl μArso
      Optimization.BendersMasterFeasible (ArsoMasterDomain G sc U 1) cuts (x₀, w₀Arso) 120 ∧
      IsMinOn (fun q : (InvestmentPlan (Fin 2) × (Fin 2 → Fin 2 → Fin 2 → ℝ)) × ℝ ↦
          Optimization.bendersMasterObj (fun q' ↦ totalInvCost G q'.1) q.1 q.2)
        (Optimization.bendersMasterFeasibleSet (ArsoMasterDomain G sc U 1) cuts)
        ((x₀, w₀Arso), 120) := fun t ↦ by
    dsimp only
    have hFeas : Optimization.BendersMasterFeasible (ArsoMasterDomain G sc U 1)
        (Option.elim' initArso fun _ : Fin t ↦
          arsoBendersCut G sc (realizeBinaryUnc U cArso).pl μArso) (x₀, w₀Arso) 120 := by
      refine ⟨hDomArso₀, fun k ↦ ?_⟩
      cases k with
      | none => exact hInitArsoZero.le
      | some _ =>
        dsimp only [Option.elim']
        rw [arsoBendersCut_apply, ← hAttArso]
        simpa only [Nat.cast_one] using hArsoRecZero.le
    refine ⟨hFeas, fun ⟨q, ηq⟩ hq ↦ ?_⟩
    rw [Optimization.mem_bendersMasterFeasibleSet_iff] at hq
    have hInitLe : initArso q ≤ ηq := hq.2 none
    have h120 : 120 ≤ totalInvCost G q.1 + initArso q := hArsoMinAll q hq.1
    change totalInvCost G (x₀, w₀Arso).1 + 120 ≤
      Optimization.bendersMasterObj (fun q' ↦ totalInvCost G q'.1) q ηq
    rw [Optimization.bendersMasterObj_apply, hInvZero, zero_add]
    linarith
  have hSubArso : ∀ _ : ℕ, IsBudgetedBinaryChoice (1 : ℝ) ((0 : ℕ) : ℝ) cArso ∧
      μArso ∈ arsoDualExtremePoints G sc ∧
      arsoBendersCut G sc (realizeBinaryUnc U cArso).pl μArso (x₀, w₀Arso) =
        arsoLpRecourse G sc U 1 x₀ w₀Arso := fun _ ↦ by
    refine ⟨by simpa only [Nat.cast_one, Nat.cast_zero] using hcArso, hμArso, ?_⟩
    rw [arsoBendersCut_apply]
    simpa only [Nat.cast_one] using hAttArso.symm
  refine ⟨hPL, hPV, hProb,
    ⟨initAro, fun _ ↦ (x₀, w₀Aro), fun _ ↦ 120, fun _ ↦ (cAro, μAro), hInitAro, hMasterAro,
      hSubAro⟩,
    ⟨initArso, fun _ ↦ (x₀, w₀Arso), fun _ ↦ 120, fun _ ↦ (cArso, μArso), hInitArso, hMasterArso,
      hSubArso⟩⟩

end FiniteTerminationWitness

end Papers.arxiv_2503_17839
