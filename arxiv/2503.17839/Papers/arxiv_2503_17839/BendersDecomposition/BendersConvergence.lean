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

public import Papers.arxiv_2503_17839.RobustStochasticHierarchy
public import Papers.arxiv_2503_17839.BendersDecomposition.BendersExtremePoints

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Benders Cutting-Plane Convergence, Algorithms 1 & 2 Errata, and Joint Network Witness

Formalization of Section 5.1 (Algorithms 1 and 2) in García-Muñoz and Duran-Mateluna
(`arXiv:2503.17839v1`),
together with upper-bound update errata counterexamples, a multi-cut vs. coupled-load ARSO
disproof at `kpl > 0`, and a joint non-vacuity witness on a two-bus radial distribution network.

## Main declarations

- **ARO and ARSO Benders optimality cuts and finite cutting-plane convergence**:
  `aroBendersCut`, `isBendersCut_aroBendersCut`, `aroBenders_exact_of_tight_cut`,
  `aroBenders_finite_termination`, `arsoBendersCut`, `arsoScenarioBendersCut`,
  `sum_arsoScenarioBendersCut_eq_arsoBendersCut`, `isBendersCut_arsoScenarioBendersCut`,
  `isBendersCut_arsoBendersCut`, `arsoBenders_exact_of_tight_cut`,
  `arsoBenders_finite_termination`, `exists_arsoMultiCut_exceeds_arsoLpRecourse`.
- **Algorithms 1 & 2 upper-bound update errata + joint two-bus network witness**:
  `correctedBendersUbUpdate`, `literalAlgorithm1UbUpdate`, `le_correctedBendersUbUpdate`,
  `exists_literalAlgorithm1UbUpdate_invalid`, `correctedArsoBendersUbUpdate`,
  `literalAlgorithm2UbUpdate`, `le_correctedArsoBendersUbUpdate`,
  `exists_literalAlgorithm2UbUpdate_invalid`, `twoBus_bendersDuality_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2503_17839

/-! ### 1. Benders Cuts and Finite Cutting-Plane Convergence (Algorithms 1 & 2) -/

section BendersCutsAndConvergence

variable {B L : Type*} {T : ℕ} {R S : Type*}

/-- Single-cut Benders optimality cut functional `(x, w) ↦ aroDualObj G x w u μ` for ARO
(Algorithm 1 Step 5). -/
def aroBendersCut [Fintype B] [Fintype L] [Fintype R]
    (G : DistributionGrid B L T R) (u : UncertaintyPoint B T) (μ : AroDualVars B L T R)
    (p : InvestmentPlan B × (B → Fin T → ℝ)) : ℝ :=
  aroDualObj G p.1 p.2 u μ

@[simp, grind =]
theorem aroBendersCut_apply [Fintype B] [Fintype L] [Fintype R]
    (G : DistributionGrid B L T R) (u : UncertaintyPoint B T) (μ : AroDualVars B L T R)
    (p : InvestmentPlan B × (B → Fin T → ℝ)) :
    aroBendersCut G u μ p = aroDualObj G p.1 p.2 u μ := rfl

/-- Validity of `aroBendersCut G u μ` as a Benders optimality cut (`Optimization.IsBendersCut`)
underestimating `aroLpRecourse` on `AroMasterDomain`. -/
theorem isBendersCut_aroBendersCut [Fintype B] [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (U : ForecastDeviation B T) (βpl βpv : ℝ)
    {u : UncertaintyPoint B T} (hu : u ∈ decomposedBudgetedSet U βpl βpv)
    {μ : AroDualVars B L T R} (hμ : AroDualFeasible G μ) :
    Optimization.IsBendersCut (AroMasterDomain G U βpl βpv)
      (fun p ↦ aroLpRecourse G U βpl βpv p.1 p.2) (aroBendersCut G u μ) := by
  intro p hp
  dsimp only
  have hWeak : aroDualObj G p.1 p.2 u μ ≤ lpRecourse (G.withLoadsAndPv u.pl u.pv) p.1 p.2 :=
    le_lpRecourse (hp.2.2 u hu) fun y hy hyw ↦ aro_single_weak_duality G p.1 p.2 u y μ hy hyw hμ
  rw [aroBendersCut_apply, aroLpRecourse_apply]
  exact hWeak.trans
    (le_csSup (bddAbove_aroLpRecourse_image G U βpl βpv p.1 p.2) ⟨u, hu, rfl⟩)

/-- Exactness of the ARO Benders relaxed master problem when an accumulated cut is tight at the
master minimizer `(pStar, ηStar)`, reusing `Optimization.benders_exact_of_tight_cut`. -/
theorem aroBenders_exact_of_tight_cut [Fintype B] [Fintype L] [DecidableEq B]
    {ι : Type*} (G : DistributionGrid B L T R) (U : ForecastDeviation B T) (βpl βpv : ℝ)
    (cuts : ι → (InvestmentPlan B × (B → Fin T → ℝ)) → ℝ)
    (hCuts : Optimization.IsBendersCutFamily (AroMasterDomain G U βpl βpv)
      (fun p ↦ aroLpRecourse G U βpl βpv p.1 p.2) cuts)
    {pStar : InvestmentPlan B × (B → Fin T → ℝ)} {ηStar : ℝ}
    (hFeas : Optimization.BendersMasterFeasible (AroMasterDomain G U βpl βpv) cuts pStar ηStar)
    (hMin : IsMinOn (fun q : (InvestmentPlan B × (B → Fin T → ℝ)) × ℝ ↦
        Optimization.bendersMasterObj (fun p ↦ totalInvCost G p.1) q.1 q.2)
      (Optimization.bendersMasterFeasibleSet (AroMasterDomain G U βpl βpv) cuts) (pStar, ηStar))
    (hTight : ∃ k : ι, cuts k pStar = aroLpRecourse G U βpl βpv pStar.1 pStar.2) :
    ηStar = aroLpRecourse G U βpl βpv pStar.1 pStar.2 ∧
    IsMinOn (fun p ↦ aroLpObj G U βpl βpv p.1 p.2) (AroMasterDomain G U βpl βpv) pStar :=
  Optimization.benders_exact_of_tight_cut hCuts hFeas hMin hTight

/-- Finite cutting-plane convergence of ARO Benders decomposition (Algorithm 1): initialized with
a valid initial cut `initCut` (e.g., from nominal realization $\bar{u}$, `Article.tex:473, 506`),
given any sequence of relaxed master minimizers `(p t, η t)` over `initCut` together with
accumulated extreme-point cuts and extreme-point subproblem solutions `cutIdx t`, the algorithm
terminates in `N ≤ C.ncard` iterations with zero master-subproblem gap
`η N = aroLpRecourse G U kpl kpv (p N).1 (p N).2`, global master optimality
`IsMinOn (fun q ↦ aroLpObj G U kpl kpv q.1 q.2) (AroMasterDomain G U kpl kpv) (p N)`, and
attainment of `aroLpVal G U kpl kpv`. -/
theorem aroBenders_finite_termination [Fintype B] [Fintype L] [Fintype R]
    [DecidableEq B] [DecidableEq L] [DecidableEq R]
    (G : DistributionGrid B L T R) (U : ForecastDeviation B T) (kpl kpv : ℕ)
    (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t)
    (initCut : (InvestmentPlan B × (B → Fin T → ℝ)) → ℝ)
    (hInit : Optimization.IsBendersCut (AroMasterDomain G U kpl kpv)
      (fun q ↦ aroLpRecourse G U kpl kpv q.1 q.2) initCut)
    (p : ℕ → InvestmentPlan B × (B → Fin T → ℝ)) (η : ℕ → ℝ)
    (cutIdx : ℕ → BinaryUncChoice B T × AroDualVars B L T R)
    (hMaster : ∀ t : ℕ,
      let cuts : Option (Fin t) → (InvestmentPlan B × (B → Fin T → ℝ)) → ℝ :=
        Option.elim' initCut fun r ↦
          aroBendersCut G (realizeBinaryUnc U (cutIdx r).1) (cutIdx r).2
      Optimization.BendersMasterFeasible (AroMasterDomain G U kpl kpv) cuts (p t) (η t) ∧
      IsMinOn (fun q : (InvestmentPlan B × (B → Fin T → ℝ)) × ℝ ↦
          Optimization.bendersMasterObj (fun q' ↦ totalInvCost G q'.1) q.1 q.2)
        (Optimization.bendersMasterFeasibleSet (AroMasterDomain G U kpl kpv) cuts) (p t, η t))
    (hSub : ∀ t : ℕ,
      IsBudgetedBinaryChoice (kpl : ℝ) (kpv : ℝ) (cutIdx t).1 ∧
      (cutIdx t).2 ∈ aroDualExtremePoints G ∧
      aroBendersCut G (realizeBinaryUnc U (cutIdx t).1) (cutIdx t).2 (p t) =
        aroLpRecourse G U kpl kpv (p t).1 (p t).2) :
    let C : Set (BinaryUncChoice B T × AroDualVars B L T R) :=
      {c | IsBudgetedBinaryChoice (kpl : ℝ) (kpv : ℝ) c} ×ˢ aroDualExtremePoints G
    let nonterm : Set ℕ := {t | η t ≠ aroLpRecourse G U kpl kpv (p t).1 (p t).2}
    C.Finite ∧ Set.InjOn cutIdx nonterm ∧ nonterm.Finite ∧ nonterm.ncard ≤ C.ncard ∧
      ∃ N ≤ C.ncard,
        η N = aroLpRecourse G U kpl kpv (p N).1 (p N).2 ∧
        IsMinOn (fun q ↦ aroLpObj G U kpl kpv q.1 q.2) (AroMasterDomain G U kpl kpv) (p N) ∧
        aroLpObj G U kpl kpv (p N).1 (p N).2 = aroLpVal G U kpl kpv := by
  intro C nonterm
  have hPoolFin : C.Finite :=
    (finite_isBudgetedBinaryChoice B T (kpl : ℝ) (kpv : ℝ)).prod (finite_aroDualExtremePoints G)
  have hCutValid : ∀ r : ℕ, Optimization.IsBendersCut (AroMasterDomain G U kpl kpv)
      (fun q ↦ aroLpRecourse G U kpl kpv q.1 q.2)
      (aroBendersCut G (realizeBinaryUnc U (cutIdx r).1) (cutIdx r).2) := fun r ↦
    isBendersCut_aroBendersCut G U kpl kpv
      (realizeBinaryUnc_mem_decomposedBudgetedSet hPL hPV (hSub r).1)
      (aroDualFeasible_of_mem_aroDualExtremePoints (hSub r).2.1)
  have hCutsValid : ∀ t : ℕ, Optimization.IsBendersCutFamily (AroMasterDomain G U kpl kpv)
      (fun q ↦ aroLpRecourse G U kpl kpv q.1 q.2)
      (Option.elim' initCut fun r : Fin t ↦
        aroBendersCut G (realizeBinaryUnc U (cutIdx r).1) (cutIdx r).2) := fun t k q hq ↦ by
    cases k with
    | none => exact hInit q hq
    | some r => exact hCutValid r q hq
  have hEtaLe : ∀ t : ℕ, η t ≤ aroLpRecourse G U kpl kpv (p t).1 (p t).2 := fun t ↦ by
    have hM := hMaster t
    have hCand : (p t, aroLpRecourse G U kpl kpv (p t).1 (p t).2) ∈
        Optimization.bendersMasterFeasibleSet (AroMasterDomain G U kpl kpv)
          (Option.elim' initCut fun r : Fin t ↦
            aroBendersCut G (realizeBinaryUnc U (cutIdx r).1) (cutIdx r).2) :=
      Optimization.bendersMasterFeasible_self (hCutsValid t) hM.1.1
    have hMin := hM.2 hCand
    simp only [Set.mem_ofPred_eq, Optimization.bendersMasterObj_apply] at hMin
    linarith
  have hCut : ∀ r t, r < t → η r ≠ aroLpRecourse G U kpl kpv (p r).1 (p r).2 →
      aroBendersCut G (realizeBinaryUnc U (cutIdx r).1) (cutIdx r).2 (p t) ≤ η t := by
    intro r t hrt _
    exact (hMaster t).1.2 (some ⟨r, hrt⟩)
  have hStep : ∀ t, η t ≠ aroLpRecourse G U kpl kpv (p t).1 (p t).2 →
      (cutIdx t ∈ C ∧
        η t < aroBendersCut G (realizeBinaryUnc U (cutIdx t).1) (cutIdx t).2 (p t)) := by
    intro t ht
    refine ⟨⟨(hSub t).1, (hSub t).2.1⟩, ?_⟩
    rw [(hSub t).2.2]
    exact lt_of_le_of_ne (hEtaLe t) ht
  have hTerm := Optimization.cuttingPlane_finite_termination hPoolFin
    (fun q pt ↦ aroBendersCut G (realizeBinaryUnc U q.1) q.2 pt) p η cutIdx
    (fun t ↦ η t = aroLpRecourse G U kpl kpv (p t).1 (p t).2) hCut hStep
  obtain ⟨N, hNle, hDone⟩ := hTerm.2.2.2
  have hAllOpt : IsMinOn (fun q ↦ aroLpObj G U kpl kpv q.1 q.2)
      (AroMasterDomain G U kpl kpv) (p N) := by
    intro q hq
    have hM := hMaster N
    have hCand : (q, aroLpRecourse G U kpl kpv q.1 q.2) ∈
        Optimization.bendersMasterFeasibleSet (AroMasterDomain G U kpl kpv)
          (Option.elim' initCut fun r : Fin N ↦
            aroBendersCut G (realizeBinaryUnc U (cutIdx r).1) (cutIdx r).2) :=
      Optimization.bendersMasterFeasible_self (hCutsValid N) hq
    have hMin : totalInvCost G (p N).1 + η N ≤
        totalInvCost G q.1 + aroLpRecourse G U kpl kpv q.1 q.2 := hM.2 hCand
    simpa only [Set.mem_ofPred_eq, aroLpObj_apply, hDone] using hMin
  have hValEq : aroLpObj G U kpl kpv (p N).1 (p N).2 = aroLpVal G U kpl kpv := by
    rw [aroLpVal_eq]
    refine le_antisymm ?_ (csInf_le ?_ ⟨p N, (hMaster N).1.1, rfl⟩)
    · refine le_csInf ⟨aroLpObj G U kpl kpv (p N).1 (p N).2, p N, (hMaster N).1.1, rfl⟩ ?_
      rintro z ⟨q, hq, rfl⟩
      exact hAllOpt hq
    · refine ⟨aroLpObj G U kpl kpv (p N).1 (p N).2, fun z ⟨q, hq, hEq⟩ ↦ ?_⟩
      exact hEq ▸ hAllOpt hq
  exact ⟨hPoolFin, hTerm.1, hTerm.2.1, hTerm.2.2.1, N, hNle, hDone, hAllOpt, hValEq⟩

/-- Aggregated ARSO Benders optimality cut functional `(x, w) ↦ arsoDualObj G sc x w pl μ` for
scenario-indexed battery mode indicators `w : S → B → Fin T → ℝ`. -/
def arsoBendersCut [Fintype B] [Fintype L] [Fintype R] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (pl : B → Fin T → ℝ)
    (μ : S → AroDualVars B L T R) (p : InvestmentPlan B × (S → B → Fin T → ℝ)) : ℝ :=
  arsoDualObj G sc p.1 p.2 pl μ

@[simp, grind =]
theorem arsoBendersCut_apply [Fintype B] [Fintype L] [Fintype R] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (pl : B → Fin T → ℝ)
    (μ : S → AroDualVars B L T R) (p : InvestmentPlan B × (S → B → Fin T → ℝ)) :
    arsoBendersCut G sc pl μ p = arsoDualObj G sc p.1 p.2 pl μ := rfl

/-- Per-scenario multi-cut Benders functional for ARSO evaluated at a shared active load `pl` and
scenario `s` dual multiplier `ν`, using scenario `s` charging indicators `p.2 s`. -/
def arsoScenarioBendersCut [Fintype B] [Fintype L] [Fintype R]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (s : S) (pl : B → Fin T → ℝ)
    (ν : AroDualVars B L T R) (p : InvestmentPlan B × (S → B → Fin T → ℝ)) : ℝ :=
  aroDualObj (G.withLoadAndScenarioPv pl sc s) p.1 (p.2 s) ⟨pl, sc.pvAvail s⟩ ν

@[simp, grind =]
theorem arsoScenarioBendersCut_apply [Fintype B] [Fintype L] [Fintype R]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (s : S) (pl : B → Fin T → ℝ)
    (ν : AroDualVars B L T R) (p : InvestmentPlan B × (S → B → Fin T → ℝ)) :
    arsoScenarioBendersCut G sc s pl ν p =
      aroDualObj (G.withLoadAndScenarioPv pl sc s) p.1 (p.2 s) ⟨pl, sc.pvAvail s⟩ ν := rfl

/-- Summing the per-scenario multi-cuts `arsoScenarioBendersCut` over `s : S` recovers the coupled
ARSO Benders cut `arsoBendersCut`. -/
theorem sum_arsoScenarioBendersCut_eq_arsoBendersCut [Fintype B] [Fintype L] [Fintype R]
    [Fintype S] (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (pl : B → Fin T → ℝ)
    (μ : S → AroDualVars B L T R) (p : InvestmentPlan B × (S → B → Fin T → ℝ)) :
    (∑ s : S, arsoScenarioBendersCut G sc s pl (μ s) p) = arsoBendersCut G sc pl μ p := by
  rw [arsoBendersCut_apply, arsoDualObj_apply]
  rfl

/-- Per-scenario cut validity: for any fixed `pl` and scenario-dual feasible `ν`,
`arsoScenarioBendersCut` underestimates `sc.prob s * lpRecourse` on `ArsoMasterDomain`. -/
theorem isBendersCut_arsoScenarioBendersCut [Fintype B] [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (U : ForecastDeviation B T)
    (βpl : ℝ) (s : S) (hsProb : 0 ≤ sc.prob s)
    {pl : B → Fin T → ℝ} (hpl : pl ∈ decomposedLoadSet U βpl)
    {ν : AroDualVars B L T R} (hν : AroDualFeasible (G.withScaledScenario sc s) ν) :
    Optimization.IsBendersCut (ArsoMasterDomain G sc U βpl)
      (fun p ↦ sc.prob s * lpRecourse (G.withLoadAndScenarioPv pl sc s) p.1 (p.2 s))
      (arsoScenarioBendersCut G sc s pl ν) := by
  intro p hp
  dsimp only
  rw [arsoScenarioBendersCut_apply]
  rcases hsProb.eq_or_lt with hp0 | hpPos
  · obtain ⟨y, hy, hyw⟩ := hp.2.2 pl hpl s
    have hw := arso_scenario_weak_duality G sc s p.1 (p.2 s) pl y ν hy hyw hν
    rw [← hp0, zero_mul] at hw ⊢; exact hw
  · rw [← div_le_iff₀' hpPos]
    refine le_lpRecourse (hp.2.2 pl hpl s) fun y hy hyw ↦ ?_
    rw [div_le_iff₀' hpPos]
    exact arso_scenario_weak_duality G sc s p.1 (p.2 s) pl y ν hy hyw hν

/-- Validity of `arsoBendersCut G sc pl μ` as a Benders optimality cut underestimating
`arsoLpRecourse` on `ArsoMasterDomain`. -/
theorem isBendersCut_arsoBendersCut [Fintype B] [Fintype L] [Fintype R] [Fintype S]
    [DecidableEq B] (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
    (U : ForecastDeviation B T) (βpl : ℝ) (hProb : ∀ s : S, 0 ≤ sc.prob s)
    {pl : B → Fin T → ℝ} (hpl : pl ∈ decomposedLoadSet U βpl)
    {μ : S → AroDualVars B L T R} (hμ : ArsoDualFeasible G sc μ) :
    Optimization.IsBendersCut (ArsoMasterDomain G sc U βpl)
      (fun p ↦ arsoLpRecourse G sc U βpl p.1 p.2) (arsoBendersCut G sc pl μ) := by
  intro p hp
  dsimp only
  rw [← sum_arsoScenarioBendersCut_eq_arsoBendersCut]
  have hSumLe : (∑ s : S, arsoScenarioBendersCut G sc s pl (μ s) p) ≤
      ∑ s : S, sc.prob s * lpRecourse (G.withLoadAndScenarioPv pl sc s) p.1 (p.2 s) :=
    Finset.sum_le_sum fun s _ ↦
      isBendersCut_arsoScenarioBendersCut G sc U βpl s (hProb s) hpl (hμ s) p hp
  rw [arsoLpRecourse_apply]
  exact hSumLe.trans (le_csSup (bddAbove_arsoLpRecourse_image G sc U βpl hProb p.1 p.2)
    ⟨pl, hpl, rfl⟩)

/-- Exactness of ARSO Benders decomposition when an accumulated aggregated cut is tight at the
master minimizer `(pStar, ηStar)`. -/
theorem arsoBenders_exact_of_tight_cut [Fintype B] [Fintype L] [Fintype S]
    [DecidableEq B] {ι : Type*} (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
    (U : ForecastDeviation B T) (βpl : ℝ)
    (cuts : ι → (InvestmentPlan B × (S → B → Fin T → ℝ)) → ℝ)
    (hCuts : Optimization.IsBendersCutFamily (ArsoMasterDomain G sc U βpl)
      (fun p ↦ arsoLpRecourse G sc U βpl p.1 p.2) cuts)
    {pStar : InvestmentPlan B × (S → B → Fin T → ℝ)} {ηStar : ℝ}
    (hFeas : Optimization.BendersMasterFeasible (ArsoMasterDomain G sc U βpl) cuts pStar ηStar)
    (hMin : IsMinOn (fun q : (InvestmentPlan B × (S → B → Fin T → ℝ)) × ℝ ↦
        Optimization.bendersMasterObj (fun p ↦ totalInvCost G p.1) q.1 q.2)
      (Optimization.bendersMasterFeasibleSet (ArsoMasterDomain G sc U βpl) cuts) (pStar, ηStar))
    (hTight : ∃ k : ι, cuts k pStar = arsoLpRecourse G sc U βpl pStar.1 pStar.2) :
    ηStar = arsoLpRecourse G sc U βpl pStar.1 pStar.2 ∧
    IsMinOn (fun p ↦ arsoLpObj G sc U βpl p.1 p.2) (ArsoMasterDomain G sc U βpl) pStar :=
  Optimization.benders_exact_of_tight_cut hCuts hFeas hMin hTight

/-- Finite cutting-plane convergence of coupled ARSO Benders decomposition using single aggregated
optimality cuts `arsoBendersCut`: initialized with a valid initial cut `initCut`
(`Article.tex:473, 506`), given any sequence of relaxed master minimizers `(p t, η t)` and
extreme-point subproblem solutions `cutIdx t`, the algorithm terminates in `N ≤ C.ncard`
iterations with `η N = arsoLpRecourse G sc U kpl (p N).1 (p N).2`, master optimality
`IsMinOn (fun q ↦ arsoLpObj G sc U kpl q.1 q.2) (ArsoMasterDomain G sc U kpl) (p N)`, and
attainment of `arsoLpVal G sc U kpl`. -/
theorem arsoBenders_finite_termination [Fintype B] [Fintype L] [Fintype R] [Fintype S]
    [DecidableEq B] [DecidableEq L] [DecidableEq R]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (U : ForecastDeviation B T)
    (kpl : ℕ) (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (hProb : ∀ s : S, 0 ≤ sc.prob s)
    (initCut : (InvestmentPlan B × (S → B → Fin T → ℝ)) → ℝ)
    (hInit : Optimization.IsBendersCut (ArsoMasterDomain G sc U kpl)
      (fun q ↦ arsoLpRecourse G sc U kpl q.1 q.2) initCut)
    (p : ℕ → InvestmentPlan B × (S → B → Fin T → ℝ)) (η : ℕ → ℝ)
    (cutIdx : ℕ → BinaryUncChoice B T × (S → AroDualVars B L T R))
    (hMaster : ∀ t : ℕ,
      let cuts : Option (Fin t) → (InvestmentPlan B × (S → B → Fin T → ℝ)) → ℝ :=
        Option.elim' initCut fun r ↦
          arsoBendersCut G sc (realizeBinaryUnc U (cutIdx r).1).pl (cutIdx r).2
      Optimization.BendersMasterFeasible (ArsoMasterDomain G sc U kpl) cuts (p t) (η t) ∧
      IsMinOn (fun q : (InvestmentPlan B × (S → B → Fin T → ℝ)) × ℝ ↦
          Optimization.bendersMasterObj (fun q' ↦ totalInvCost G q'.1) q.1 q.2)
        (Optimization.bendersMasterFeasibleSet (ArsoMasterDomain G sc U kpl) cuts) (p t, η t))
    (hSub : ∀ t : ℕ,
      IsBudgetedBinaryChoice (kpl : ℝ) ((0 : ℕ) : ℝ) (cutIdx t).1 ∧
      (cutIdx t).2 ∈ arsoDualExtremePoints G sc ∧
      arsoBendersCut G sc (realizeBinaryUnc U (cutIdx t).1).pl (cutIdx t).2 (p t) =
        arsoLpRecourse G sc U kpl (p t).1 (p t).2) :
    let C : Set (BinaryUncChoice B T × (S → AroDualVars B L T R)) :=
      {c | IsBudgetedBinaryChoice (kpl : ℝ) ((0 : ℕ) : ℝ) c} ×ˢ arsoDualExtremePoints G sc
    let nonterm : Set ℕ := {t | η t ≠ arsoLpRecourse G sc U kpl (p t).1 (p t).2}
    C.Finite ∧ Set.InjOn cutIdx nonterm ∧ nonterm.Finite ∧ nonterm.ncard ≤ C.ncard ∧
      ∃ N ≤ C.ncard,
        η N = arsoLpRecourse G sc U kpl (p N).1 (p N).2 ∧
        IsMinOn (fun q ↦ arsoLpObj G sc U kpl q.1 q.2) (ArsoMasterDomain G sc U kpl) (p N) ∧
        arsoLpObj G sc U kpl (p N).1 (p N).2 = arsoLpVal G sc U kpl := by
  intro C nonterm
  have hPoolFin : C.Finite :=
    (finite_isBudgetedBinaryChoice B T (kpl : ℝ) ((0 : ℕ) : ℝ)).prod
      (finite_arsoDualExtremePoints G sc)
  let U' : ForecastDeviation B T := { U with nomPV := fun _ ↦ 1, devPV := fun _ ↦ 1 }
  have hPV' : ∀ t, 0 < U'.devPV t ∧ U'.devPV t ≤ U'.nomPV t := fun _ ↦ by norm_num
  have hPlMem : ∀ r : ℕ,
      (realizeBinaryUnc U (cutIdx r).1).pl ∈ decomposedLoadSet U (kpl : ℝ) := by
    intro r
    have h := (mem_decomposedBudgetedSet_iff.mp
      (realizeBinaryUnc_mem_decomposedBudgetedSet (U := U') hPL hPV' (hSub r).1)).1
    rw [mem_decomposedLoadSet_iff] at h ⊢
    exact h
  have hCutValid : ∀ r : ℕ, Optimization.IsBendersCut (ArsoMasterDomain G sc U kpl)
      (fun q ↦ arsoLpRecourse G sc U kpl q.1 q.2)
      (arsoBendersCut G sc (realizeBinaryUnc U (cutIdx r).1).pl (cutIdx r).2) := fun r ↦
    isBendersCut_arsoBendersCut G sc U kpl hProb (hPlMem r)
      (arsoDualFeasible_of_mem_arsoDualExtremePoints (hSub r).2.1)
  have hCutsValid : ∀ t : ℕ, Optimization.IsBendersCutFamily (ArsoMasterDomain G sc U kpl)
      (fun q ↦ arsoLpRecourse G sc U kpl q.1 q.2)
      (Option.elim' initCut fun r : Fin t ↦
        arsoBendersCut G sc (realizeBinaryUnc U (cutIdx r).1).pl (cutIdx r).2) := fun t k q hq ↦ by
    cases k with
    | none => exact hInit q hq
    | some r => exact hCutValid r q hq
  have hEtaLe : ∀ t : ℕ, η t ≤ arsoLpRecourse G sc U kpl (p t).1 (p t).2 := fun t ↦ by
    have hM := hMaster t
    have hCand : (p t, arsoLpRecourse G sc U kpl (p t).1 (p t).2) ∈
        Optimization.bendersMasterFeasibleSet (ArsoMasterDomain G sc U kpl)
          (Option.elim' initCut fun r : Fin t ↦
            arsoBendersCut G sc (realizeBinaryUnc U (cutIdx r).1).pl (cutIdx r).2) :=
      Optimization.bendersMasterFeasible_self (hCutsValid t) hM.1.1
    have hMin := hM.2 hCand
    simp only [Set.mem_ofPred_eq, Optimization.bendersMasterObj_apply] at hMin
    linarith
  have hCut : ∀ r t, r < t → η r ≠ arsoLpRecourse G sc U kpl (p r).1 (p r).2 →
      arsoBendersCut G sc (realizeBinaryUnc U (cutIdx r).1).pl (cutIdx r).2 (p t) ≤ η t := by
    intro r t hrt _
    exact (hMaster t).1.2 (some ⟨r, hrt⟩)
  have hStep : ∀ t, η t ≠ arsoLpRecourse G sc U kpl (p t).1 (p t).2 →
      (cutIdx t ∈ C ∧
        η t < arsoBendersCut G sc (realizeBinaryUnc U (cutIdx t).1).pl (cutIdx t).2 (p t)) := by
    intro t ht
    refine ⟨⟨(hSub t).1, (hSub t).2.1⟩, ?_⟩
    rw [(hSub t).2.2]
    exact lt_of_le_of_ne (hEtaLe t) ht
  have hTerm := Optimization.cuttingPlane_finite_termination hPoolFin
    (fun q pt ↦ arsoBendersCut G sc (realizeBinaryUnc U q.1).pl q.2 pt) p η cutIdx
    (fun t ↦ η t = arsoLpRecourse G sc U kpl (p t).1 (p t).2) hCut hStep
  obtain ⟨N, hNle, hDone⟩ := hTerm.2.2.2
  have hAllOpt : IsMinOn (fun q ↦ arsoLpObj G sc U kpl q.1 q.2)
      (ArsoMasterDomain G sc U kpl) (p N) := by
    intro q hq
    have hM := hMaster N
    have hCand : (q, arsoLpRecourse G sc U kpl q.1 q.2) ∈
        Optimization.bendersMasterFeasibleSet (ArsoMasterDomain G sc U kpl)
          (Option.elim' initCut fun r : Fin N ↦
            arsoBendersCut G sc (realizeBinaryUnc U (cutIdx r).1).pl (cutIdx r).2) :=
      Optimization.bendersMasterFeasible_self (hCutsValid N) hq
    have hMin : totalInvCost G (p N).1 + η N ≤
        totalInvCost G q.1 + arsoLpRecourse G sc U kpl q.1 q.2 := hM.2 hCand
    simpa only [Set.mem_ofPred_eq, arsoLpObj_apply, hDone] using hMin
  have hValEq : arsoLpObj G sc U kpl (p N).1 (p N).2 = arsoLpVal G sc U kpl := by
    rw [arsoLpVal_eq]
    refine le_antisymm ?_ (csInf_le ?_ ⟨p N, (hMaster N).1.1, rfl⟩)
    · refine le_csInf ⟨arsoLpObj G sc U kpl (p N).1 (p N).2, p N, (hMaster N).1.1, rfl⟩ ?_
      rintro z ⟨q, hq, rfl⟩
      exact hAllOpt hq
    · refine ⟨arsoLpObj G sc U kpl (p N).1 (p N).2, fun z ⟨q, hq, hEq⟩ ↦ ?_⟩
      exact hEq ▸ hAllOpt hq
  exact ⟨hPoolFin, hTerm.1, hTerm.2.1, hTerm.2.2.1, N, hNle, hDone, hAllOpt, hValEq⟩

/-- Failure of multi-cut lower-bounding across varying worst-case loads when `kpl > 0`: even on a
1-bus, 2-period, 2-scenario grid with exact per-scenario cuts from `decomposedLoadSet U 1`,
requiring `arsoScenarioBendersCut G sc s pl s (μ s) (x, w) ≤ η s` for all `s` forces
`20 ≤ ∑ s, η s` whereas the true coupled recourse is `arsoLpRecourse = 15`. -/
theorem exists_arsoMultiCut_exceeds_arsoLpRecourse :
    ∃ (G : DistributionGrid (Fin 1) (Fin 0) 2 (Fin 1))
      (sc : ScenarioEnsemble (Fin 1) (Fin 2) 2) (U : ForecastDeviation (Fin 1) 2)
      (x : InvestmentPlan (Fin 1)) (w : Fin 2 → Fin 1 → Fin 2 → ℝ)
      (plSc : Fin 2 → Fin 1 → Fin 2 → ℝ) (μSc : Fin 2 → AroDualVars (Fin 1) (Fin 0) 2 (Fin 1)),
      Optimization.IsProbWeights sc.prob ∧
      (x, w) ∈ ArsoMasterDomain G sc U 1 ∧
      (∀ s : Fin 2, plSc s ∈ decomposedLoadSet U 1) ∧
      (∀ s : Fin 2, AroDualFeasible (G.withScaledScenario sc s) (μSc s)) ∧
      arsoLpRecourse G sc U 1 x w < ∑ s : Fin 2, arsoScenarioBendersCut G sc s (plSc s) (μSc s)
        (x, w) := by
  let G : DistributionGrid (Fin 1) (Fin 0) 2 (Fin 1) := {
    fromBus := Fin.elim0, toBus := Fin.elim0, lineRes := Fin.elim0, lineReact := Fin.elim0,
    thermA := ![0], thermB := ![0], thermC := ![0], lineSmax := Fin.elim0,
    loadP := ![ ![1, 1] ], loadQ := ![ ![0, 0] ], genPmax := ![10],
    genQmin := ![0], genQmax := ![0], voltMin := ![1], voltMax := ![1],
    angleMin := ![0], angleMax := ![0], pvAvail := ![0, 0],
    socMin := 0, socMax := 0, socInit := 0, effCh := 1, effDs := 1,
    maxBatPower := 0, deltaT := 1, capMin := 0, capMax := 0,
    maxPvCount := 0, maxBatCount := 0, pvMargCost := ![0], pvInstCost := ![0],
    batMargCost := ![0], batInstCost := ![0], gridPrice := ![ ![10, 0] ],
    pvOpCost := 0, batOpCost := 0 }
  let sc : ScenarioEnsemble (Fin 1) (Fin 2) 2 := {
    prob := ![1 / 2, 1 / 2],
    loadP := ![ ![ ![1, 1] ], ![ ![1, 1] ] ],
    loadQ := ![ ![ ![0, 0] ], ![ ![0, 0] ] ],
    pvAvail := ![ ![0, 0], ![0, 0] ],
    gridPrice := ![ ![ ![10, 0] ], ![ ![0, 10] ] ] }
  let U : ForecastDeviation (Fin 1) 2 := {
    nomPL := ![ ![1, 1] ], devPL := ![ ![1, 1] ], nomPV := ![0, 0], devPV := ![0, 0] }
  let x : InvestmentPlan (Fin 1) := { nuPv := 0, nuBat := 0, gammaPv := 0, gammaBat := 0 }
  let w : Fin 2 → Fin 1 → Fin 2 → ℝ := fun _ ↦ ![ ![0, 0] ]
  let pl0 : Fin 1 → Fin 2 → ℝ := ![ ![2, 1] ]
  let pl1 : Fin 1 → Fin 2 → ℝ := ![ ![1, 2] ]
  let plSc : Fin 2 → Fin 1 → Fin 2 → ℝ := ![pl0, pl1]
  let μ0 : AroDualVars (Fin 1) (Fin 0) 2 (Fin 1) := {
    a := ![ ![-5, 0] ], b := 0, c := Fin.elim0, d := Fin.elim0, e := Fin.elim0, f := 0,
    gMin := 0, gMax := 0, hMin := 0, hMax := 0, iDual := ![ ![-5, 0] ], j := 0, kMin := 0,
    kMax := 0, lDual := 0, mDual := ![ ![-5, 0] ], nMin := 0, nMax := 0 }
  let μ1 : AroDualVars (Fin 1) (Fin 0) 2 (Fin 1) := {
    a := ![ ![0, -5] ], b := 0, c := Fin.elim0, d := Fin.elim0, e := Fin.elim0, f := 0,
    gMin := 0, gMax := 0, hMin := 0, hMax := 0, iDual := ![ ![0, -5] ], j := 0, kMin := 0,
    kMax := 0, lDual := 0, mDual := ![ ![0, -5] ], nMin := 0, nMax := 0 }
  let μSc : Fin 2 → AroDualVars (Fin 1) (Fin 0) 2 (Fin 1) := ![μ0, μ1]
  have hProb : Optimization.IsProbWeights sc.prob := by
    rw [Optimization.isProbWeights_iff]
    exact ⟨fun s ↦ by fin_cases s <;> norm_num [sc], by norm_num [Fin.sum_univ_two, sc]⟩
  have hx : IsInvestmentFeasible G x := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i; exact Optimization.isBinary_zero
    · fin_cases i; exact Optimization.isBinary_zero
    · fin_cases i; simp [G, x]
    · simp [G, x]
    · fin_cases i; simp [G, x]
    · simp [G, x]
  have hFeas : ∀ pl ∈ decomposedLoadSet U 1, ∀ s : Fin 2,
      ∃ y : DispatchSchedule (Fin 1) (Fin 0) 2,
        IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x y ∧ y.w = w s := by
    intro pl hpl s
    rw [mem_decomposedLoadSet_iff] at hpl
    have hBox0 : pl 0 0 ≤ 2 := by
      have h := (abs_le.mp (hpl.2.1 0 0)).2; simp only [U] at h; norm_num at h; linarith
    have hBox1 : pl 0 1 ≤ 2 := by
      have h := (abs_le.mp (hpl.2.1 0 1)).2; simp only [U] at h; norm_num at h; linarith
    let y : DispatchSchedule (Fin 1) (Fin 0) 2 := {
      pg := pl, pv := 0, ch := 0, ds := 0, soc := 0, v := 1, angle := 0, w := w s, qg := 0,
      lineP := Fin.elim0, lineQ := Fin.elim0 }
    refine ⟨y, ?_, rfl⟩
    rw [isContinuousDispatchFeasible_iff]
    refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, fun i t ↦ ?_,
      fun i t ↦ ?_, fun i _ ↦ ?_, fun i _ _ ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_⟩
    · fin_cases i; simp [y, netActiveInj_apply]
    · fin_cases i; fin_cases t <;> fin_cases s <;>
        simp [DistributionGrid.withLoadAndScenarioPv_def, G, y, netReactiveInj_apply, sc]
    · fin_cases i
      fin_cases t <;> · simp [DistributionGrid.withLoadAndScenarioPv_def, G, y]; linarith
    · fin_cases i; simp [DistributionGrid.withLoadAndScenarioPv_def, G, y]
    · fin_cases i; simp [DistributionGrid.withLoadAndScenarioPv_def, G, y]
    · fin_cases i; simp [DistributionGrid.withLoadAndScenarioPv_def, G, y]
    · fin_cases i; fin_cases t <;> fin_cases s <;>
        simp [DistributionGrid.withLoadAndScenarioPv_def, G, x, y, sc]
    · fin_cases i; simp [DistributionGrid.withLoadAndScenarioPv_def, G, x, y]
    · fin_cases i; simp [DistributionGrid.withLoadAndScenarioPv_def, G, y]
    · fin_cases i; simp [DistributionGrid.withLoadAndScenarioPv_def, G, x, y]
    · fin_cases i; simp [DistributionGrid.withLoadAndScenarioPv_def, G, y, w]
    · fin_cases i; simp [DistributionGrid.withLoadAndScenarioPv_def, G, x, y, w]
    · fin_cases i; fin_cases t <;> simp [y, w, x]
    · exact hpl.1 i t
    · simp [y]
    · simp [y]
    · simp [y]
    · simp [y]
    · fin_cases i; fin_cases t <;> norm_num [y, w]
  have hwBin : ∀ s i t, Optimization.IsBinary (w s i t) := fun s i t ↦ by
    fin_cases i; fin_cases t <;> exact Optimization.isBinary_zero
  have hplMem : ∀ s : Fin 2, plSc s ∈ decomposedLoadSet U 1 := fun s ↦ by
    rw [mem_decomposedLoadSet_iff]
    fin_cases s
    · refine ⟨fun i t ↦ by fin_cases i; fin_cases t <;> norm_num [plSc, pl0],
        fun i t ↦ by fin_cases i; (fin_cases t <;> simp [plSc, pl0, U]); norm_num,
        fun i ↦ by fin_cases i; simp [Fin.sum_univ_two, plSc, pl0, U]; norm_num⟩
    · refine ⟨fun i t ↦ by fin_cases i; fin_cases t <;> norm_num [plSc, pl1],
        fun i t ↦ by fin_cases i; (fin_cases t <;> simp [plSc, pl1, U]); norm_num,
        fun i ↦ by fin_cases i; simp [Fin.sum_univ_two, plSc, pl1, U]; norm_num⟩
  have hDual0 : AroDualFeasible (G.withScaledScenario sc 0) μ0 := by
    rw [aroDualFeasible_iff]
    refine ⟨fun l ↦ Fin.elim0 l, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun i t ↦ by fin_cases i; fin_cases t <;> norm_num [μ0],
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun i t ↦ by fin_cases i; fin_cases t <;> norm_num [μ0],
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun i t ↦ by fin_cases i; fin_cases t <;> [(simp [G, sc, μ0]; norm_num); simp [G, sc, μ0]],
      fun i t ↦ by fin_cases i; fin_cases t <;> simp [G, sc, μ0],
      fun i t ↦ by fin_cases i; fin_cases t <;> simp [G, sc, μ0],
      fun i t ↦ by fin_cases i; fin_cases t <;> simp [G, sc, μ0],
      fun _ _ ↦ by split_ifs <;> simp [μ0],
      fun _ _ ↦ by simp [μ0], fun _ _ ↦ by simp [μ0], fun _ _ ↦ by simp [μ0],
      fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l⟩
  have hDual1 : AroDualFeasible (G.withScaledScenario sc 1) μ1 := by
    rw [aroDualFeasible_iff]
    refine ⟨fun l ↦ Fin.elim0 l, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun i t ↦ by fin_cases i; fin_cases t <;> norm_num [μ1],
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun i t ↦ by fin_cases i; fin_cases t <;> norm_num [μ1],
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun i t ↦ by fin_cases i; fin_cases t <;> [simp [G, sc, μ1]; (simp [G, sc, μ1]; norm_num)],
      fun i t ↦ by fin_cases i; fin_cases t <;> simp [G, sc, μ1],
      fun i t ↦ by fin_cases i; fin_cases t <;> simp [G, sc, μ1],
      fun i t ↦ by fin_cases i; fin_cases t <;> simp [G, sc, μ1],
      fun _ _ ↦ by split_ifs <;> simp [μ1],
      fun _ _ ↦ by simp [μ1], fun _ _ ↦ by simp [μ1], fun _ _ ↦ by simp [μ1],
      fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l⟩
  have hDual : ∀ s : Fin 2, AroDualFeasible (G.withScaledScenario sc s) (μSc s) := fun s ↦ by
    fin_cases s
    · exact hDual0
    · exact hDual1
  have hCostEq : ∀ (pl : Fin 1 → Fin 2 → ℝ) (s : Fin 2)
      (y : DispatchSchedule (Fin 1) (Fin 0) 2),
      IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x y → y.w = w s →
      totalOpCost (G.withLoadAndScenarioPv pl sc s) y =
        (if s = 0 then 10 * pl 0 0 else 10 * pl 0 1) := by
    intro pl s y hy _
    rw [isContinuousDispatchFeasible_iff] at hy
    rcases hy with ⟨hp, -, -, -, -, -, -, -, -, hpv, -, -, -, hch, hds, -, -, hpv0, hch0, hds0, -,
      _⟩
    have hpvEq : ∀ t : Fin 2, y.pv 0 t = 0 := fun t ↦ by
      have h1 := hpv 0 t; have h2 := hpv0 0 t
      have hsc0 : sc.pvAvail s t = 0 := by fin_cases s <;> fin_cases t <;> rfl
      simp only [DistributionGrid.withLoadAndScenarioPv_pvAvail, hsc0, zero_mul] at h1
      linarith
    have hchEq : ∀ t : Fin 2, y.ch 0 t = 0 := fun t ↦ by
      have h1 := hch 0 t; have h2 := hch0 0 t
      simp only [G, DistributionGrid.withLoadAndScenarioPv_maxBatPower, zero_mul] at h1; linarith
    have hdsEq : ∀ t : Fin 2, y.ds 0 t = 0 := fun t ↦ by
      have h1 := hds 0 t; have h2 := hds0 0 t
      simp only [G, DistributionGrid.withLoadAndScenarioPv_maxBatPower, zero_mul, sub_zero] at h1
      linarith
    have hpgEq : ∀ t : Fin 2, y.pg 0 t = pl 0 t := fun t ↦ by
      have h := hp 0 t
      rw [Finset.sum_eq_zero (fun l _ ↦ Fin.elim0 l),
        Finset.sum_eq_zero (fun l _ ↦ Fin.elim0 l)] at h
      simp only [netActiveInj_apply, DistributionGrid.withLoadAndScenarioPv_loadP, hpvEq t,
        hchEq t, hdsEq t] at h
      linarith
    rw [totalOpCost_eq, Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [slotOpCost_apply, DistributionGrid.withLoadAndScenarioPv_gridPrice,
      DistributionGrid.withLoadAndScenarioPv_pvOpCost,
      DistributionGrid.withLoadAndScenarioPv_batOpCost, G, hpgEq 0, hpgEq 1, hpvEq 0, hpvEq 1,
      hdsEq 0, hdsEq 1, mul_zero, add_zero]
    fin_cases s <;> simp [sc]
  have hRecEq : ∀ pl ∈ decomposedLoadSet U 1, ∀ s : Fin 2,
      lpRecourse (G.withLoadAndScenarioPv pl sc s) x (w s) =
        (if s = 0 then 10 * pl 0 0 else 10 * pl 0 1) := by
    intro pl hpl s
    obtain ⟨y, hy, hyw⟩ := hFeas pl hpl s
    refine le_antisymm ?_ ?_
    · exact (lpRecourse_le (bddBelow_lpRecourse_set _ x (w s)) hy hyw).trans_eq
        (hCostEq pl s y hy hyw)
    · exact le_lpRecourse ⟨y, hy, hyw⟩ fun y' hy' hyw' ↦ (hCostEq pl s y' hy' hyw').ge
  have hCoupledLe : arsoLpRecourse G sc U 1 x w ≤ 15 := by
    rw [arsoLpRecourse_apply]
    refine csSup_le ⟨_, pl0, hplMem 0, rfl⟩ ?_
    rintro _ ⟨pl, hpl, rfl⟩
    dsimp only
    rw [Fin.sum_univ_two, hRecEq pl hpl 0, hRecEq pl hpl 1]
    simp only [↓reduceIte, Fin.reduceEq, sc, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mem_decomposedLoadSet_iff] at hpl
    have hsum := hpl.2.2 0
    rw [Fin.sum_univ_two] at hsum
    simp only [U, Matrix.cons_val_zero, Matrix.cons_val_one, div_one] at hsum
    have hsumLe : (pl 0 0 - 1) + (pl 0 1 - 1) ≤ 1 :=
      (add_le_add (le_abs_self _) (le_abs_self _)).trans hsum
    linarith
  have hMultiSum : (∑ s : Fin 2, arsoScenarioBendersCut G sc s (plSc s) (μSc s) (x, w)) = 20 := by
    rw [Fin.sum_univ_two]
    simp only [arsoScenarioBendersCut_apply, aroDualObj_apply, Fin.sum_univ_one, Fin.sum_univ_two,
      plSc, μSc, pl0, pl1, μ0, μ1, x, w, G, sc, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨G, sc, U, x, w, plSc, μSc, hProb, ⟨hx, hwBin, hFeas⟩, hplMem, hDual, by linarith⟩

end BendersCutsAndConvergence

/-! ### 2. Upper-Bound Update Sign Errata in Algorithms 1 and 2 and Joint Witness -/

section AlgorithmUbErrataAndWitness

variable {S : Type*}

/-- Repaired ARO Benders upper-bound update rule `min ub (lb - η + θ)` (equivalently
`min ub (c_I^T x_hat + θ)` when `lb = c_I^T x_hat + η`), correcting Algorithm 1 Step 6. -/
def correctedBendersUbUpdate (ub lb η θ : ℝ) : ℝ :=
  Optimization.bendersUpperBoundUpdate ub (lb - η + θ)

@[simp, grind =]
theorem correctedBendersUbUpdate_apply (ub lb η θ : ℝ) :
    correctedBendersUbUpdate ub lb η θ = min ub (lb - η + θ) := rfl

/-- Literal Algorithm 1 Step 6 (`Article.tex` line 523) upper-bound update rule
`min ub (lb - (η + θ))`, which subtracts `θ` instead of adding `θ`. -/
def literalAlgorithm1UbUpdate (ub lb η θ : ℝ) : ℝ :=
  min ub (lb - (η + θ))

@[simp, grind =]
theorem literalAlgorithm1UbUpdate_apply (ub lb η θ : ℝ) :
    literalAlgorithm1UbUpdate ub lb η θ = min ub (lb - (η + θ)) := rfl

/-- Soundness of `correctedBendersUbUpdate`: if `zStar ≤ ub`, `lb = invCost + η`, and
`zStar ≤ invCost + θ`, then `zStar ≤ correctedBendersUbUpdate ub lb η θ`. -/
theorem le_correctedBendersUbUpdate {zStar ub lb invCost η θ : ℝ}
    (hUb : zStar ≤ ub) (hLbEq : lb = invCost + η) (hCand : zStar ≤ invCost + θ) :
    zStar ≤ correctedBendersUbUpdate ub lb η θ := by
  rw [correctedBendersUbUpdate_apply, hLbEq]
  exact le_min hUb (by linarith)

/-- Counterexample on a concrete 1-bus ARO instance showing `literalAlgorithm1UbUpdate` produces
`ub' = -10 < 10 = aroLpVal` and `ub' ≤ lb = 0` (premature termination in Step 1 of Algorithm 1). -/
theorem exists_literalAlgorithm1UbUpdate_invalid :
    ∃ (G : DistributionGrid (Fin 1) (Fin 0) 1 (Fin 1)) (U : ForecastDeviation (Fin 1) 1)
      (x : InvestmentPlan (Fin 1)) (w : Fin 1 → Fin 1 → ℝ) (ub η : ℝ),
      let lb := totalInvCost G x + η
      let θ := aroLpRecourse G U 0 0 x w
      let zStar := aroLpVal G U 0 0
      (x, w) ∈ AroMasterDomain G U 0 0 ∧
      lb ≤ zStar ∧ zStar ≤ ub ∧ zStar ≤ correctedBendersUbUpdate ub lb η θ ∧
      literalAlgorithm1UbUpdate ub lb η θ < zStar ∧
      literalAlgorithm1UbUpdate ub lb η θ ≤ lb := by
  let G : DistributionGrid (Fin 1) (Fin 0) 1 (Fin 1) := {
    fromBus := Fin.elim0, toBus := Fin.elim0, lineRes := Fin.elim0, lineReact := Fin.elim0,
    thermA := ![0], thermB := ![0], thermC := ![0], lineSmax := Fin.elim0,
    loadP := ![![1]], loadQ := ![![0]], genPmax := ![10],
    genQmin := ![0], genQmax := ![0], voltMin := ![1], voltMax := ![1],
    angleMin := ![0], angleMax := ![0], pvAvail := ![0],
    socMin := 0, socMax := 0, socInit := 0, effCh := 1, effDs := 1,
    maxBatPower := 0, deltaT := 1, capMin := 0, capMax := 0,
    maxPvCount := 0, maxBatCount := 0, pvMargCost := ![0], pvInstCost := ![0],
    batMargCost := ![0], batInstCost := ![0], gridPrice := ![![10]],
    pvOpCost := 0, batOpCost := 0 }
  let U : ForecastDeviation (Fin 1) 1 := {
    nomPL := ![![1]], devPL := ![![1]], nomPV := ![1], devPV := ![1] }
  let x₀ : InvestmentPlan (Fin 1) := {
    nuPv := ![0], nuBat := ![0], gammaPv := ![0], gammaBat := ![0] }
  let w₀ : Fin 1 → Fin 1 → ℝ := ![![0]]
  have hPL : ∀ (i : Fin 1) (t : Fin 1), 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t := by
    intro i t; fin_cases i; fin_cases t; simp [U]
  have hPV : ∀ t : Fin 1, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t := by
    intro t; fin_cases t; simp [U]
  have hx₀ : IsInvestmentFeasible G x₀ := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i; exact Optimization.isBinary_zero
    · fin_cases i; exact Optimization.isBinary_zero
    · fin_cases i; simp [G, x₀]
    · simp [G, x₀]
    · fin_cases i; simp [G, x₀]
    · simp [G, x₀]
  have hw₀ : ∀ i t, Optimization.IsBinary (w₀ i t) := fun i t ↦ by
    fin_cases i; fin_cases t; exact Optimization.isBinary_zero
  have hInvZero : ∀ x : InvestmentPlan (Fin 1), totalInvCost G x = 0 := fun x ↦ by
    rw [totalInvCost_eq, Fin.sum_univ_one]
    simp [busInvCost_apply, G]
  have hSetSingleton : decomposedBudgetedSet U 0 0 = {⟨U.nomPL, U.nomPV⟩} :=
    decomposedBudgetedSet_zero_eq_singleton hPL hPV
  have hCostEq : ∀ (x : InvestmentPlan (Fin 1)) (y : DispatchSchedule (Fin 1) (Fin 0) 1),
      IsInvestmentFeasible G x →
      IsContinuousDispatchFeasible (G.withLoadsAndPv U.nomPL U.nomPV) x y →
      totalOpCost (G.withLoadsAndPv U.nomPL U.nomPV) y = 10 := by
    intro x y hx hy
    rw [isInvestmentFeasible_iff] at hx
    rcases hx with ⟨hnuPvBin, -, hgammaPvBnd, hnuPvSum, -, -⟩
    have hgammaPv0 : x.gammaPv 0 = 0 := by
      have hnu0 : x.nuPv 0 = 0 := by
        have hsum := hnuPvSum
        rw [Fin.sum_univ_one] at hsum
        rcases hnuPvBin 0 with h0 | h1
        · exact h0
        · simp only [G, Nat.cast_zero] at hsum; linarith
      have hb := hgammaPvBnd 0
      simp only [G, hnu0, mul_zero] at hb
      linarith
    rw [isContinuousDispatchFeasible_iff] at hy
    rcases hy with ⟨hp, -, -, -, -, -, -, -, -, hpv, -, -, -, hch, hds, -, -, hpv0, hch0, hds0, -,
      _⟩
    have hpvEq : y.pv 0 0 = 0 := by
      have h1 := hpv 0 0; have h2 := hpv0 0 0
      simp only [DistributionGrid.withLoadsAndPv_pvAvail, hgammaPv0, mul_zero] at h1
      linarith
    have hchEq : y.ch 0 0 = 0 := by
      have h1 := hch 0 0; have h2 := hch0 0 0
      simp only [G, DistributionGrid.withLoadsAndPv_maxBatPower, zero_mul] at h1; linarith
    have hdsEq : y.ds 0 0 = 0 := by
      have h1 := hds 0 0; have h2 := hds0 0 0
      simp only [G, DistributionGrid.withLoadsAndPv_maxBatPower, zero_mul, sub_zero] at h1
      linarith
    have hpgEq : y.pg 0 0 = 1 := by
      have h := hp 0 0
      rw [Finset.sum_eq_zero (fun l _ ↦ Fin.elim0 l),
        Finset.sum_eq_zero (fun l _ ↦ Fin.elim0 l)] at h
      simp only [netActiveInj_apply, DistributionGrid.withLoadsAndPv_loadP, hpvEq, hchEq, hdsEq,
        U, Matrix.cons_val_zero] at h
      linarith
    rw [totalOpCost_eq, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [slotOpCost_apply, DistributionGrid.withLoadsAndPv_gridPrice,
      DistributionGrid.withLoadsAndPv_pvOpCost, DistributionGrid.withLoadsAndPv_batOpCost, G,
      hpgEq, hpvEq, hdsEq, Matrix.cons_val_zero, mul_zero, add_zero]
    norm_num
  have hFeas₀ : IsContinuousDispatchFeasible (G.withLoadsAndPv U.nomPL U.nomPV) x₀
      { pg := ![![1]], pv := 0, ch := 0, ds := 0, soc := 0, v := 1, angle := 0, w := w₀, qg := 0,
        lineP := Fin.elim0, lineQ := Fin.elim0 } := by
    rw [isContinuousDispatchFeasible_iff]
    refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, fun i t ↦ ?_,
      fun i t ↦ ?_, fun i _ ↦ ?_, fun i t ht ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_⟩
    · fin_cases i; fin_cases t; simp [U, netActiveInj_apply]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, G, netReactiveInj_apply]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, G]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, G]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, G]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, G]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, G, x₀]
    · fin_cases i; simp [DistributionGrid.withLoadsAndPv_def, G, x₀]
    · omega
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, G, x₀]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, G, w₀]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, G, x₀, w₀]
    · fin_cases i; fin_cases t; simp [w₀, x₀]
    · fin_cases i; fin_cases t; simp
    · simp
    · simp
    · simp
    · simp
    · fin_cases i; fin_cases t; norm_num [w₀]
  have hDom₀ : (x₀, w₀) ∈ AroMasterDomain G U 0 0 := by
    refine ⟨hx₀, hw₀, fun u hu ↦ ?_⟩
    rw [hSetSingleton, Set.mem_singleton_iff] at hu
    rw [hu]
    exact ⟨_, hFeas₀, rfl⟩
  have hθ : aroLpRecourse G U 0 0 x₀ w₀ = 10 := by
    rw [aroLpRecourse_apply, hSetSingleton, Set.image_singleton, csSup_singleton]
    refine le_antisymm ?_ ?_
    · exact (lpRecourse_le (bddBelow_lpRecourse_set _ x₀ w₀) hFeas₀ rfl).trans_eq
        (hCostEq x₀ _ hx₀ hFeas₀)
    · exact le_lpRecourse ⟨_, hFeas₀, rfl⟩ fun y hy _ ↦ (hCostEq x₀ y hx₀ hy).ge
  have hzStar : aroLpVal G U 0 0 = 10 := by
    rw [aroLpVal_eq]
    refine le_antisymm (csInf_le ⟨10, fun _ ⟨⟨x, w⟩, hp, hEq⟩ ↦ hEq ▸ ?_⟩
        ⟨(x₀, w₀), hDom₀, by rw [aroLpObj_apply, hInvZero, hθ, zero_add]⟩) ?_
    · rw [aroLpObj_apply, hInvZero, zero_add, aroLpRecourse_apply, hSetSingleton,
        Set.image_singleton, csSup_singleton]
      obtain ⟨y, hy, hyw⟩ := hp.2.2 ⟨U.nomPL, U.nomPV⟩ (hSetSingleton ▸ Set.mem_singleton _)
      exact le_lpRecourse ⟨y, hy, hyw⟩ fun y' hy' _ ↦ (hCostEq x y' hp.1 hy').ge
    · refine le_csInf ⟨10, (x₀, w₀), hDom₀, by rw [aroLpObj_apply, hInvZero, hθ, zero_add]⟩ ?_
      rintro _ ⟨⟨x, w⟩, hp, rfl⟩
      rw [aroLpObj_apply, hInvZero, zero_add, aroLpRecourse_apply, hSetSingleton,
        Set.image_singleton, csSup_singleton]
      obtain ⟨y, hy, hyw⟩ := hp.2.2 ⟨U.nomPL, U.nomPV⟩ (hSetSingleton ▸ Set.mem_singleton _)
      exact le_lpRecourse ⟨y, hy, hyw⟩ fun y' hy' _ ↦ (hCostEq x y' hp.1 hy').ge
  refine ⟨G, U, x₀, w₀, 10, 0, hDom₀, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hInvZero, zero_add, hzStar]; norm_num
  · rw [hzStar]
  · rw [correctedBendersUbUpdate_apply, hInvZero, hθ, hzStar, zero_add, sub_zero, zero_add,
      min_self]
  · rw [literalAlgorithm1UbUpdate_apply, hInvZero, hθ, hzStar]; norm_num
  · rw [literalAlgorithm1UbUpdate_apply, hInvZero, hθ]; norm_num

/-- Repaired ARSO Benders upper-bound update rule `min ub (lb - ∑ s, η s + ∑ s, θ s)`
(equivalently `min ub (c_I^T x_hat + ∑ s, θ s)` when `lb = c_I^T x_hat + ∑ s, η s`), correcting
Algorithm 2 Step 7. -/
def correctedArsoBendersUbUpdate [Fintype S] (ub lb : ℝ) (η θ : S → ℝ) : ℝ :=
  Optimization.bendersUpperBoundUpdate ub (lb - (∑ s : S, η s) + ∑ s : S, θ s)

@[simp, grind =]
theorem correctedArsoBendersUbUpdate_apply [Fintype S] (ub lb : ℝ) (η θ : S → ℝ) :
    correctedArsoBendersUbUpdate ub lb η θ = min ub (lb - (∑ s : S, η s) + ∑ s : S, θ s) := rfl

/-- Literal Algorithm 2 Step 7 (`Article.tex` line 555) upper-bound update rule
`min ub (lb - ∑ s, (η s + θ s))`, which subtracts `∑ s, θ s` instead of adding `∑ s, θ s`. -/
def literalAlgorithm2UbUpdate [Fintype S] (ub lb : ℝ) (η θ : S → ℝ) : ℝ :=
  min ub (lb - ∑ s : S, (η s + θ s))

@[simp, grind =]
theorem literalAlgorithm2UbUpdate_apply [Fintype S] (ub lb : ℝ) (η θ : S → ℝ) :
    literalAlgorithm2UbUpdate ub lb η θ = min ub (lb - ∑ s : S, (η s + θ s)) := rfl

/-- Soundness of `correctedArsoBendersUbUpdate`: if `zStar ≤ ub`, `lb = invCost + ∑ s, η s`, and
`zStar ≤ invCost + ∑ s, θ s`, then `zStar ≤ correctedArsoBendersUbUpdate ub lb η θ`. -/
theorem le_correctedArsoBendersUbUpdate [Fintype S] {zStar ub lb invCost : ℝ} {η θ : S → ℝ}
    (hUb : zStar ≤ ub) (hLbEq : lb = invCost + ∑ s : S, η s)
    (hCand : zStar ≤ invCost + ∑ s : S, θ s) :
    zStar ≤ correctedArsoBendersUbUpdate ub lb η θ := by
  rw [correctedArsoBendersUbUpdate_apply, hLbEq]
  exact le_min hUb (by linarith)

/-- Counterexample on a concrete 1-bus, 1-scenario ARSO instance showing
`literalAlgorithm2UbUpdate` produces `ub' = -10 < 10 = arsoLpVal` and `ub' ≤ lb = 0` (premature
termination in Step 1 of Algorithm 2). -/
theorem exists_literalAlgorithm2UbUpdate_invalid :
    ∃ (G : DistributionGrid (Fin 1) (Fin 0) 1 (Fin 1)) (sc : ScenarioEnsemble (Fin 1) (Fin 1) 1)
      (U : ForecastDeviation (Fin 1) 1) (x : InvestmentPlan (Fin 1))
      (w : Fin 1 → Fin 1 → Fin 1 → ℝ) (ub : ℝ) (η : Fin 1 → ℝ),
      let lb := totalInvCost G x + ∑ s : Fin 1, η s
      let θ : Fin 1 → ℝ := fun s ↦ sc.prob s * lpRecourse (G.withScenario sc s) x (w s)
      let zStar := arsoLpVal G sc U 0
      Optimization.IsProbWeights sc.prob ∧
      (x, w) ∈ ArsoMasterDomain G sc U 0 ∧
      lb ≤ zStar ∧ zStar ≤ ub ∧ zStar ≤ correctedArsoBendersUbUpdate ub lb η θ ∧
      literalAlgorithm2UbUpdate ub lb η θ < zStar ∧
      literalAlgorithm2UbUpdate ub lb η θ ≤ lb := by
  let G : DistributionGrid (Fin 1) (Fin 0) 1 (Fin 1) := {
    fromBus := Fin.elim0, toBus := Fin.elim0, lineRes := Fin.elim0, lineReact := Fin.elim0,
    thermA := ![0], thermB := ![0], thermC := ![0], lineSmax := Fin.elim0,
    loadP := ![![1]], loadQ := ![![0]], genPmax := ![10],
    genQmin := ![0], genQmax := ![0], voltMin := ![1], voltMax := ![1],
    angleMin := ![0], angleMax := ![0], pvAvail := ![0],
    socMin := 0, socMax := 0, socInit := 0, effCh := 1, effDs := 1,
    maxBatPower := 0, deltaT := 1, capMin := 0, capMax := 0,
    maxPvCount := 0, maxBatCount := 0, pvMargCost := ![0], pvInstCost := ![0],
    batMargCost := ![0], batInstCost := ![0], gridPrice := ![![10]],
    pvOpCost := 0, batOpCost := 0 }
  let sc : ScenarioEnsemble (Fin 1) (Fin 1) 1 := {
    prob := ![1], loadP := ![![![1]]], loadQ := ![![![0]]], pvAvail := ![![0]],
    gridPrice := ![![![10]]] }
  let U : ForecastDeviation (Fin 1) 1 := {
    nomPL := ![![1]], devPL := ![![1]], nomPV := ![1], devPV := ![1] }
  let x₀ : InvestmentPlan (Fin 1) := {
    nuPv := ![0], nuBat := ![0], gammaPv := ![0], gammaBat := ![0] }
  let w₀ : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ ↦ ![![0]]
  have hProb : Optimization.IsProbWeights sc.prob := by
    rw [Optimization.isProbWeights_iff]
    exact ⟨fun s ↦ by fin_cases s; simp [sc], by simp [sc]⟩
  have hPL : ∀ (i : Fin 1) (t : Fin 1), 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t := by
    intro i t; fin_cases i; fin_cases t; simp [U]
  have hx₀ : IsInvestmentFeasible G x₀ := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i; exact Optimization.isBinary_zero
    · fin_cases i; exact Optimization.isBinary_zero
    · fin_cases i; simp [G, x₀]
    · simp [G, x₀]
    · fin_cases i; simp [G, x₀]
    · simp [G, x₀]
  have hw₀ : ∀ s i t, Optimization.IsBinary (w₀ s i t) := fun s i t ↦ by
    fin_cases i; fin_cases t; exact Optimization.isBinary_zero
  have hInvZero : ∀ x : InvestmentPlan (Fin 1), totalInvCost G x = 0 := fun x ↦ by
    rw [totalInvCost_eq, Fin.sum_univ_one]
    simp [busInvCost_apply, G]
  have hLoadSingleton : decomposedLoadSet U 0 = {U.nomPL} :=
    decomposedLoadSet_zero_eq_singleton hPL
  have hGridEq : G.withLoadAndScenarioPv U.nomPL sc 0 = G.withScenario sc 0 := rfl
  have hCostEq : ∀ (x : InvestmentPlan (Fin 1)) (y : DispatchSchedule (Fin 1) (Fin 0) 1),
      IsContinuousDispatchFeasible (G.withScenario sc 0) x y →
      totalOpCost (G.withScenario sc 0) y = 10 := by
    intro x y hy
    rw [isContinuousDispatchFeasible_iff] at hy
    rcases hy with ⟨hp, -, -, -, -, -, -, -, -, hpv, -, -, -, hch, hds, -, -, hpv0, hch0, hds0, -,
      _⟩
    have hpvEq : y.pv 0 0 = 0 := by
      have h1 := hpv 0 0; have h2 := hpv0 0 0
      simp only [DistributionGrid.withScenario_pvAvail, sc, Matrix.cons_val_zero, zero_mul] at h1
      linarith
    have hchEq : y.ch 0 0 = 0 := by
      have h1 := hch 0 0; have h2 := hch0 0 0
      simp only [G, DistributionGrid.withScenario_maxBatPower, zero_mul] at h1; linarith
    have hdsEq : y.ds 0 0 = 0 := by
      have h1 := hds 0 0; have h2 := hds0 0 0
      simp only [G, DistributionGrid.withScenario_maxBatPower, zero_mul, sub_zero] at h1
      linarith
    have hpgEq : y.pg 0 0 = 1 := by
      have h := hp 0 0
      rw [Finset.sum_eq_zero (fun l _ ↦ Fin.elim0 l),
        Finset.sum_eq_zero (fun l _ ↦ Fin.elim0 l)] at h
      simp only [netActiveInj_apply, DistributionGrid.withScenario_loadP, hpvEq, hchEq, hdsEq,
        sc, Matrix.cons_val_zero] at h
      linarith
    rw [totalOpCost_eq, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [slotOpCost_apply, DistributionGrid.withScenario_gridPrice,
      DistributionGrid.withScenario_pvOpCost, DistributionGrid.withScenario_batOpCost, G, sc,
      hpgEq, hpvEq, hdsEq, Matrix.cons_val_zero, mul_zero, add_zero]
    norm_num
  have hFeas₀ : IsContinuousDispatchFeasible (G.withScenario sc 0) x₀
      { pg := ![![1]], pv := 0, ch := 0, ds := 0, soc := 0, v := 1, angle := 0, w := w₀ 0,
        qg := 0, lineP := Fin.elim0, lineQ := Fin.elim0 } := by
    rw [isContinuousDispatchFeasible_iff]
    refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, fun i t ↦ ?_,
      fun i t ↦ ?_, fun i _ ↦ ?_, fun i t ht ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_⟩
    · fin_cases i; fin_cases t; simp [sc, netActiveInj_apply]
    · fin_cases i; fin_cases t
      simp [DistributionGrid.withScenario_def, G, sc, netReactiveInj_apply]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withScenario_def, G]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withScenario_def, G]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withScenario_def, G]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withScenario_def, G]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withScenario_def, G, sc, x₀]
    · fin_cases i; simp [DistributionGrid.withScenario_def, G, x₀]
    · omega
    · fin_cases i; fin_cases t; simp [DistributionGrid.withScenario_def, G, x₀]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withScenario_def, G, w₀]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withScenario_def, G, x₀, w₀]
    · fin_cases i; fin_cases t; simp [w₀, x₀]
    · fin_cases i; fin_cases t; simp
    · simp
    · simp
    · simp
    · simp
    · fin_cases i; fin_cases t; norm_num [w₀]
  have hDom₀ : (x₀, w₀) ∈ ArsoMasterDomain G sc U 0 := by
    refine ⟨hx₀, hw₀, fun pl hpl s ↦ ?_⟩
    rw [hLoadSingleton, Set.mem_singleton_iff] at hpl
    obtain rfl : s = 0 := Subsingleton.elim _ _
    rw [hpl, hGridEq]
    exact ⟨_, hFeas₀, rfl⟩
  have hθ₀ : sc.prob 0 * lpRecourse (G.withScenario sc 0) x₀ (w₀ 0) = 10 := by
    have hLp : lpRecourse (G.withScenario sc 0) x₀ (w₀ 0) = 10 := le_antisymm
      ((lpRecourse_le (bddBelow_lpRecourse_set _ x₀ (w₀ 0)) hFeas₀ rfl).trans_eq
        (hCostEq x₀ _ hFeas₀))
      (le_lpRecourse ⟨_, hFeas₀, rfl⟩ fun y hy _ ↦ (hCostEq x₀ y hy).ge)
    simp only [hLp, sc, Matrix.cons_val_zero, one_mul]
  have hzStar : arsoLpVal G sc U 0 = 10 := by
    rw [arsoLpVal_eq]
    refine le_antisymm (csInf_le ⟨10, fun _ ⟨⟨x, w⟩, hp, hEq⟩ ↦ hEq ▸ ?_⟩
        ⟨(x₀, w₀), hDom₀, by
          rw [arsoLpObj_apply, hInvZero, zero_add, arsoLpRecourse_apply, hLoadSingleton,
            Set.image_singleton, csSup_singleton, Fin.sum_univ_one, hGridEq, hθ₀]⟩) ?_
    · rw [arsoLpObj_apply, hInvZero, zero_add, arsoLpRecourse_apply, hLoadSingleton,
        Set.image_singleton, csSup_singleton, Fin.sum_univ_one, hGridEq]
      obtain ⟨y, hy, hyw⟩ := hp.2.2 U.nomPL (hLoadSingleton ▸ Set.mem_singleton _) 0
      have h10 : 10 ≤ lpRecourse (G.withScenario sc 0) x (w 0) :=
        le_lpRecourse ⟨y, hy, hyw⟩ fun y' hy' _ ↦ (hCostEq x y' hy').ge
      simp only [sc, Matrix.cons_val_zero, one_mul]; exact h10
    · refine le_csInf ⟨10, (x₀, w₀), hDom₀, by
          rw [arsoLpObj_apply, hInvZero, zero_add, arsoLpRecourse_apply, hLoadSingleton,
            Set.image_singleton, csSup_singleton, Fin.sum_univ_one, hGridEq, hθ₀]⟩ ?_
      rintro _ ⟨⟨x, w⟩, hp, rfl⟩
      rw [arsoLpObj_apply, hInvZero, zero_add, arsoLpRecourse_apply, hLoadSingleton,
        Set.image_singleton, csSup_singleton, Fin.sum_univ_one, hGridEq]
      obtain ⟨y, hy, hyw⟩ := hp.2.2 U.nomPL (hLoadSingleton ▸ Set.mem_singleton _) 0
      have h10 : 10 ≤ lpRecourse (G.withScenario sc 0) x (w 0) :=
        le_lpRecourse ⟨y, hy, hyw⟩ fun y' hy' _ ↦ (hCostEq x y' hy').ge
      simp only [sc, Matrix.cons_val_zero, one_mul]; exact h10
  refine ⟨G, sc, U, x₀, w₀, 10, fun _ ↦ 0, hProb, hDom₀, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hInvZero, Finset.sum_const_zero, add_zero, hzStar]; norm_num
  · rw [hzStar]
  · rw [correctedArsoBendersUbUpdate_apply, hInvZero, hzStar]
    simp only [Fin.sum_univ_one, hθ₀, Finset.sum_const_zero, zero_add, sub_zero, min_self]
    exact le_rfl
  · rw [literalAlgorithm2UbUpdate_apply, hInvZero, hzStar]
    simp only [Fin.sum_univ_one, hθ₀, Finset.sum_const_zero]
    norm_num
  · rw [literalAlgorithm2UbUpdate_apply, hInvZero]
    simp only [Fin.sum_univ_one, hθ₀, Finset.sum_const_zero]
    norm_num

/-- Joint non-vacuity witness on a two-bus radial distribution network (`Fin 2`, 1 radial line
`Fin 1`, 2 time slots, 2 scenarios) at strictly positive load and PV uncertainty budgets
(`βpl = 1`, `βpv = 1`), demonstrating joint inhabitance of `AroMasterDomain`, `ArsoMasterDomain`,
finite extreme-point dual pools `aroDualExtremePoints` / `arsoDualExtremePoints`, valid Benders cuts
`aroBendersCut` / `arsoBendersCut`, and exact Big-$M$ dual subproblem reformulations. -/
theorem twoBus_bendersDuality_witness :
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
    let x₁ : InvestmentPlan (Fin 2) :=
      { nuPv := ![0, 1], nuBat := ![0, 1], gammaPv := ![0, 1], gammaBat := ![0, 2] }
    let w₁ : Fin 2 → Fin 2 → ℝ := ![ ![0, 0], ![1, 0] ]
    (x₁, w₁) ∈ AroMasterDomain G U 1 1 ∧
    (x₁, fun _ : Fin 2 ↦ w₁) ∈ ArsoMasterDomain G sc U 1 ∧
    (∃ μ ∈ aroDualExtremePoints G,
      Optimization.IsBendersCut (AroMasterDomain G U 1 1)
        (fun p ↦ aroLpRecourse G U 1 1 p.1 p.2) (aroBendersCut G ⟨U.nomPL, U.nomPV⟩ μ)) ∧
    (∃ μ ∈ arsoDualExtremePoints G sc,
      Optimization.IsBendersCut (ArsoMasterDomain G sc U 1)
        (fun p ↦ arsoLpRecourse G sc U 1 p.1 p.2) (arsoBendersCut G sc U.nomPL μ)) ∧
    (∃ M : ℝ, 0 ≤ M ∧
      aroLpRecourse G U 1 1 x₁ w₁ =
        sSup ((aroBigMDspObj G U x₁ w₁ ·) '' {s | IsAroBigMDspFeasible G 1 1 M s})) := by
  intro G U sc x₁ w₁
  have hProb : Optimization.IsProbWeights sc.prob := by
    rw [Optimization.isProbWeights_iff]
    exact ⟨fun s ↦ by fin_cases s <;> norm_num [sc], by simp [Fin.sum_univ_two, sc]; norm_num⟩
  have hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t :=
    fun i t ↦ by fin_cases i <;> fin_cases t <;> (simp only [U]; norm_num)
  have hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t :=
    fun t ↦ by fin_cases t <;> (simp only [U]; norm_num)
  have hx₁ : IsInvestmentFeasible G x₁ := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> [exact Optimization.isBinary_zero; exact Optimization.isBinary_one]
    · fin_cases i <;> [exact Optimization.isBinary_zero; exact Optimization.isBinary_one]
    · fin_cases i <;> simp [G, x₁]; norm_num
    · simp [G, x₁, Fin.sum_univ_two]
    · fin_cases i <;> simp [G, x₁]; norm_num
    · simp [G, x₁, Fin.sum_univ_two]
  have hw₁ : ∀ i t, Optimization.IsBinary (w₁ i t) := fun i t ↦ by
    fin_cases i <;> fin_cases t <;>
      first | exact Optimization.isBinary_zero | exact Optimization.isBinary_one
  have hz₁ : ∀ u ∈ decomposedBudgetedSet U 1 1,
      ∃ y : DispatchSchedule (Fin 2) (Fin 1) 2,
        IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x₁ y ∧ y.w = w₁ := by
    intro u hu
    rw [mem_decomposedBudgetedSet_iff, mem_decomposedLoadSet_iff, mem_decomposedPvSet_iff] at hu
    rcases hu with ⟨⟨_, hplBox, _⟩, hpv0, hpvBox, _⟩
    have hBnd : (1 / 2 ≤ u.pl 0 0 ∧ u.pl 0 0 ≤ 3 / 2) ∧ (1 / 2 ≤ u.pl 0 1 ∧ u.pl 0 1 ≤ 3 / 2) ∧
        (1 ≤ u.pl 1 0 ∧ u.pl 1 0 ≤ 3) ∧ (1 ≤ u.pl 1 1 ∧ u.pl 1 1 ≤ 3) ∧ 1 ≤ u.pv 0 := by
      have a00 := abs_le.mp (hplBox 0 0); have a01 := abs_le.mp (hplBox 0 1)
      have a10 := abs_le.mp (hplBox 1 0); have a11 := abs_le.mp (hplBox 1 1)
      have p0 := (abs_le.mp (hpvBox 0)).1
      simp only [U, Matrix.cons_val_zero, Matrix.cons_val_one] at a00 a01 a10 a11 p0
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩, by linarith⟩
    let y : DispatchSchedule (Fin 2) (Fin 1) 2 := {
      pg := ![ ![u.pl 0 0 + u.pl 1 0, u.pl 0 1 + u.pl 1 1 - 1], ![0, 0] ],
      pv := ![ ![0, 0], ![1, 0] ], ch := ![ ![0, 0], ![1, 0] ], ds := ![ ![0, 0], ![0, 1] ],
      soc := ![ ![0, 0], ![2, 1] ], w := w₁,
      v := ![ ![1, 1], ![1 - (2 / 100) * u.pl 1 0, 1 - (2 / 100) * (u.pl 1 1 - 1)] ],
      angle := ![ ![(1 / 100) * u.pl 1 0, (1 / 100) * (u.pl 1 1 - 1)], ![0, 0] ],
      qg := ![ ![0, 0], ![0, 0] ], lineP := ![ ![u.pl 1 0, u.pl 1 1 - 1] ], lineQ := ![ ![0, 0] ] }
    refine ⟨y, ?_, rfl⟩; rw [isContinuousDispatchFeasible_iff]
    refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun l t ↦ ?_,
      fun l t r ↦ ?_, fun l t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i ht ↦ ?_, fun i t ht ↦ ?_,
      fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_⟩
    · fin_cases i <;> fin_cases t <;> simp [G, y, netActiveInj_apply, Fin.ext_iff] <;> ring
    · fin_cases i <;> fin_cases t <;> simp [G, y, netReactiveInj_apply]
    · fin_cases i <;> fin_cases t <;> simp [G, y] <;> linarith
    · fin_cases i <;> fin_cases t <;> simp [G, y]
    · fin_cases i <;> fin_cases t <;> simp [G, y] <;> constructor <;> linarith
    · fin_cases l; fin_cases t <;> simp [G, y] <;> ring
    · fin_cases l; fin_cases t <;> fin_cases r <;> simp [G, y] <;> linarith
    · fin_cases l; fin_cases t <;> simp [G, y]
    · fin_cases i <;> fin_cases t <;> simp [G, y] <;> constructor <;> linarith
    · simp only [DistributionGrid.withLoadsAndPv_pvAvail, x₁, y]
      fin_cases i <;> fin_cases t <;>
        [norm_num; norm_num; simpa using hBnd.2.2.2.2; simpa using hpv0 1]
    · fin_cases i <;> simp [G, x₁, y]; norm_num
    · obtain rfl : t = 0 := by omega
      fin_cases i <;> simp [G, y]; norm_num
    · fin_cases i <;> fin_cases t <;> simp [G, x₁, y] <;> norm_num
    · fin_cases i <;> fin_cases t <;> simp [G, w₁, y]
    · fin_cases i <;> fin_cases t <;> simp [G, x₁, w₁, y]
    · fin_cases i <;> fin_cases t <;> simp [x₁, w₁, y]
    · fin_cases i <;> fin_cases t <;> simp [y] <;> linarith
    all_goals (fin_cases i <;> fin_cases t <;> simp [w₁, y])
  have hpvSc : ∀ s : Fin 2, sc.pvAvail s ∈ decomposedPvSet U 1 := fun s ↦ by
    rw [mem_decomposedPvSet_iff]; fin_cases s <;> refine ⟨fun t ↦ by fin_cases t <;> norm_num [sc],
      fun t ↦ by (fin_cases t <;> simp [sc, U]; norm_num),
      by simp [Fin.sum_univ_two, sc, U]; norm_num⟩
  have hArsoRec : ∀ pl ∈ decomposedLoadSet U 1, ∀ s : Fin 2,
      ∃ y : DispatchSchedule (Fin 2) (Fin 1) 2,
        IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x₁ y ∧ y.w = w₁ := by
    intro pl hpl s
    have hEqGrid : G.withLoadAndScenarioPv pl sc s = G.withLoadsAndPv pl (sc.pvAvail s) := by
      rw [DistributionGrid.withLoadAndScenarioPv_eq_withLoadsAndPv]
      · fin_cases s <;> rfl
      · fin_cases s <;> rfl
    rw [hEqGrid]
    exact hz₁ ⟨pl, sc.pvAvail s⟩ ((mem_decomposedBudgetedSet_iff).mpr ⟨hpl, hpvSc s⟩)
  have hNomPlMem : U.nomPL ∈ decomposedLoadSet U 1 := nomPL_mem_decomposedLoadSet hPL zero_le_one
  have hNomMem : (⟨U.nomPL, U.nomPV⟩ : UncertaintyPoint (Fin 2) 2) ∈
      decomposedBudgetedSet U 1 1 := nom_mem_decomposedBudgetedSet hPL hPV zero_le_one zero_le_one
  obtain ⟨μAro, hμAroExt⟩ := nonempty_aroDualExtremePoints G
  obtain ⟨μArso, hμArsoExt⟩ := nonempty_arsoDualExtremePoints G sc
  obtain ⟨M, hM0, _, hMBigM⟩ := exists_bigM_sufficient_aro G
  refine ⟨⟨hx₁, hw₁, hz₁⟩, ⟨hx₁, fun _ ↦ hw₁, hArsoRec⟩,
    ⟨μAro, hμAroExt, isBendersCut_aroBendersCut G U 1 1 hNomMem
      (aroDualFeasible_of_mem_aroDualExtremePoints hμAroExt)⟩,
    ⟨μArso, hμArsoExt, isBendersCut_arsoBendersCut G sc U 1 hProb.nonneg hNomPlMem
      (arsoDualFeasible_of_mem_arsoDualExtremePoints hμArsoExt)⟩,
    ⟨M, hM0, ?_⟩⟩
  simpa only [Nat.cast_one] using
    hMBigM U hPL hPV 1 1 x₁ w₁ (by simpa only [Nat.cast_one] using hz₁)

end AlgorithmUbErrataAndWitness

end Papers.arxiv_2503_17839
