module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bank, Gemma Sedrakjan, "How much
   should we care about what others know? Jump signals in optimal investment under relative
   performance concerns", arXiv:2503.16039, https://arxiv.org/abs/2503.16039. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.BergeMaximum
public import Papers.arxiv_2503_16039.MultiAgentVerificationThm
public import TauCeti.Analysis.Convex.SchauderFixedPoint

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Multi-Agent Signal-Driven Nash Equilibrium Existence

Section 2.4 (`\label{sec:nash_equilibrium}`, `Theorem 2.10`,
`main.tex` L531–548) of arXiv:2503.16039v4 (Bank & Sedrakjan):

* Finite-dimensional compact convex strategy box `K_box` indexed by each investor's finite
  signal support `insert 0 (Set.range (ty i).ζ)`.
* Continuity of the multi-agent best-response operator `nashMap` on `K_box` via Berge's maximum
  theorem (`MeasureTheory.continuous_of_argmaxCorrespondence_eq_singleton_of_continuousOn_graph`)
  and strict concavity of the HJB target functionals.
* Fixed-point existence via Schauder's fixed-point theorem
  (`TauCeti.schauderFixedPoint_compactConvex`) and verification of optimality via
  `multiAgentVerification`, proving `multiAgentNashEquilibrium_exists` and
  `multiAgentNashEquilibrium_exists_of_zero_mem`.
* Concrete heterogeneous two-player intended-domain witness
  `exists_multiAgentNashEquilibrium_nonempty` on `Fin 3` with counting intensity.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

open scoped Papers.arxiv_2503_16039

/-! ### 1. Finite-Dimensional Compact Convex Strategy Box -/

section StrategyBox

private def sigDom {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (i : Fin (n + 1)) : Set ℝ :=
  insert 0 (Set.range (ty i).ζ)

private abbrev StratSpace {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) : Type :=
  (i : Fin (n + 1)) → ↥(sigDom ty i) → ℝ

private def KBox {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (barPhi : Fin (n + 1) → ℝ → Set ℝ) :
    Set (StratSpace ty) :=
  Set.univ.pi fun i ↦ Set.univ.pi fun z : ↥(sigDom ty i) ↦ barPhi i z.1

private lemma mem_KBox_iff {n : ℕ} {E : Type*} [MeasurableSpace E]
    {ty : Fin (n + 1) → InvestorType E} {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    {x : StratSpace ty} :
    x ∈ KBox ty barPhi ↔ ∀ i (z : ↥(sigDom ty i)), x i z ∈ barPhi i z.1 := by
  simp [KBox]

private lemma isCompact_KBox {n : ℕ} {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν] {ty : Fin (n + 1) → InvestorType E}
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j)) :
    IsCompact (KBox ty barPhi) := by
  refine isCompact_univ_pi fun i ↦ isCompact_univ_pi fun z ↦ ?_
  obtain ⟨l, u, _, hbar⟩ := barPhi_Icc (hPhi i) z.2
  rw [hbar]
  exact isCompact_Icc

private lemma convex_KBox {n : ℕ} {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν] {ty : Fin (n + 1) → InvestorType E}
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j)) :
    Convex ℝ (KBox ty barPhi) := by
  refine convex_pi fun i _ ↦ convex_pi fun z _ ↦ ?_
  obtain ⟨l, u, _, hbar⟩ := barPhi_Icc (hPhi i) z.2
  rw [hbar]
  exact convex_Icc l u

private lemma nonempty_KBox {n : ℕ} {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν] {ty : Fin (n + 1) → InvestorType E}
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j)) :
    (KBox ty barPhi).Nonempty := by
  choose l u hlu hbar using fun (i : Fin (n + 1)) (z : ↥(sigDom ty i)) ↦
    barPhi_Icc (hPhi i) z.2
  refine ⟨fun i z ↦ l i z, mem_KBox_iff.mpr fun i z ↦ ?_⟩
  rw [hbar i z]
  exact ⟨le_rfl, hlu i z⟩

private def liftStrat {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (f_off : Fin (n + 1) → ℝ → ℝ)
    (x : StratSpace ty) (j : Fin (n + 1)) (z : ℝ) : ℝ := by
  classical
  exact if hz : z ∈ sigDom ty j then x j ⟨z, hz⟩ else f_off j z

private lemma liftStrat_apply_mem {n : ℕ} {E : Type*} [MeasurableSpace E]
    {ty : Fin (n + 1) → InvestorType E} (f_off : Fin (n + 1) → ℝ → ℝ)
    (x : StratSpace ty) {j : Fin (n + 1)} {z : ℝ} (hz : z ∈ sigDom ty j) :
    liftStrat ty f_off x j z = x j ⟨z, hz⟩ := by
  classical
  simp [liftStrat, hz]

private lemma liftStrat_apply_notMem {n : ℕ} {E : Type*} [MeasurableSpace E]
    {ty : Fin (n + 1) → InvestorType E} (f_off : Fin (n + 1) → ℝ → ℝ)
    (x : StratSpace ty) {j : Fin (n + 1)} {z : ℝ} (hz : z ∉ sigDom ty j) :
    liftStrat ty f_off x j z = f_off j z := by
  classical
  simp [liftStrat, hz]

private lemma continuous_liftStrat {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ty : Fin (n + 1) → InvestorType E) (f_off : Fin (n + 1) → ℝ → ℝ)
    (j : Fin (n + 1)) (z : ℝ) :
    Continuous (fun x : StratSpace ty ↦ liftStrat ty f_off x j z) := by
  classical
  by_cases hz : z ∈ sigDom ty j
  · have heq : (fun x : StratSpace ty ↦ liftStrat ty f_off x j z) =
        fun x ↦ x j ⟨z, hz⟩ := funext fun x ↦ liftStrat_apply_mem f_off x hz
    rw [heq]
    exact (continuous_apply (⟨z, hz⟩ : ↥(sigDom ty j))).comp (continuous_apply j)
  · have heq : (fun x : StratSpace ty ↦ liftStrat ty f_off x j z) =
        fun _ ↦ f_off j z := funext fun x ↦ liftStrat_apply_notMem f_off x hz
    rw [heq]
    exact continuous_const

private lemma liftStrat_mem_of_mem_sigDom {n : ℕ} {E : Type*} [MeasurableSpace E]
    {ty : Fin (n + 1) → InvestorType E} {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (f_off : Fin (n + 1) → ℝ → ℝ) {x : StratSpace ty} (hx : x ∈ KBox ty barPhi)
    {j : Fin (n + 1)} {z : ℝ} (hz : z ∈ sigDom ty j) :
    liftStrat ty f_off x j z ∈ barPhi j z := by
  rw [liftStrat_apply_mem f_off x hz]
  exact mem_KBox_iff.mp hx j ⟨z, hz⟩

private lemma liftStrat_mem_all {n : ℕ} {E : Type*} [MeasurableSpace E]
    {ty : Fin (n + 1) → InvestorType E} {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    {f_off : Fin (n + 1) → ℝ → ℝ}
    (hf_off_mem : ∀ i, ∀ z ∉ insert 0 (Set.range (ty i).ζ), f_off i z ∈ barPhi i z)
    {x : StratSpace ty} (hx : x ∈ KBox ty barPhi) (j : Fin (n + 1)) (z : ℝ) :
    liftStrat ty f_off x j z ∈ barPhi j z := by
  by_cases hz : z ∈ sigDom ty j
  · exact liftStrat_mem_of_mem_sigDom f_off hx hz
  · rw [liftStrat_apply_notMem f_off x hz]
    exact hf_off_mem j z hz

end StrategyBox

/-! ### 2. Best-Response Fixed-Point Map and Berge Continuity -/

section BestResponseFixedPoint

private lemma isContinuousCorrespondence_const {X A : Type*} [TopologicalSpace X]
    [TopologicalSpace A] {S : Set A} (hne : S.Nonempty) (hcomp : IsCompact S) :
    IsContinuousCorrespondence (fun _ : X ↦ S) :=
  ⟨fun _ ↦ hne, fun _ ↦ hcomp,
    UpperHemicontinuous.of_forall_isOpen fun _ _ _ hsub ↦ Filter.Eventually.of_forall fun _ ↦ hsub,
    lowerHemicontinuous_iff.mpr fun _ ↦
      lowerHemicontinuousAt_iff.mpr fun _ _ hne_i ↦ Filter.Eventually.of_forall fun _ ↦ hne_i⟩

private def nashMap {n : ℕ} {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (ν : Measure E) [IsFiniteMeasure ν] (ty : Fin (n + 1) → InvestorType E)
    (barPhi : Fin (n + 1) → ℝ → Set ℝ) (f_off : Fin (n + 1) → ℝ → ℝ)
    (x : StratSpace ty) : StratSpace ty :=
  fun i z ↦
    if z.1 = 0 then multiAgentBestResponseZero ν ty barPhi (liftStrat ty f_off x) i
    else multiAgentBestResponseNonzero ν ty barPhi (liftStrat ty f_off x) i z.1

private lemma mapsTo_nashMap {n : ℕ} {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν] {ty : Fin (n + 1) → InvestorType E}
    (hTy : IsAdmissibleTypeTuple ν ty) {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (f_off : Fin (n + 1) → ℝ → ℝ) :
    Set.MapsTo (nashMap ν ty barPhi f_off) (KBox ty barPhi) (KBox ty barPhi) := by
  intro x hx
  refine mem_KBox_iff.mpr fun i z ↦ ?_
  have hπ : ∀ j ≠ i, ∀ w ∈ insert 0 (Set.range (ty j).ζ),
      liftStrat ty f_off x j w ∈ barPhi j w :=
    fun j _ w hw ↦ liftStrat_mem_of_mem_sigDom f_off hx hw
  dsimp only [nashMap]
  split_ifs with hz0
  · rw [hz0]
    exact multiAgentBestResponseZero_mem hTy hPhi i hπ
  · have hz_rg : z.1 ∈ Set.range (ty i).ζ := (z.2).resolve_left hz0
    exact multiAgentBestResponseNonzero_mem hTy hPhi i hz_rg hπ

private lemma continuousOn_nashMap {n : ℕ} {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν] {ty : Fin (n + 1) → InvestorType E}
    (hTy : IsAdmissibleTypeTuple ν ty) {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (f_off : Fin (n + 1) → ℝ → ℝ) :
    ContinuousOn (nashMap ν ty barPhi f_off) (KBox ty barPhi) := by
  classical
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun z ↦ ?_
  have hπ_cont : ∀ j ≠ i, ∀ w ∈ insert 0 (Set.range (ty j).ζ),
      ContinuousOn (fun x : ↥(KBox ty barPhi) ↦ liftStrat ty f_off x.1 j w) Set.univ :=
    fun j _ w _ ↦ ((continuous_liftStrat ty f_off j w).comp continuous_subtype_val).continuousOn
  have hπ_mem : ∀ x ∈ (Set.univ : Set ↥(KBox ty barPhi)), ∀ j ≠ i,
      ∀ w ∈ insert 0 (Set.range (ty j).ζ), liftStrat ty f_off x.1 j w ∈ barPhi j w :=
    fun x _ j _ w hw ↦ liftStrat_mem_of_mem_sigDom f_off x.2 hw
  by_cases hz0 : z.1 = 0
  · have heq : (fun x : StratSpace ty ↦ nashMap ν ty barPhi f_off x i z) =
        fun x ↦ multiAgentBestResponseZero ν ty barPhi (liftStrat ty f_off x) i :=
      funext fun x ↦ by simp [nashMap, hz0]
    rw [heq, continuousOn_iff_continuous_domRestrict]
    obtain ⟨l, u, hlu, hbar⟩ := barPhi_Icc (hPhi i) (Set.mem_insert 0 _)
    have hΓ : IsContinuousCorrespondence (fun _ : ↥(KBox ty barPhi) ↦ barPhi i 0) :=
      isContinuousCorrespondence_const (hbar ▸ nonempty_Icc.mpr hlu) (hbar ▸ isCompact_Icc)
    have h_joint := continuousOn_multiAgentHJBZeroTarget hTy hPhi i (S_X := Set.univ)
      (π_fn := fun x : ↥(KBox ty barPhi) ↦ liftStrat ty f_off x.1) hπ_cont hπ_mem
    have hF : ContinuousOn (Function.uncurry fun (x : ↥(KBox ty barPhi)) (φ : ℝ) ↦
        multiAgentHJBZeroTarget ν ty (liftStrat ty f_off x.1) i φ)
        (SetValuedMap.graph (fun _ : ↥(KBox ty barPhi) ↦ barPhi i 0)) :=
      h_joint.mono fun p hp ↦ ⟨trivial, SetValuedMap.mem_graph_iff.mp hp⟩
    have hσ : ∀ x : ↥(KBox ty barPhi),
        argmaxCorrespondence (fun _ : ↥(KBox ty barPhi) ↦ barPhi i 0)
          (fun x' ↦ multiAgentHJBZeroTarget ν ty (liftStrat ty f_off x'.1) i) x =
          {multiAgentBestResponseZero ν ty barPhi (liftStrat ty f_off x.1) i} :=
      fun x ↦ multiAgentHJBZero_argmax_eq_singleton hTy hPhi i x
        (fun j hj w hw ↦ hπ_mem x trivial j hj w hw)
    exact MeasureTheory.continuous_of_argmaxCorrespondence_eq_singleton_of_continuousOn_graph
      hΓ hF hσ
  · have hz_rg : z.1 ∈ Set.range (ty i).ζ := (z.2).resolve_left hz0
    have heq : (fun x : StratSpace ty ↦ nashMap ν ty barPhi f_off x i z) =
        fun x ↦ multiAgentBestResponseNonzero ν ty barPhi (liftStrat ty f_off x) i z.1 :=
      funext fun x ↦ by simp [nashMap, hz0]
    rw [heq]
    by_cases hzpos : 0 < ν {e | (ty i).ζ e = z.1}
    · rw [continuousOn_iff_continuous_domRestrict]
      obtain ⟨l, u, hlu, hbar⟩ := barPhi_Icc (hPhi i) z.2
      have hΓ : IsContinuousCorrespondence (fun _ : ↥(KBox ty barPhi) ↦ barPhi i z.1) :=
        isContinuousCorrespondence_const (hbar ▸ nonempty_Icc.mpr hlu) (hbar ▸ isCompact_Icc)
      have h_joint := continuousOn_multiAgentHJBJumpTarget hTy hPhi i hz_rg hz0 hzpos
        (S_X := Set.univ) (π_fn := fun x : ↥(KBox ty barPhi) ↦ liftStrat ty f_off x.1)
        hπ_cont hπ_mem
      have hF : ContinuousOn (Function.uncurry fun (x : ↥(KBox ty barPhi)) (φ : ℝ) ↦
          multiAgentHJBJumpTarget ν ty (liftStrat ty f_off x.1) i z.1 φ)
          (SetValuedMap.graph (fun _ : ↥(KBox ty barPhi) ↦ barPhi i z.1)) :=
        h_joint.mono fun p hp ↦ ⟨trivial, SetValuedMap.mem_graph_iff.mp hp⟩
      have hσ : ∀ x : ↥(KBox ty barPhi),
          argmaxCorrespondence (fun _ : ↥(KBox ty barPhi) ↦ barPhi i z.1)
            (fun x' ↦ multiAgentHJBJumpTarget ν ty (liftStrat ty f_off x'.1) i z.1) x =
            {multiAgentBestResponseNonzero ν ty barPhi (liftStrat ty f_off x.1) i z.1} :=
        fun x ↦ multiAgentHJBJump_argmax_eq_singleton hTy hPhi i hz_rg hz0 hzpos x
          (fun j hj w hw ↦ hπ_mem x trivial j hj w hw)
      exact MeasureTheory.continuous_of_argmaxCorrespondence_eq_singleton_of_continuousOn_graph
        hΓ hF hσ
    · refine (continuousOn_const (c := sInf (barPhi i z.1))).congr fun x _ ↦ ?_
      rw [multiAgentBestResponseNonzero_def]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hzpos

private lemma exists_bestResponseFixedPoint {n : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    {f_off : Fin (n + 1) → ℝ → ℝ}
    (hf_off_mem : ∀ i, ∀ z ∉ insert 0 (Set.range (ty i).ζ), f_off i z ∈ barPhi i z) :
    ∃ π_star : Fin (n + 1) → ℝ → ℝ,
      (∀ i z, π_star i z ∈ barPhi i z) ∧
      ∀ i, π_star i = multiAgentBestResponse ν ty barPhi (f_off i) π_star i := by
  classical
  have hTy' := (isAdmissibleTypeTuple_iff ν ty).mp hTy
  let _ : ∀ i, Fintype ↥(sigDom ty i) := fun i ↦ (Set.Finite.insert 0 (hTy'.2.2.2.1 i)).fintype
  have hmaps := mapsTo_nashMap hTy hPhi f_off
  let γ : C(↥(KBox ty barPhi), ↥(KBox ty barPhi)) :=
    ⟨hmaps.restrict (nashMap ν ty barPhi f_off) (KBox ty barPhi) (KBox ty barPhi),
      (continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_nashMap hTy hPhi f_off)).subtype_mk _⟩
  obtain ⟨x_star, hx_fix⟩ := TauCeti.schauderFixedPoint_compactConvex
    (isCompact_KBox hPhi) (convex_KBox hPhi) (nonempty_KBox hPhi) γ
  let π_star := liftStrat ty f_off x_star.1
  have hx_eq : nashMap ν ty barPhi f_off x_star.1 = x_star.1 := congrArg Subtype.val hx_fix
  refine ⟨π_star, liftStrat_mem_all hf_off_mem x_star.2, fun i ↦ funext fun w ↦ ?_⟩
  by_cases hw0 : w = 0
  · subst hw0
    have h0 : (0 : ℝ) ∈ sigDom ty i := Set.mem_insert 0 _
    rw [multiAgentBestResponse_zero_eq]
    dsimp only [π_star]
    rw [liftStrat_apply_mem f_off x_star.1 h0]
    have hpt := congrFun (congrFun hx_eq i) ⟨0, h0⟩
    simp only [nashMap, ↓reduceIte] at hpt
    exact hpt.symm
  · by_cases hw_rg : w ∈ Set.range (ty i).ζ
    · have hw_dom : w ∈ sigDom ty i := Set.mem_insert_of_mem 0 hw_rg
      rw [multiAgentBestResponse_nonzero_eq ν ty barPhi (f_off i) π_star i hw0 hw_rg]
      dsimp only [π_star]
      rw [liftStrat_apply_mem f_off x_star.1 hw_dom]
      have hpt := congrFun (congrFun hx_eq i) ⟨w, hw_dom⟩
      simp only [nashMap, hw0, ↓reduceIte] at hpt
      exact hpt.symm
    · have hw_ndom : w ∉ sigDom ty i := fun h ↦ h.elim hw0 hw_rg
      rw [multiAgentBestResponse_apply]
      simp only [hw0, hw_rg, ↓reduceIte]
      exact liftStrat_apply_notMem f_off x_star.1 hw_ndom

end BestResponseFixedPoint

/-! ### 3. Multi-Agent Signal-Driven Nash Equilibrium -/

section NashEquilibriumTheorem

/-- **Existence of a signal-driven Nash equilibrium** (`Theorem 2.10`, `main.tex` L531–548):
under `IsAdmissibleTypeTuple`,
`IsAdmissiblePosIntervals`, and a Borel measurable off-range selector `f_off` into `barPhi`, there
exists a signal-driven strategy profile `π_star : Fin (n + 1) → ℝ → ℝ` valued pointwise in `barPhi`
that forms a Nash equilibrium over all admissible strategies `𝒜¹ × ... × 𝒜^{n+1}`. -/
theorem multiAgentNashEquilibrium_exists {n : ℕ} {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Option (Fin (n + 1)) → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]
    (hDrv : HasMultiAgentDrivers P ℱ B N ν) {ty : Fin (n + 1) → InvestorType E}
    (hTy : IsAdmissibleTypeTuple ν ty) {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    {f_off : Fin (n + 1) → ℝ → ℝ} (hf_off_meas : ∀ i, Measurable (f_off i))
    (hf_off_mem : ∀ i, ∀ z ∉ insert 0 (Set.range (ty i).ζ), f_off i z ∈ barPhi i z)
    (T : ℝ≥0) :
    ∃ π_star : Fin (n + 1) → ℝ → ℝ,
      (∀ i z, π_star i z ∈ barPhi i z) ∧
      IsSignalDrivenNashEquilibrium hDrv.isFilteredIndepPreBrownian N ty T barPhi π_star := by
  obtain ⟨π_star, hπ_mem, hπ_fix⟩ := exists_bestResponseFixedPoint hTy hPhi hf_off_mem
  have hver : ∀ i : Fin (n + 1),
      Measurable (π_star i) ∧
      IsAdmissibleTypeStrategy ℱ T (barPhi i) (signalDrivenLift Ω (π_star i)) ∧
      ∀ φ_i : (ℝ≥0 × Ω) × ℝ → ℝ, IsAdmissibleTypeStrategy ℱ T (barPhi i) φ_i →
        multiAgentObjective hDrv.isFilteredIndepPreBrownian N ty T i
            (Function.update (fun j ↦ signalDrivenLift Ω (π_star j)) i φ_i) ≤
          multiAgentObjective hDrv.isFilteredIndepPreBrownian N ty T i
            (fun j ↦ signalDrivenLift Ω (π_star j)) := by
    intro i
    have hπ_peer : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π_star j z ∈ barPhi j z :=
      fun j _ z _ ↦ hπ_mem j z
    obtain ⟨_, hsig, hadm, hup, hatt, _⟩ := multiAgentVerification hDrv hTy hPhi i
      (hf_off_meas i) (hf_off_mem i) hπ_peer T
    have heq_br : multiAgentBestResponse ν ty barPhi (f_off i) π_star i = π_star i :=
      (hπ_fix i).symm
    rw [heq_br] at hsig hadm hatt
    refine ⟨((isSignalDrivenField_iff _ _).mp hsig).1, hadm, fun φ_i hφ_i ↦ ?_⟩
    have hupd : Function.update (fun j ↦ signalDrivenLift Ω (π_star j)) i
        (signalDrivenLift Ω (π_star i)) = fun j ↦ signalDrivenLift Ω (π_star j) :=
      Function.update_eq_self i _
    rw [hupd] at hatt
    exact (hup φ_i hφ_i).2.trans_eq hatt.symm
  exact ⟨π_star, hπ_mem, (isSignalDrivenNashEquilibrium_iff _ _ _ _ _ _).mpr
    ⟨fun i ↦ (hver i).1, (isNashEquilibrium_iff _ _ _ _ _ _).mpr
      ⟨fun i ↦ (hver i).2.1, fun i φ_i hφ_i ↦ (hver i).2.2 φ_i hφ_i⟩⟩⟩

/-- **Existence of a signal-driven Nash equilibrium** when `0 ∈ barPhi i z` holds outside each
investor's signal range `insert 0 (Set.range (ty i).ζ)`. -/
theorem multiAgentNashEquilibrium_exists_of_zero_mem {n : ℕ} {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Option (Fin (n + 1)) → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]
    (hDrv : HasMultiAgentDrivers P ℱ B N ν) {ty : Fin (n + 1) → InvestorType E}
    (hTy : IsAdmissibleTypeTuple ν ty) {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (h0 : ∀ i, ∀ z ∉ insert 0 (Set.range (ty i).ζ), (0 : ℝ) ∈ barPhi i z) (T : ℝ≥0) :
    ∃ π_star : Fin (n + 1) → ℝ → ℝ,
      (∀ i z, π_star i z ∈ barPhi i z) ∧
      IsSignalDrivenNashEquilibrium hDrv.isFilteredIndepPreBrownian N ty T barPhi π_star :=
  multiAgentNashEquilibrium_exists hDrv hTy hPhi (f_off := fun _ _ ↦ 0)
    (fun _ ↦ measurable_const) h0 T

end NashEquilibriumTheorem

/-! ### 4. Genuine Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

private lemma fin3_admissible_checks (ty : InvestorType (Fin 3))
    (hη0_gt : -1 < ty.η 0) (hη0_lt : ty.η 0 < 0)
    (hη1_gt : 0 < ty.η 1) (hη1_lt : ty.η 1 < 3)
    (hη2_gt : -1 < ty.η 2) (hη2_lt : ty.η 2 < 0)
    (hζ0 : ty.ζ 0 = 0) {z₁ : ℝ} (hz₁ : z₁ ≠ 0) (hζ1 : ty.ζ 1 = z₁) (hζ2 : ty.ζ 2 = z₁) :
    let ν : Measure (Fin 3) := Measure.count
    let K := signalKernel ν ty.η ty.ζ ty.η_meas ty.ζ_meas
    NonnegJumpCond ν ty.η ∧
    NoArbitrageJumpCond ν ty.η ty.ζ K ∧
    (Set.range ty.ζ).Finite ∧
    (∀ p : ℝ, 0 < p → Integrable (fun e ↦ (1 + ty.η e) ^ p) ν) ∧
    IsAdmissiblePosIntervals ν ty.η ty.ζ K (fun _ ↦ Set.Icc (-1 / 4 : ℝ) (1 / 4)) := by
  let ν : Measure (Fin 3) := Measure.count
  let K := signalKernel ν ty.η ty.ζ ty.η_meas ty.ζ_meas
  have hnonneg : NonnegJumpCond ν ty.η := by
    rw [nonnegJumpCond_iff]
    refine measure_mono_null (fun e he ↦ ?_) measure_empty
    simp only [Set.mem_ofPred_eq] at he
    match e with
    | 0 => linarith
    | 1 => linarith
    | 2 => linarith
  have hfib_eq : {e : Fin 3 | ty.ζ e = z₁} = {1, 2} := by
    ext e; fin_cases e <;> simp [hζ0, hζ1, hζ2, hz₁.symm]
  have hν_z₁_pos : 0 < ν {e : Fin 3 | ty.ζ e = z₁} := by
    rw [hfib_eq]
    have h1 : (1 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := by simp
    exact lt_of_lt_of_le (by simp [ν]) (measure_mono (Set.singleton_subset_iff.mpr h1))
  have hK_pt_pos {e : Fin 3} (he : ty.ζ e = z₁) : 0 < K z₁ {e} := by
    rw [show K = signalKernel ν ty.η ty.ζ ty.η_meas ty.ζ_meas from rfl,
      signalKernel_eq_atom_of_pos ν ty.η ty.ζ ty.η_meas ty.ζ_meas hz₁ hν_z₁_pos,
      smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton e),
      Set.singleton_inter_of_mem he]
    refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top ν _)) ?_
    simp [ν]
  have ha_lt : etaUnder ν ty.η ty.ζ K z₁ < 0 := by
    rw [etaUnder_of_ne_zero _ _ _ _ hz₁, jumpEssInf_def]
    by_contra hge; push Not at hge
    have hae : ∀ᵐ e ∂(K z₁), (0 : EReal) ≤ (ty.η e : EReal) :=
      (ae_essInf_le (f := fun e ↦ (ty.η e : EReal))).mono fun e he ↦ hge.trans he
    refine (hK_pt_pos hζ2).ne' (measure_mono_null (fun e he ↦ ?_) (ae_iff.mp hae))
    simp only [Set.mem_singleton_iff] at he
    subst he
    simp only [Set.mem_ofPred_eq, not_le]
    exact_mod_cast hη2_lt
  have hb_gt : 0 < etaOver ν ty.η ty.ζ K z₁ := by
    rw [etaOver_of_ne_zero _ _ _ _ hz₁, jumpEssSup_def]
    by_contra hle; push Not at hle
    have hae : ∀ᵐ e ∂(K z₁), (ty.η e : EReal) ≤ (0 : EReal) :=
      (ae_le_essSup (f := fun e ↦ (ty.η e : EReal))).mono fun e he ↦ he.trans hle
    refine (hK_pt_pos hζ1).ne' (measure_mono_null (fun e he ↦ ?_) (ae_iff.mp hae))
    simp only [Set.mem_singleton_iff] at he
    subst he
    simp only [Set.mem_ofPred_eq, not_le]
    exact_mod_cast hη1_gt
  have hnoarb : NoArbitrageJumpCond ν ty.η ty.ζ K := by
    rw [noArbitrageJumpCond_iff]
    have hnull : ((signalMeasure ν ty.ζ).restrict ({0}ᶜ : Set ℝ)) ({z₁}ᶜ : Set ℝ) = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton z₁).compl,
        signalMeasure_apply ν ty.ζ_meas.aemeasurable
          ((measurableSet_singleton z₁).compl.inter (measurableSet_singleton 0).compl)]
      refine measure_mono_null (fun e he ↦ ?_) measure_empty
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_singleton_iff] at he
      fin_cases e <;> simp [hζ0, hζ1, hζ2] at he
    filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
    have hzz₁ : z = z₁ := by simpa using hz
    subst hzz₁
    exact ⟨ha_lt, hb_gt⟩
  have hposInt : IsAdmissiblePosIntervals ν ty.η ty.ζ K
      (fun _ ↦ Set.Icc (-1 / 4 : ℝ) (1 / 4)) := by
    rw [isAdmissiblePosIntervals_iff]
    intro z hz_mem
    refine ⟨-1 / 4, 1 / 4, by norm_num, rfl, fun φ hφ ↦ Or.inr ?_⟩
    by_cases hz0 : z = 0
    · subst hz0
      have hset0 : {e : Fin 3 | ty.ζ e = 0 ∧ ty.η e ≠ 0} = {0} := by
        ext e; fin_cases e <;> simp [hζ0, hζ1, hζ2, hz₁, hη0_lt.ne]
      let μ₀ := ν.restrict {e : Fin 3 | ty.ζ e = 0 ∧ ty.η e ≠ 0}
      have hμ₀_ne0 : ν {e : Fin 3 | ty.ζ e = 0 ∧ ty.η e ≠ 0} ≠ 0 := by
        rw [hset0]; simp [ν]
      have hμ₀_pos : 0 < μ₀ {0} := by
        simp [μ₀, hset0, ν]
      have hae0 : ∀ᵐ e ∂μ₀, (ty.η e : EReal) = (ty.η 0 : EReal) := by
        rw [ae_iff, Measure.restrict_apply (show MeasurableSet {e : Fin 3 |
            ¬((ty.η e : EReal) = (ty.η 0 : EReal))} from
            ((continuous_coe_real_ereal.measurable.comp ty.η_meas)
              (measurableSet_singleton _)).compl)]
        refine measure_mono_null (fun e he ↦ ?_) measure_empty
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hset0, Set.mem_singleton_iff] at he
        exact he.1 (he.2 ▸ rfl)
      have ha0 : etaUnder ν ty.η ty.ζ K 0 = (ty.η 0 : EReal) := by
        rw [etaUnder_zero, jumpEssInf_def]
        refine le_antisymm ?_ (le_essInf_of_ae_le _ (hae0.mono fun e he ↦ he.ge))
        by_contra hlt; push Not at hlt
        have hae' : ∀ᵐ e ∂μ₀, (ty.η 0 : EReal) < (ty.η e : EReal) :=
          (ae_essInf_le (f := fun e ↦ (ty.η e : EReal))).mono fun e he ↦ hlt.trans_le he
        refine hμ₀_pos.ne' (measure_mono_null (fun e he ↦ ?_) (ae_iff.mp hae'))
        simp only [Set.mem_singleton_iff] at he; subst he; simp
      have hb0 : etaOver ν ty.η ty.ζ K 0 = (ty.η 0 : EReal) := by
        rw [etaOver_zero, jumpEssSup_def]
        refine le_antisymm (essSup_le_of_ae_le _ (hae0.mono fun e he ↦ he.le)) ?_
        by_contra hlt; push Not at hlt
        have hae' : ∀ᵐ e ∂μ₀, (ty.η e : EReal) < (ty.η 0 : EReal) :=
          (ae_le_essSup (f := fun e ↦ (ty.η e : EReal))).mono fun e he ↦ he.trans_lt hlt
        refine hμ₀_pos.ne' (measure_mono_null (fun e he ↦ ?_) (ae_iff.mp hae'))
        simp only [Set.mem_singleton_iff] at he; subst he; simp
      have h_adm0 : admissiblePosRange ν ty.η ty.ζ K 0 = Set.Iic (-(ty.η 0)⁻¹) := by
        rw [admissiblePosRange_def]
        simp [hμ₀_ne0, ha0, hb0, hη0_lt.not_gt, hη0_lt.not_ge]
      rw [h_adm0, interior_Iic, Set.mem_Iio]
      have hinv : (1 / 4 : ℝ) < -(ty.η 0)⁻¹ := by
        have hneg : 0 < -ty.η 0 := neg_pos.mpr hη0_lt
        rw [← inv_neg]
        nlinarith [mul_inv_cancel₀ hneg.ne', inv_pos.mpr hneg]
      exact hφ.2.trans_lt hinv
    · have hne_z : z = z₁ := by
        have hrg : z ∈ Set.range ty.ζ := (Set.mem_insert_iff.mp hz_mem).resolve_left hz0
        obtain ⟨e, rfl⟩ := hrg
        fin_cases e <;> simp_all
      rw [hne_z]
      have hfib_null : K z₁ {e : Fin 3 | ty.ζ e = z₁}ᶜ = 0 := by
        have hu : K z₁ Set.univ = 1 := measure_univ
        have hs : MeasurableSet {e : Fin 3 | ty.ζ e = z₁} := ty.ζ_meas (measurableSet_singleton z₁)
        rw [← Set.union_compl_self {e : Fin 3 | ty.ζ e = z₁},
          measure_union disjoint_compl_right hs.compl,
          show K z₁ {e | ty.ζ e = z₁} = 1 from
            signalKernel_fiber_eq_one_of_pos ν ty.η ty.ζ ty.η_meas ty.ζ_meas hz₁ hν_z₁_pos] at hu
        exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp
          (by simpa using hu.le))
      have hae_12 : ∀ᵐ e ∂(K z₁), e = 1 ∨ e = 2 := by
        refine (ae_iff.mpr hfib_null).mono fun e he ↦ ?_
        have hmem : e ∈ {e : Fin 3 | ty.ζ e = z₁} := by simpa using he
        rw [hfib_eq] at hmem
        simpa using hmem
      have ha_ge : (ty.η 2 : EReal) ≤ etaUnder ν ty.η ty.ζ K z₁ := by
        rw [etaUnder_of_ne_zero _ _ _ _ hz₁, jumpEssInf_def]
        refine le_essInf_of_ae_le _ (hae_12.mono fun e he ↦ ?_)
        rcases he with rfl | rfl
        · exact EReal.coe_le_coe_iff.mpr (hη2_lt.le.trans hη1_gt.le)
        · exact le_rfl
      have hb_le : etaOver ν ty.η ty.ζ K z₁ ≤ (ty.η 1 : EReal) := by
        rw [etaOver_of_ne_zero _ _ _ _ hz₁, jumpEssSup_def]
        refine essSup_le_of_ae_le _ (hae_12.mono fun e he ↦ ?_)
        rcases he with rfl | rfl
        · exact le_rfl
        · exact EReal.coe_le_coe_iff.mpr (hη2_lt.le.trans hη1_gt.le)
      have ha_real : etaUnder ν ty.η ty.ζ K z₁ = ((etaUnder ν ty.η ty.ζ K z₁).toReal : EReal) :=
        (EReal.coe_toReal ((ha_lt.trans (by norm_num : (0 : EReal) < ⊤)).ne)
          ((lt_of_lt_of_le (EReal.bot_lt_coe _) ha_ge).ne')).symm
      have hb_real : etaOver ν ty.η ty.ζ K z₁ = ((etaOver ν ty.η ty.ζ K z₁).toReal : EReal) :=
        (EReal.coe_toReal ((lt_of_le_of_lt hb_le (EReal.coe_lt_top _)).ne)
          ((lt_trans (by norm_num : (⊥ : EReal) < 0) hb_gt).ne')).symm
      have ha_bds : ty.η 2 ≤ (etaUnder ν ty.η ty.ζ K z₁).toReal ∧
          (etaUnder ν ty.η ty.ζ K z₁).toReal < 0 := by
        rw [← EReal.coe_le_coe_iff, ← EReal.coe_lt_coe_iff, ← ha_real]
        exact ⟨ha_ge, ha_lt⟩
      have hb_bds : 0 < (etaOver ν ty.η ty.ζ K z₁).toReal ∧
          (etaOver ν ty.η ty.ζ K z₁).toReal ≤ ty.η 1 := by
        rw [← EReal.coe_lt_coe_iff, ← EReal.coe_le_coe_iff, ← hb_real]
        exact ⟨hb_gt, hb_le⟩
      have h_adm : admissiblePosRange ν ty.η ty.ζ K z₁ =
          Set.Icc (-((etaOver ν ty.η ty.ζ K z₁).toReal)⁻¹)
            (-((etaUnder ν ty.η ty.ζ K z₁).toReal)⁻¹) := by
        rw [admissiblePosRange_def, ite_eq_right hz₁]
        conv_lhs => rw [ha_real, hb_real, erealInvReal_coe, erealInvReal_coe]
      rw [h_adm, interior_Icc, Set.mem_Ioo]
      have hlo_lt : -((etaOver ν ty.η ty.ζ K z₁).toReal)⁻¹ < -1 / 4 := by
        have h1 : (etaOver ν ty.η ty.ζ K z₁).toReal⁻¹ > 1 / 4 := by
          nlinarith [mul_inv_cancel₀ hb_bds.1.ne', inv_pos.mpr hb_bds.1, hb_bds.2]
        linarith
      have hhi_gt : 1 / 4 < -((etaUnder ν ty.η ty.ζ K z₁).toReal)⁻¹ := by
        have hneg : 0 < -(etaUnder ν ty.η ty.ζ K z₁).toReal := neg_pos.mpr ha_bds.2
        rw [← inv_neg]
        nlinarith [mul_inv_cancel₀ hneg.ne', inv_pos.mpr hneg, ha_bds.1, hη2_gt]
      exact ⟨hlo_lt.trans_le hφ.1, hφ.2.trans_lt hhi_gt⟩
  exact ⟨hnonneg, hnoarb, Set.toFinite _, fun _ _ ↦ Integrable.of_finite, hposInt⟩

/-- Non-vacuity witness for `multiAgentNashEquilibrium_exists`: there exist filtered Brownian and
Poisson drivers on `E = Fin 3` with counting intensity `ν`, a genuinely heterogeneous two-player
admissible type tuple `ty : Fin 2 → InvestorType (Fin 3)` (spanning both CRRA risk-aversion regimes
`α₀ = 2 > 1` and `α₁ = 1 / 2 < 1`), non-degenerate compact admissible intervals
`barPhi = fun _ _ ↦ Set.Icc (-1 / 4 : ℝ) (1 / 4)`, and a signal-driven Nash equilibrium `π_star`
for every horizon `T : ℝ≥0`. -/
theorem exists_multiAgentNashEquilibrium_nonempty (T : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : Option (Fin 2) → ℝ≥0 → Ω → ℝ)
      (N : Ω → Measure (ℝ≥0 × Fin 3)) (hDrv : HasMultiAgentDrivers P ℱ B N Measure.count)
      (ty : Fin 2 → InvestorType (Fin 3)) (barPhi : Fin 2 → ℝ → Set ℝ)
      (π_star : Fin 2 → ℝ → ℝ),
      ty 0 ≠ ty 1 ∧
      (ty 0).α = 2 ∧ (ty 1).α = 1 / 2 ∧
      barPhi = (fun _ _ ↦ Set.Icc (-1 / 4 : ℝ) (1 / 4)) ∧
      IsAdmissibleTypeTuple (Measure.count : Measure (Fin 3)) ty ∧
      (∀ j, IsAdmissiblePosIntervals (Measure.count : Measure (Fin 3)) (ty j).η (ty j).ζ
        (signalKernel Measure.count (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas)
        (barPhi j)) ∧
      (∀ i z, π_star i z ∈ barPhi i z) ∧
      IsSignalDrivenNashEquilibrium hDrv.isFilteredIndepPreBrownian N ty T barPhi π_star := by
  let ty0 : InvestorType (Fin 3) :=
    { x₀ := 1
      r := 0.02
      κ := 0.08
      σ := 0.2
      σ₀ := 0.3
      η := fun e ↦ match e with | 0 => -1 / 2 | 1 => 1 / 2 | 2 => -1 / 3
      ζ := fun e ↦ if e = 0 then 0 else 1
      α := 2
      θ := 0.5
      η_meas := .of_discrete
      ζ_meas := .of_discrete
      x₀_pos := by norm_num
      σ_nonneg := by norm_num
      σ₀_nonneg := by norm_num
      α_pos := by norm_num
      α_ne_one := by norm_num
      θ_nonneg := by norm_num
      θ_le_one := by norm_num }
  let ty1 : InvestorType (Fin 3) :=
    { x₀ := 2
      r := 0.03
      κ := 0.1
      σ := 0.3
      σ₀ := 0.4
      η := fun e ↦ match e with | 0 => -1 / 2 | 1 => 1 / 3 | 2 => -1 / 4
      ζ := fun e ↦ if e = 0 then 0 else 2
      α := 1 / 2
      θ := 0.25
      η_meas := .of_discrete
      ζ_meas := .of_discrete
      x₀_pos := by norm_num
      σ_nonneg := by norm_num
      σ₀_nonneg := by norm_num
      α_pos := by norm_num
      α_ne_one := by norm_num
      θ_nonneg := by norm_num
      θ_le_one := by norm_num }
  let ty : Fin 2 → InvestorType (Fin 3) := fun i ↦ if i = 0 then ty0 else ty1
  let barPhi : Fin 2 → ℝ → Set ℝ := fun _ _ ↦ Set.Icc (-1 / 4 : ℝ) (1 / 4)
  have h0 := fin3_admissible_checks ty0 (by dsimp [ty0]; norm_num) (by dsimp [ty0]; norm_num)
    (by dsimp [ty0]; norm_num) (by dsimp [ty0]; norm_num)
    (by dsimp [ty0]; norm_num) (by dsimp [ty0]; norm_num)
    (by simp [ty0]) (by norm_num : (1 : ℝ) ≠ 0) (by simp [ty0]) (by simp [ty0])
  have h1 := fin3_admissible_checks ty1 (by dsimp [ty1]; norm_num) (by dsimp [ty1]; norm_num)
    (by dsimp [ty1]; norm_num) (by dsimp [ty1]; norm_num)
    (by dsimp [ty1]; norm_num) (by dsimp [ty1]; norm_num)
    (by simp [ty1]) (by norm_num : (2 : ℝ) ≠ 0) (by simp [ty1]) (by simp [ty1])
  have hTy : IsAdmissibleTypeTuple (Measure.count : Measure (Fin 3)) ty := by
    rw [isAdmissibleTypeTuple_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      fin_cases i <;> simp only [ty, Fin.isValue]
    · dsimp [ty0]; norm_num
    · dsimp [ty1]; norm_num
    · exact h0.1
    · exact h1.1
    · exact h0.2.1
    · exact h1.2.1
    · exact h0.2.2.1
    · exact h1.2.2.1
    · exact h0.2.2.2.1
    · exact h1.2.2.2.1
  have hPhi : ∀ j, IsAdmissiblePosIntervals (Measure.count : Measure (Fin 3)) (ty j).η (ty j).ζ
      (signalKernel Measure.count (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j) := by
    intro j
    fin_cases j
    · exact h0.2.2.2.2
    · exact h1.2.2.2.2
  have h_zero_mem : ∀ i, ∀ z ∉ insert 0 (Set.range (ty i).ζ), (0 : ℝ) ∈ barPhi i z :=
    fun _ _ _ ↦ by norm_num [barPhi]
  obtain ⟨Ω, mΩ, P, ℱ, B, N, hDrv⟩ :=
    exists_hasMultiAgentDrivers 1 (Measure.count : Measure (Fin 3))
  obtain ⟨π_star, hπ_mem, hπ_eq⟩ :=
    multiAgentNashEquilibrium_exists_of_zero_mem hDrv hTy hPhi h_zero_mem T
  have hne : ty 0 ≠ ty 1 := by
    intro heq
    have hα := congrArg InvestorType.α heq
    simp [ty, ty0, ty1] at hα
    norm_num at hα
  exact ⟨Ω, mΩ, P, ℱ, B, N, hDrv, ty, barPhi, π_star, hne, by simp [ty, ty0],
    by simp [ty, ty1], rfl, hTy, hPhi, hπ_mem, hπ_eq⟩

end NonVacuityWitness

end Papers.arxiv_2503_16039

end
