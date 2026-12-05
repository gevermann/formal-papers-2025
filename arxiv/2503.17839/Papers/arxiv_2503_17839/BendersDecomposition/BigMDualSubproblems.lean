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

public import Papers.arxiv_2503_17839.BendersDecomposition.ArsoSubproblemDuality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Big-M Linearized Dual Subproblems for ARO and ARSO and Source Discrepancy Witnesses

Formalization of the single-level Big-$M$ MILP dual subproblem reformulations for Adaptive Robust
Optimization (ARO, Eqs. `(15)`--`(16)` and Appendix B) and Adaptive Robust Stochastic Optimization
(ARSO, Eq. `(18)` and Appendix C) in García-Muñoz and Duran-Mateluna (`arXiv:2503.17839v1`),
together with exact counterexamples documenting the Eq. `(17)` primal Big-$M$ constant deficiency
and the Appendix B objective/feasibility discrepancies.

## Main declarations

- **Big-$M$ dual bounds and ARO Big-$M$ dual subproblem**: `isBigMLinearized_abs_dual_le`,
  `IsAroDualBoundedByM`, `AroBigMDspSol`, `IsAroBigMDspFeasible`, `aroBigMDspObj`,
  `aroBigMDspObj_eq_aroDualObj`, `aroBigMDsp_eq_sSup_boundedDual`,
  `aroLpRecourse_eq_sSup_bigMDsp`.
- **ARSO Big-$M$ dual subproblem**: `IsArsoDualBoundedByM`, `ArsoBigMDspSol`,
  `IsArsoBigMDspFeasible`, `arsoBigMDspObj`, `arsoBigMDspObj_eq_arsoDualObj`,
  `arsoBigMDsp_eq_sSup_boundedDual`, `arsoLpRecourse_eq_sSup_bigMDsp`.
- **Source discrepancy counterexamples**: `literalAppendixBAroDualObj`,
  `LiteralAppendixBAroDualFeasible`, `exists_literalAppendixBAroDualObj_neq_aroBigMDspObj`,
  `exists_literalAppendixBAroDualFeasible_not_aroDualFeasible`,
  `exists_primalBigMBound_too_small`.

## Source correspondence

Corresponds to Section 5.2 (`\label{BOU_Constraints}`, Eq. `(17)`), Appendix B, and Appendix C of
`Article.tex` (`arXiv:2503.17839v1`).

## Formalization Notes

1. Section 5.2 Eq. `(17)` defines $M$ via `primalBigMBound`, which bounds primal realizations
   $\widetilde{PL}, \widetilde{PV}$ rather than dual multipliers $\mathbf{a}, \mathbf{i}$ in
   `(16c)-(16j)`; we show `sSup ≤ 4 < 200 ≤ aroLpRecourse` (`M = 2`) on a 1-bus instance.
2. Appendix B omits $\mathbf{i}_{i,t}$ on $\overline{PV}_t$, omits
   $-PB(1 - \nu_i^{bt})\mathbf{m}_{i,t}$ (following Appendix A line 938's omission of
   $-PB(1 - \nu_i^{bt})$), writes $\le 0$ instead of $= 0$ on voltage dual balance, reverses
   directed line-incidence signs in the bus voltage and phase-angle dual rows, omits $\sum_t$ on
   the thermal dual sum, and retains $\rho_s$ in ARO dual inequalities.
-/

@[expose] public section

namespace Papers.arxiv_2503_17839

/-! ### 1. Big-M Dual Bounds and Exactness for ARO -/

section AroBigMDsp

variable {B L : Type*} {T : ℕ} {R : Type*}

/-- Every feasible McCormick / Big-$M$ linearization `IsBigMLinearized M vPlus vMinus dualVar ...`
with binary indicators `(vPlus, vMinus)` unconditionally forces `|dualVar| ≤ M` as well as the
exact product identities `auxPlus = vPlus * dualVar` and `auxMinus = vMinus * dualVar`. -/
theorem isBigMLinearized_abs_dual_le {M vPlus vMinus dualVar auxPlus auxMinus : ℝ}
    (hvPlus : Optimization.IsBinary vPlus) (hvMinus : Optimization.IsBinary vMinus)
    (hlin : IsBigMLinearized M vPlus vMinus dualVar auxPlus auxMinus) :
    |dualVar| ≤ M ∧ auxPlus = vPlus * dualVar ∧ auxMinus = vMinus * dualVar := by
  rcases hvPlus with rfl | rfl <;> rcases hvMinus with rfl | rfl <;>
    simp only [isBigMLinearized_iff, abs_le] at hlin ⊢ <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Uniform Big-$M$ magnitude bound on the uncertainty-coupled ARO dual multipliers `a` and `iDual`.
-/
def IsAroDualBoundedByM (M : ℝ) (μ : AroDualVars B L T R) : Prop :=
  (∀ i t, |μ.a i t| ≤ M) ∧ (∀ i t, |μ.iDual i t| ≤ M)

theorem isAroDualBoundedByM_def (M : ℝ) (μ : AroDualVars B L T R) :
    IsAroDualBoundedByM M μ = ((∀ i t, |μ.a i t| ≤ M) ∧ (∀ i t, |μ.iDual i t| ≤ M)) := rfl

@[simp, grind =]
theorem isAroDualBoundedByM_iff (M : ℝ) (μ : AroDualVars B L T R) :
    IsAroDualBoundedByM M μ ↔ (∀ i t, |μ.a i t| ≤ M) ∧ (∀ i t, |μ.iDual i t| ≤ M) := Iff.rfl

/-- Decision variables for the Big-$M$ linearized ARO dual subproblem (Eqs. `(15)`--`(16)`): dual
multipliers `dual`, binary extreme-point indicators `choice`, and bilinear linearization auxiliaries
`aPlus`, `aMinus`, `iPlus`, `iMinus`. -/
@[ext]
structure AroBigMDspSol (B L : Type*) (T : ℕ) (R : Type*) where
  /-- Operational subproblem dual multipliers. -/
  dual : AroDualVars B L T R
  /-- Binary active-load and PV uncertainty deviation indicators. -/
  choice : BinaryUncChoice B T
  /-- Auxiliary linearization variables representing `vPlus * dual.a`. -/
  aPlus : B → Fin T → ℝ
  /-- Auxiliary linearization variables representing `vMinus * dual.a`. -/
  aMinus : B → Fin T → ℝ
  /-- Auxiliary linearization variables representing `uPlus * dual.iDual`. -/
  iPlus : B → Fin T → ℝ
  /-- Auxiliary linearization variables representing `uMinus * dual.iDual`. -/
  iMinus : B → Fin T → ℝ

/-- Feasibility predicate for the Big-$M$ linearized ARO dual subproblem under integer uncertainty
budgets `kpl, kpv` and linearization constant `M`. -/
def IsAroBigMDspFeasible [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (kpl kpv : ℕ) (M : ℝ)
    (s : AroBigMDspSol B L T R) : Prop :=
  AroDualFeasible G s.dual ∧
  IsBudgetedBinaryChoice (kpl : ℝ) (kpv : ℝ) s.choice ∧
  (∀ i t, IsBigMLinearized M (s.choice.vPlus i t) (s.choice.vMinus i t)
    (s.dual.a i t) (s.aPlus i t) (s.aMinus i t)) ∧
  (∀ i t, IsBigMLinearized M (s.choice.uPlus t) (s.choice.uMinus t)
    (s.dual.iDual i t) (s.iPlus i t) (s.iMinus i t))

theorem isAroBigMDspFeasible_def [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (kpl kpv : ℕ) (M : ℝ) (s : AroBigMDspSol B L T R) :
    IsAroBigMDspFeasible G kpl kpv M s =
      (AroDualFeasible G s.dual ∧
       IsBudgetedBinaryChoice (kpl : ℝ) (kpv : ℝ) s.choice ∧
       (∀ i t, IsBigMLinearized M (s.choice.vPlus i t) (s.choice.vMinus i t)
         (s.dual.a i t) (s.aPlus i t) (s.aMinus i t)) ∧
       (∀ i t, IsBigMLinearized M (s.choice.uPlus t) (s.choice.uMinus t)
         (s.dual.iDual i t) (s.iPlus i t) (s.iMinus i t))) := rfl

@[simp, grind =]
theorem isAroBigMDspFeasible_iff [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (kpl kpv : ℕ) (M : ℝ) (s : AroBigMDspSol B L T R) :
    IsAroBigMDspFeasible G kpl kpv M s ↔
      AroDualFeasible G s.dual ∧
      IsBudgetedBinaryChoice (kpl : ℝ) (kpv : ℝ) s.choice ∧
      (∀ i t, IsBigMLinearized M (s.choice.vPlus i t) (s.choice.vMinus i t)
        (s.dual.a i t) (s.aPlus i t) (s.aMinus i t)) ∧
      (∀ i t, IsBigMLinearized M (s.choice.uPlus t) (s.choice.uMinus t)
        (s.dual.iDual i t) (s.iPlus i t) (s.iMinus i t)) := Iff.rfl

/-- Linearized objective function of the Big-$M$ ARO dual subproblem (Eqs. `(15)` and
`(16a)`--`(16b)`), including phase-angle bound dual terms `angleMin * nMin + angleMax * nMax`. -/
def aroBigMDspObj [Fintype B] [Fintype L] [Fintype R]
    (G : DistributionGrid B L T R) (U : ForecastDeviation B T) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (s : AroBigMDspSol B L T R) : ℝ :=
  (∑ i : B, ∑ t : Fin T,
    (-(U.nomPL i t * s.dual.a i t + U.devPL i t * (s.aPlus i t - s.aMinus i t)) -
      G.loadQ i t * s.dual.b i t + G.genPmax i * s.dual.f i t +
      G.genQmin i * s.dual.gMin i t + G.genQmax i * s.dual.gMax i t +
      G.voltMin i * s.dual.hMin i t + G.voltMax i * s.dual.hMax i t +
      (U.nomPV t * x.gammaPv i * s.dual.iDual i t +
        U.devPV t * (s.iPlus i t - s.iMinus i t) * x.gammaPv i) +
      G.socMin * x.gammaBat i * s.dual.kMin i t + G.socMax * x.gammaBat i * s.dual.kMax i t +
      G.maxBatPower * w i t * s.dual.lDual i t +
      (G.maxBatPower * (1 - w i t) - G.maxBatPower * (1 - x.nuBat i)) * s.dual.mDual i t +
      G.angleMin i * s.dual.nMin i t + G.angleMax i * s.dual.nMax i t)) -
  (∑ l : L, ∑ t : Fin T, ∑ r : R, G.lineSmax l * G.thermC r * s.dual.e l t r) +
  (if ht : 0 < T then ∑ i : B, G.socInit * x.gammaBat i * s.dual.j i ⟨0, ht⟩ else 0)

theorem aroBigMDspObj_def [Fintype B] [Fintype L] [Fintype R]
    (G : DistributionGrid B L T R) (U : ForecastDeviation B T) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (s : AroBigMDspSol B L T R) :
    aroBigMDspObj G U x w s =
      (∑ i : B, ∑ t : Fin T,
        (-(U.nomPL i t * s.dual.a i t + U.devPL i t * (s.aPlus i t - s.aMinus i t)) -
          G.loadQ i t * s.dual.b i t + G.genPmax i * s.dual.f i t +
          G.genQmin i * s.dual.gMin i t + G.genQmax i * s.dual.gMax i t +
          G.voltMin i * s.dual.hMin i t + G.voltMax i * s.dual.hMax i t +
          (U.nomPV t * x.gammaPv i * s.dual.iDual i t +
            U.devPV t * (s.iPlus i t - s.iMinus i t) * x.gammaPv i) +
          G.socMin * x.gammaBat i * s.dual.kMin i t +
          G.socMax * x.gammaBat i * s.dual.kMax i t +
          G.maxBatPower * w i t * s.dual.lDual i t +
          (G.maxBatPower * (1 - w i t) - G.maxBatPower * (1 - x.nuBat i)) * s.dual.mDual i t +
          G.angleMin i * s.dual.nMin i t + G.angleMax i * s.dual.nMax i t)) -
      (∑ l : L, ∑ t : Fin T, ∑ r : R, G.lineSmax l * G.thermC r * s.dual.e l t r) +
      (if ht : 0 < T then ∑ i : B, G.socInit * x.gammaBat i * s.dual.j i ⟨0, ht⟩ else 0) :=
  rfl

@[simp, grind =]
theorem aroBigMDspObj_apply [Fintype B] [Fintype L] [Fintype R]
    (G : DistributionGrid B L T R) (U : ForecastDeviation B T) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (s : AroBigMDspSol B L T R) :
    aroBigMDspObj G U x w s =
      (∑ i : B, ∑ t : Fin T,
        (-(U.nomPL i t * s.dual.a i t + U.devPL i t * (s.aPlus i t - s.aMinus i t)) -
          G.loadQ i t * s.dual.b i t + G.genPmax i * s.dual.f i t +
          G.genQmin i * s.dual.gMin i t + G.genQmax i * s.dual.gMax i t +
          G.voltMin i * s.dual.hMin i t + G.voltMax i * s.dual.hMax i t +
          (U.nomPV t * x.gammaPv i * s.dual.iDual i t +
            U.devPV t * (s.iPlus i t - s.iMinus i t) * x.gammaPv i) +
          G.socMin * x.gammaBat i * s.dual.kMin i t +
          G.socMax * x.gammaBat i * s.dual.kMax i t +
          G.maxBatPower * w i t * s.dual.lDual i t +
          (G.maxBatPower * (1 - w i t) - G.maxBatPower * (1 - x.nuBat i)) * s.dual.mDual i t +
          G.angleMin i * s.dual.nMin i t + G.angleMax i * s.dual.nMax i t)) -
      (∑ l : L, ∑ t : Fin T, ∑ r : R, G.lineSmax l * G.thermC r * s.dual.e l t r) +
      (if ht : 0 < T then ∑ i : B, G.socInit * x.gammaBat i * s.dual.j i ⟨0, ht⟩ else 0) :=
  rfl

/-- On every Big-$M$ feasible ARO dual solution `s`, `aroBigMDspObj` equals `aroDualObj`
evaluated at the realized binary uncertainty point `realizeBinaryUnc U s.choice` and dual vector
`s.dual`. -/
theorem aroBigMDspObj_eq_aroDualObj [Fintype B] [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (U : ForecastDeviation B T) (kpl kpv : ℕ) (M : ℝ)
    (x : InvestmentPlan B) (w : B → Fin T → ℝ) (s : AroBigMDspSol B L T R)
    (hs : IsAroBigMDspFeasible G kpl kpv M s) :
    aroBigMDspObj G U x w s = aroDualObj G x w (realizeBinaryUnc U s.choice) s.dual ∧
    IsAroDualBoundedByM M s.dual := by
  rw [isAroBigMDspFeasible_iff] at hs
  rcases hs with ⟨_, hc, hlinA, hlinI⟩
  rw [isBudgetedBinaryChoice_iff] at hc
  have hA : ∀ i t, |s.dual.a i t| ≤ M ∧
      s.aPlus i t = s.choice.vPlus i t * s.dual.a i t ∧
      s.aMinus i t = s.choice.vMinus i t * s.dual.a i t := fun i t ↦
    isBigMLinearized_abs_dual_le (hc.2.2.1 i t) (hc.2.2.2.1 i t) (hlinA i t)
  have hI : ∀ i t, |s.dual.iDual i t| ≤ M ∧
      s.iPlus i t = s.choice.uPlus t * s.dual.iDual i t ∧
      s.iMinus i t = s.choice.uMinus t * s.dual.iDual i t := fun i t ↦
    isBigMLinearized_abs_dual_le (hc.1 t) (hc.2.1 t) (hlinI i t)
  refine ⟨?_, ⟨fun i t ↦ (hA i t).1, fun i t ↦ (hI i t).1⟩⟩
  rw [aroBigMDspObj_apply, aroDualObj_apply]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  have hload := bigM_bilinear_load_eq_of_isBigMLinearized U s.choice i t (hc.2.2.1 i t)
    (hc.2.2.2.1 i t) (hA i t).1 (hlinA i t)
  have hpv := bigM_bilinear_pv_eq_of_isBigMLinearized U s.choice t (gammaPV := x.gammaPv i)
    (hc.1 t) (hc.2.1 t) (hI i t).1 (hlinI i t)
  rw [← hload, ← hpv]
  ring

private lemma sSup_eq_of_subset_and_dom {S₁ S₂ : Set ℝ}
    (hsub : S₁ ⊆ S₂) (hdom : ∀ y ∈ S₂, ∃ z ∈ S₁, y ≤ z) : sSup S₁ = sSup S₂ := by
  by_cases h₂ : S₂.Nonempty
  · obtain ⟨y₀, hy₀⟩ := h₂
    obtain ⟨z₀, hz₀, _⟩ := hdom y₀ hy₀
    have h₁ : S₁.Nonempty := ⟨z₀, hz₀⟩
    by_cases hB₁ : BddAbove S₁
    · obtain ⟨hi, hhi⟩ := hB₁
      have hB₂ : BddAbove S₂ := ⟨hi, fun y hy ↦ by
        obtain ⟨z, hz, hyz⟩ := hdom y hy
        exact hyz.trans (hhi hz)⟩
      refine le_antisymm ?_ ?_
      · exact csSup_le h₁ fun z hz ↦ le_csSup hB₂ (hsub hz)
      · exact csSup_le ⟨y₀, hy₀⟩ fun y hy ↦ by
          obtain ⟨z, hz, hyz⟩ := hdom y hy
          exact hyz.trans (le_csSup ⟨hi, hhi⟩ hz)
    · have hB₂ : ¬BddAbove S₂ := fun hB₂ ↦ hB₁ (hB₂.mono hsub)
      rw [Real.sSup_of_not_bddAbove hB₁, Real.sSup_of_not_bddAbove hB₂]
  · have h₂E : S₂ = ∅ := Set.not_nonempty_iff_eq_empty.mp h₂
    have h₁E : S₁ = ∅ := Set.subset_empty_iff.mp (hsub.trans h₂E.subset)
    rw [h₁E, h₂E]

private lemma finite_isBinary_univ (ι : Type*) [Finite ι] :
    ({u : ι → ℝ | ∀ i, Optimization.IsBinary (u i)}).Finite := by
  have hbin : ({x : ℝ | Optimization.IsBinary x}).Finite := by
    rw [show {x : ℝ | Optimization.IsBinary x} = {0, 1} by ext x; simp [Optimization.isBinary_iff]]
    exact (Set.finite_singleton 1).insert 0
  exact Set.Finite.pi' fun _ ↦ hbin

private lemma finite_isBudgetedBinaryChoice [Finite B] (kpl kpv : ℕ) :
    ({c : BinaryUncChoice B T | IsBudgetedBinaryChoice (kpl : ℝ) (kpv : ℝ) c}).Finite := by
  let toTuple : BinaryUncChoice B T →
      ((Fin T → ℝ) × (Fin T → ℝ)) × ((B × Fin T → ℝ) × (B × Fin T → ℝ)) :=
    fun c ↦ ((c.uPlus, c.uMinus), (Function.uncurry c.vPlus, Function.uncurry c.vMinus))
  have hinj : Function.Injective toTuple := fun c₁ c₂ h ↦ by
    rcases Prod.mk.inj h with ⟨h1, h2⟩; rcases Prod.mk.inj h1 with ⟨hu1, hu2⟩
    rcases Prod.mk.inj h2 with ⟨hv1, hv2⟩; cases c₁; cases c₂
    simp only [BinaryUncChoice.mk.injEq] at hu1 hu2 hv1 hv2 ⊢
    exact ⟨hu1, hu2, funext₂ fun i t ↦ congrFun hv1 (i, t),
      funext₂ fun i t ↦ congrFun hv2 (i, t)⟩
  have hprod := ((finite_isBinary_univ (Fin T)).prod (finite_isBinary_univ (Fin T))).prod
    ((finite_isBinary_univ (B × Fin T)).prod (finite_isBinary_univ (B × Fin T)))
  refine Set.Finite.of_finite_image (hprod.subset ?_) hinj.injOn
  rintro _ ⟨c, hc, rfl⟩
  rw [Set.mem_ofPred_eq, isBudgetedBinaryChoice_iff] at hc
  exact ⟨⟨hc.1, hc.2.1⟩, ⟨fun p ↦ hc.2.2.1 p.1 p.2, fun p ↦ hc.2.2.2.1 p.1 p.2⟩⟩

private lemma exists_binaryUncChoice_ge [Fintype B]
    {U : ForecastDeviation B T} (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t) (kpl kpv : ℕ)
    (wPL wPV : B → Fin T → ℝ) {u : UncertaintyPoint B T}
    (hu : u ∈ decomposedBudgetedSet U (kpl : ℝ) (kpv : ℝ)) :
    ∃ c : BinaryUncChoice B T, IsBudgetedBinaryChoice (kpl : ℝ) (kpv : ℝ) c ∧
      ∑ i, ∑ t, (wPL i t * u.pl i t + wPV i t * u.pv t) ≤
        ∑ i, ∑ t, (wPL i t * (realizeBinaryUnc U c).pl i t +
          wPV i t * (realizeBinaryUnc U c).pv t) := by
  classical
  let obj : UncertaintyPoint B T → ℝ :=
    fun u' ↦ ∑ i : B, ∑ t : Fin T, (wPL i t * u'.pl i t + wPV i t * u'.pv t)
  let C : Set (BinaryUncChoice B T) := {c | IsBudgetedBinaryChoice (kpl : ℝ) (kpv : ℝ) c}
  have hCne : C.Nonempty := ⟨⟨0, 0, 0, 0⟩, by
    rw [Set.mem_ofPred_eq, isBudgetedBinaryChoice_iff]
    exact ⟨fun _ ↦ Optimization.isBinary_zero, fun _ ↦ Optimization.isBinary_zero,
      fun _ _ ↦ Optimization.isBinary_zero, fun _ _ ↦ Optimization.isBinary_zero,
      fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, by simp, fun _ ↦ by simp⟩⟩
  have hCfin : C.Finite := finite_isBudgetedBinaryChoice kpl kpv
  have himgFin : ((fun c ↦ obj (realizeBinaryUnc U c)) '' C).Finite := hCfin.image _
  obtain ⟨m, hmMem, hmMax⟩ := himgFin.toFinset.exists_max_image id
    ((Set.Finite.toFinset_nonempty himgFin).mpr (hCne.image _))
  rw [Set.Finite.mem_toFinset] at hmMem
  have hmGreatest : IsGreatest ((fun c ↦ obj (realizeBinaryUnc U c)) '' C) m :=
    ⟨hmMem, fun y hy ↦ hmMax y ((Set.Finite.mem_toFinset himgFin).mpr hy)⟩
  obtain ⟨cStar, hcStar, rfl⟩ := hmMem
  have hBddU : BddAbove (obj '' decomposedBudgetedSet U (kpl : ℝ) (kpv : ℝ)) := by
    refine ⟨∑ i : B, ∑ t : Fin T, (|wPL i t| * (U.nomPL i t + U.devPL i t) +
      |wPV i t| * (U.nomPV t + U.devPV t)), ?_⟩
    rintro _ ⟨u', hu', rfl⟩
    rw [mem_decomposedBudgetedSet_iff, mem_decomposedLoadSet_iff, mem_decomposedPvSet_iff] at hu'
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ add_le_add ?_ ?_
    · have hpl : u'.pl i t ≤ U.nomPL i t + U.devPL i t := by
        linarith [(abs_le.mp (hu'.1.2.1 i t)).2]
      calc wPL i t * u'.pl i t ≤ |wPL i t| * u'.pl i t :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (hu'.1.1 i t)
        _ ≤ |wPL i t| * (U.nomPL i t + U.devPL i t) :=
            mul_le_mul_of_nonneg_left hpl (abs_nonneg _)
    · have hpv : u'.pv t ≤ U.nomPV t + U.devPV t := by
        linarith [(abs_le.mp (hu'.2.2.1 t)).2]
      calc wPV i t * u'.pv t ≤ |wPV i t| * u'.pv t :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (hu'.2.1 t)
        _ ≤ |wPV i t| * (U.nomPV t + U.devPV t) :=
            mul_le_mul_of_nonneg_left hpv (abs_nonneg _)
  have hSupEq := sSup_decomposedBudgetedSet_bilinear_eq_max_binary hPL hPV kpl kpv wPL wPV
  have hLeSup : obj u ≤ sSup (obj '' decomposedBudgetedSet U (kpl : ℝ) (kpv : ℝ)) :=
    le_csSup hBddU ⟨u, hu, rfl⟩
  rw [hSupEq, hmGreatest.csSup_eq] at hLeSup
  exact ⟨cStar, hcStar, hLeSup⟩

private lemma aroDualObj_split_unc [Fintype B] [Fintype L] [Fintype R]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B) (w : B → Fin T → ℝ)
    (u : UncertaintyPoint B T) (μ : AroDualVars B L T R) :
    aroDualObj G x w u μ =
      (∑ i : B, ∑ t : Fin T, ((-μ.a i t) * u.pl i t + (x.gammaPv i * μ.iDual i t) * u.pv t)) +
        aroDualObj G x w ⟨0, 0⟩ μ := by
  rw [aroDualObj_apply, aroDualObj_apply]
  dsimp only
  have hSum : ∀ i : B,
      (∑ t : Fin T, (-u.pl i t * μ.a i t - G.loadQ i t * μ.b i t + G.genPmax i * μ.f i t +
          G.genQmin i * μ.gMin i t + G.genQmax i * μ.gMax i t +
          G.voltMin i * μ.hMin i t + G.voltMax i * μ.hMax i t +
          u.pv t * x.gammaPv i * μ.iDual i t + G.socMin * x.gammaBat i * μ.kMin i t +
          G.socMax * x.gammaBat i * μ.kMax i t + G.maxBatPower * w i t * μ.lDual i t +
          (G.maxBatPower * (1 - w i t) - G.maxBatPower * (1 - x.nuBat i)) * μ.mDual i t +
          G.angleMin i * μ.nMin i t + G.angleMax i * μ.nMax i t)) =
      (∑ t : Fin T, ((-μ.a i t) * u.pl i t + (x.gammaPv i * μ.iDual i t) * u.pv t)) +
      (∑ t : Fin T, (-(0 : B → Fin T → ℝ) i t * μ.a i t - G.loadQ i t * μ.b i t +
          G.genPmax i * μ.f i t + G.genQmin i * μ.gMin i t + G.genQmax i * μ.gMax i t +
          G.voltMin i * μ.hMin i t + G.voltMax i * μ.hMax i t +
          (0 : Fin T → ℝ) t * x.gammaPv i * μ.iDual i t +
          G.socMin * x.gammaBat i * μ.kMin i t + G.socMax * x.gammaBat i * μ.kMax i t +
          G.maxBatPower * w i t * μ.lDual i t +
          (G.maxBatPower * (1 - w i t) - G.maxBatPower * (1 - x.nuBat i)) * μ.mDual i t +
          G.angleMin i * μ.nMin i t + G.angleMax i * μ.nMax i t)) :=
    fun i ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by simp only [Pi.zero_apply]; ring
  simp_rw [hSum, Finset.sum_add_distrib]
  ring

/-- Equivalence between maximizing the Big-$M$ linearized ARO dual subproblem (`(15)`--`(16)`) and
jointly maximizing `aroDualObj` over `decomposedBudgetedSet` and `M`-bounded feasible duals. -/
theorem aroBigMDsp_eq_sSup_boundedDual [Fintype B] [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (U : ForecastDeviation B T)
    (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t)
    (kpl kpv : ℕ) (M : ℝ) (x : InvestmentPlan B) (w : B → Fin T → ℝ) :
    sSup ((aroBigMDspObj G U x w ·) '' {s | IsAroBigMDspFeasible G kpl kpv M s}) =
      sSup ((fun p : UncertaintyPoint B T × AroDualVars B L T R ↦
        aroDualObj G x w p.1 p.2) ''
          (decomposedBudgetedSet U (kpl : ℝ) (kpv : ℝ) ×ˢ
            {μ | AroDualFeasible G μ ∧ IsAroDualBoundedByM M μ})) := by
  refine sSup_eq_of_subset_and_dom ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    rw [Set.mem_ofPred_eq] at hs
    obtain ⟨hObj, hBdd⟩ := aroBigMDspObj_eq_aroDualObj G U kpl kpv M x w s hs
    rw [isAroBigMDspFeasible_iff] at hs
    exact ⟨(realizeBinaryUnc U s.choice, s.dual),
      ⟨realizeBinaryUnc_mem_decomposedBudgetedSet hPL hPV hs.2.1, hs.1, hBdd⟩, hObj.symm⟩
  · rintro _ ⟨⟨u, μ⟩, ⟨hu, hμ, hM⟩, rfl⟩
    dsimp only at hu hμ hM ⊢
    obtain ⟨c, hc, hle⟩ := exists_binaryUncChoice_ge hPL hPV kpl kpv
      (fun i t ↦ -μ.a i t) (fun i t ↦ x.gammaPv i * μ.iDual i t) hu
    have hc' := (isBudgetedBinaryChoice_iff).mp hc
    let s : AroBigMDspSol B L T R := {
      dual := μ
      choice := c
      aPlus := fun i t ↦ c.vPlus i t * μ.a i t
      aMinus := fun i t ↦ c.vMinus i t * μ.a i t
      iPlus := fun i t ↦ c.uPlus t * μ.iDual i t
      iMinus := fun i t ↦ c.uMinus t * μ.iDual i t }
    have hsFeas : IsAroBigMDspFeasible G kpl kpv M s := by
      rw [isAroBigMDspFeasible_iff]
      refine ⟨hμ, hc, fun i t ↦ ?_, fun i t ↦ ?_⟩
      · exact (isBigMLinearized_iff_eq_mul (hc'.2.2.1 i t) (hc'.2.2.2.1 i t) (hM.1 i t)).mpr
          ⟨rfl, rfl⟩
      · exact (isBigMLinearized_iff_eq_mul (hc'.1 t) (hc'.2.1 t) (hM.2 i t)).mpr ⟨rfl, rfl⟩
    refine ⟨aroBigMDspObj G U x w s, ⟨s, hsFeas, rfl⟩, ?_⟩
    rw [(aroBigMDspObj_eq_aroDualObj G U kpl kpv M x w s hsFeas).1]
    rw [aroDualObj_split_unc G x w u μ, aroDualObj_split_unc G x w (realizeBinaryUnc U c) μ]
    exact add_le_add_left hle _

/-- Exactness of the Big-$M$ linearized ARO dual subproblem: whenever `M` bounds a dual optimal
solution across `decomposedBudgetedSet`, `aroLpRecourse` equals the optimal value of `(15)`--`(16)`.
-/
theorem aroLpRecourse_eq_sSup_bigMDsp [Fintype B] [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (U : ForecastDeviation B T)
    (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t)
    (kpl kpv : ℕ) (M : ℝ) (x : InvestmentPlan B) (w : B → Fin T → ℝ)
    (hP : ∀ u ∈ decomposedBudgetedSet U (kpl : ℝ) (kpv : ℝ),
      ∃ y : DispatchSchedule B L T,
        IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x y ∧ y.w = w)
    (hCov : ∀ u ∈ decomposedBudgetedSet U (kpl : ℝ) (kpv : ℝ),
      ∃ μ : AroDualVars B L T R, AroDualFeasible G μ ∧ IsAroDualBoundedByM M μ ∧
        lpRecourse (G.withLoadsAndPv u.pl u.pv) x w ≤ aroDualObj G x w u μ) :
    aroLpRecourse G U (kpl : ℝ) (kpv : ℝ) x w =
      sSup ((aroBigMDspObj G U x w ·) '' {s | IsAroBigMDspFeasible G kpl kpv M s}) := by
  rw [aroLpRecourse_eq_sSup_dualObj G U (kpl : ℝ) (kpv : ℝ) x w hP,
    aroBigMDsp_eq_sSup_boundedDual G U hPL hPV kpl kpv M x w]
  refine (sSup_eq_of_subset_and_dom ?_ ?_).symm
  · rintro _ ⟨⟨u, μ⟩, ⟨hu, hμ, _⟩, rfl⟩
    exact ⟨(u, μ), ⟨hu, hμ⟩, rfl⟩
  · rintro _ ⟨⟨u, μ⟩, ⟨hu, hμ⟩, rfl⟩
    obtain ⟨μ', hμ', hM', hle⟩ := hCov u hu
    have hweak : aroDualObj G x w u μ ≤ lpRecourse (G.withLoadsAndPv u.pl u.pv) x w :=
      le_lpRecourse (hP u hu) fun y hy hyw ↦ aro_single_weak_duality G x w u y μ hy hyw hμ
    exact ⟨aroDualObj G x w u μ', ⟨(u, μ'), ⟨hu, hμ', hM'⟩, rfl⟩, hweak.trans hle⟩

end AroBigMDsp

/-! ### 2. Big-M Linearized Dual Subproblem for ARSO -/

section ArsoBigMDsp

variable {B L : Type*} {T : ℕ} {R S : Type*}

/-- Uniform Big-$M$ magnitude bound on the load-coupled scenario multipliers `(μ s).a` in ARSO. -/
def IsArsoDualBoundedByM (M : ℝ) (μ : S → AroDualVars B L T R) : Prop :=
  ∀ s i t, |(μ s).a i t| ≤ M

theorem isArsoDualBoundedByM_def (M : ℝ) (μ : S → AroDualVars B L T R) :
    IsArsoDualBoundedByM M μ = ∀ s i t, |(μ s).a i t| ≤ M := rfl

@[simp, grind =]
theorem isArsoDualBoundedByM_iff (M : ℝ) (μ : S → AroDualVars B L T R) :
    IsArsoDualBoundedByM M μ ↔ ∀ s i t, |(μ s).a i t| ≤ M := Iff.rfl

/-- Decision variables for the Big-$M$ linearized ARSO dual subproblem (Eq. `(18)` and Appendix C):
scenario-indexed dual multipliers `dual`, binary load-deviation indicators `vPlus`/`vMinus`, and
scenario-indexed linearization auxiliaries `aPlus`/`aMinus` (no PV uncertainty linearization). -/
@[ext]
structure ArsoBigMDspSol (B L : Type*) (T : ℕ) (R S : Type*) where
  /-- Scenario-indexed operational dual multipliers. -/
  dual : S → AroDualVars B L T R
  /-- Binary upward active-load deviation indicators across buses and time slots. -/
  vPlus : B → Fin T → ℝ
  /-- Binary downward active-load deviation indicators across buses and time slots. -/
  vMinus : B → Fin T → ℝ
  /-- Scenario-indexed auxiliary variables linearizing `vPlus * (dual s).a`. -/
  aPlus : S → B → Fin T → ℝ
  /-- Scenario-indexed auxiliary variables linearizing `vMinus * (dual s).a`. -/
  aMinus : S → B → Fin T → ℝ

/-- Feasibility predicate for the Big-$M$ linearized ARSO dual subproblem under integer load budget
`kpl` and linearization constant `M`. -/
def IsArsoBigMDspFeasible [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (kpl : ℕ) (M : ℝ)
    (sol : ArsoBigMDspSol B L T R S) : Prop :=
  ArsoDualFeasible G sc sol.dual ∧
  (∀ i t, Optimization.IsBinary (sol.vPlus i t)) ∧
  (∀ i t, Optimization.IsBinary (sol.vMinus i t)) ∧
  (∀ i t, sol.vPlus i t + sol.vMinus i t ≤ 1) ∧
  (∀ i, ∑ t : Fin T, (sol.vPlus i t + sol.vMinus i t) ≤ (kpl : ℝ)) ∧
  (∀ s i t, IsBigMLinearized M (sol.vPlus i t) (sol.vMinus i t)
    ((sol.dual s).a i t) (sol.aPlus s i t) (sol.aMinus s i t))

theorem isArsoBigMDspFeasible_def [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (kpl : ℕ) (M : ℝ)
    (sol : ArsoBigMDspSol B L T R S) :
    IsArsoBigMDspFeasible G sc kpl M sol =
      (ArsoDualFeasible G sc sol.dual ∧
       (∀ i t, Optimization.IsBinary (sol.vPlus i t)) ∧
       (∀ i t, Optimization.IsBinary (sol.vMinus i t)) ∧
       (∀ i t, sol.vPlus i t + sol.vMinus i t ≤ 1) ∧
       (∀ i, ∑ t : Fin T, (sol.vPlus i t + sol.vMinus i t) ≤ (kpl : ℝ)) ∧
       (∀ s i t, IsBigMLinearized M (sol.vPlus i t) (sol.vMinus i t)
         ((sol.dual s).a i t) (sol.aPlus s i t) (sol.aMinus s i t))) := rfl

@[simp, grind =]
theorem isArsoBigMDspFeasible_iff [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (kpl : ℕ) (M : ℝ)
    (sol : ArsoBigMDspSol B L T R S) :
    IsArsoBigMDspFeasible G sc kpl M sol ↔
      ArsoDualFeasible G sc sol.dual ∧
      (∀ i t, Optimization.IsBinary (sol.vPlus i t)) ∧
      (∀ i t, Optimization.IsBinary (sol.vMinus i t)) ∧
      (∀ i t, sol.vPlus i t + sol.vMinus i t ≤ 1) ∧
      (∀ i, ∑ t : Fin T, (sol.vPlus i t + sol.vMinus i t) ≤ (kpl : ℝ)) ∧
      (∀ s i t, IsBigMLinearized M (sol.vPlus i t) (sol.vMinus i t)
        ((sol.dual s).a i t) (sol.aPlus s i t) (sol.aMinus s i t)) := Iff.rfl

/-- Linearized objective function of the Big-$M$ ARSO dual subproblem (Eq. `(18)` and Appendix C),
parameterized by scenario-indexed battery mode indicators `w : S → B → Fin T → ℝ`
(`\widehat{w}_{i,t,s}`) and including phase-angle bound duals `nMin`/`nMax`. -/
def arsoBigMDspObj [Fintype B] [Fintype L] [Fintype R] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (U : ForecastDeviation B T)
    (x : InvestmentPlan B) (w : S → B → Fin T → ℝ) (sol : ArsoBigMDspSol B L T R S) : ℝ :=
  ∑ s : S,
    ((∑ i : B, ∑ t : Fin T,
      (-(U.nomPL i t * (sol.dual s).a i t + U.devPL i t * (sol.aPlus s i t - sol.aMinus s i t)) -
        sc.loadQ s i t * (sol.dual s).b i t + G.genPmax i * (sol.dual s).f i t +
        G.genQmin i * (sol.dual s).gMin i t + G.genQmax i * (sol.dual s).gMax i t +
        G.voltMin i * (sol.dual s).hMin i t + G.voltMax i * (sol.dual s).hMax i t +
        sc.pvAvail s t * x.gammaPv i * (sol.dual s).iDual i t +
        G.socMin * x.gammaBat i * (sol.dual s).kMin i t +
        G.socMax * x.gammaBat i * (sol.dual s).kMax i t +
        G.maxBatPower * w s i t * (sol.dual s).lDual i t +
        (G.maxBatPower * (1 - w s i t) - G.maxBatPower * (1 - x.nuBat i)) *
          (sol.dual s).mDual i t +
        G.angleMin i * (sol.dual s).nMin i t + G.angleMax i * (sol.dual s).nMax i t)) -
     (∑ l : L, ∑ t : Fin T, ∑ r : R, G.lineSmax l * G.thermC r * (sol.dual s).e l t r) +
     (if ht : 0 < T then ∑ i : B, G.socInit * x.gammaBat i * (sol.dual s).j i ⟨0, ht⟩ else 0))

theorem arsoBigMDspObj_def [Fintype B] [Fintype L] [Fintype R] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (U : ForecastDeviation B T)
    (x : InvestmentPlan B) (w : S → B → Fin T → ℝ) (sol : ArsoBigMDspSol B L T R S) :
    arsoBigMDspObj G sc U x w sol =
      ∑ s : S,
        ((∑ i : B, ∑ t : Fin T,
          (-(U.nomPL i t * (sol.dual s).a i t +
              U.devPL i t * (sol.aPlus s i t - sol.aMinus s i t)) -
            sc.loadQ s i t * (sol.dual s).b i t + G.genPmax i * (sol.dual s).f i t +
            G.genQmin i * (sol.dual s).gMin i t + G.genQmax i * (sol.dual s).gMax i t +
            G.voltMin i * (sol.dual s).hMin i t + G.voltMax i * (sol.dual s).hMax i t +
            sc.pvAvail s t * x.gammaPv i * (sol.dual s).iDual i t +
            G.socMin * x.gammaBat i * (sol.dual s).kMin i t +
            G.socMax * x.gammaBat i * (sol.dual s).kMax i t +
            G.maxBatPower * w s i t * (sol.dual s).lDual i t +
            (G.maxBatPower * (1 - w s i t) - G.maxBatPower * (1 - x.nuBat i)) *
              (sol.dual s).mDual i t +
            G.angleMin i * (sol.dual s).nMin i t + G.angleMax i * (sol.dual s).nMax i t)) -
         (∑ l : L, ∑ t : Fin T, ∑ r : R, G.lineSmax l * G.thermC r * (sol.dual s).e l t r) +
         (if ht : 0 < T then ∑ i : B, G.socInit * x.gammaBat i * (sol.dual s).j i ⟨0, ht⟩
          else 0)) := rfl

@[simp, grind =]
theorem arsoBigMDspObj_apply [Fintype B] [Fintype L] [Fintype R] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T) (U : ForecastDeviation B T)
    (x : InvestmentPlan B) (w : S → B → Fin T → ℝ) (sol : ArsoBigMDspSol B L T R S) :
    arsoBigMDspObj G sc U x w sol =
      ∑ s : S,
        ((∑ i : B, ∑ t : Fin T,
          (-(U.nomPL i t * (sol.dual s).a i t +
              U.devPL i t * (sol.aPlus s i t - sol.aMinus s i t)) -
            sc.loadQ s i t * (sol.dual s).b i t + G.genPmax i * (sol.dual s).f i t +
            G.genQmin i * (sol.dual s).gMin i t + G.genQmax i * (sol.dual s).gMax i t +
            G.voltMin i * (sol.dual s).hMin i t + G.voltMax i * (sol.dual s).hMax i t +
            sc.pvAvail s t * x.gammaPv i * (sol.dual s).iDual i t +
            G.socMin * x.gammaBat i * (sol.dual s).kMin i t +
            G.socMax * x.gammaBat i * (sol.dual s).kMax i t +
            G.maxBatPower * w s i t * (sol.dual s).lDual i t +
            (G.maxBatPower * (1 - w s i t) - G.maxBatPower * (1 - x.nuBat i)) *
              (sol.dual s).mDual i t +
            G.angleMin i * (sol.dual s).nMin i t + G.angleMax i * (sol.dual s).nMax i t)) -
         (∑ l : L, ∑ t : Fin T, ∑ r : R, G.lineSmax l * G.thermC r * (sol.dual s).e l t r) +
         (if ht : 0 < T then ∑ i : B, G.socInit * x.gammaBat i * (sol.dual s).j i ⟨0, ht⟩
          else 0)) := rfl

/-- Realized active load profile `pl` extracted from binary indicators `(sol.vPlus, sol.vMinus)`. -/
def realizeArsoBinaryLoad {B L : Type*} {T : ℕ} {R S : Type*} (U : ForecastDeviation B T)
    (sol : ArsoBigMDspSol B L T R S) (i : B) (t : Fin T) : ℝ :=
  U.nomPL i t + U.devPL i t * sol.vPlus i t - U.devPL i t * sol.vMinus i t

theorem realizeArsoBinaryLoad_def {B L : Type*} {T : ℕ} {R S : Type*}
    (U : ForecastDeviation B T) (sol : ArsoBigMDspSol B L T R S) :
    realizeArsoBinaryLoad U sol =
      fun i t ↦ U.nomPL i t + U.devPL i t * sol.vPlus i t - U.devPL i t * sol.vMinus i t := rfl

@[simp, grind =]
theorem realizeArsoBinaryLoad_apply {B L : Type*} {T : ℕ} {R S : Type*}
    (U : ForecastDeviation B T) (sol : ArsoBigMDspSol B L T R S) (i : B) (t : Fin T) :
    realizeArsoBinaryLoad U sol i t =
      U.nomPL i t + U.devPL i t * sol.vPlus i t - U.devPL i t * sol.vMinus i t := rfl

/-- On every Big-$M$ feasible ARSO dual solution `sol`, `arsoBigMDspObj` equals `arsoDualObj` at
the realized binary active load `realizeArsoBinaryLoad U sol` and dual vector `sol.dual`. -/
theorem arsoBigMDspObj_eq_arsoDualObj [Fintype B] [Fintype L] [Fintype R] [Fintype S]
    [DecidableEq B] (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
    (U : ForecastDeviation B T) (kpl : ℕ) (M : ℝ) (x : InvestmentPlan B)
    (w : S → B → Fin T → ℝ) (sol : ArsoBigMDspSol B L T R S)
    (hsol : IsArsoBigMDspFeasible G sc kpl M sol) :
    arsoBigMDspObj G sc U x w sol =
      arsoDualObj G sc x w (realizeArsoBinaryLoad U sol) sol.dual ∧
    IsArsoDualBoundedByM M sol.dual := by
  rw [isArsoBigMDspFeasible_iff] at hsol
  rcases hsol with ⟨_, hvP, hvM, _, _, hlin⟩
  have hA : ∀ s i t, |(sol.dual s).a i t| ≤ M ∧
      sol.aPlus s i t = sol.vPlus i t * (sol.dual s).a i t ∧
      sol.aMinus s i t = sol.vMinus i t * (sol.dual s).a i t := fun s i t ↦
    isBigMLinearized_abs_dual_le (hvP i t) (hvM i t) (hlin s i t)
  refine ⟨?_, fun s i t ↦ (hA s i t).1⟩
  rw [arsoBigMDspObj_apply, arsoDualObj_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [aroDualObj_apply]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [DistributionGrid.withLoadAndScenarioPv_loadQ,
    DistributionGrid.withLoadAndScenarioPv_genPmax,
    DistributionGrid.withLoadAndScenarioPv_genQmin,
    DistributionGrid.withLoadAndScenarioPv_genQmax,
    DistributionGrid.withLoadAndScenarioPv_voltMin,
    DistributionGrid.withLoadAndScenarioPv_voltMax,
    DistributionGrid.withLoadAndScenarioPv_angleMin,
    DistributionGrid.withLoadAndScenarioPv_angleMax,
    DistributionGrid.withLoadAndScenarioPv_socMin,
    DistributionGrid.withLoadAndScenarioPv_socMax,
    DistributionGrid.withLoadAndScenarioPv_maxBatPower]
  have hload := bigM_bilinear_load_eq_of_isBigMLinearized U ⟨0, 0, sol.vPlus, sol.vMinus⟩ i t
    (hvP i t) (hvM i t) (hA s i t).1 (hlin s i t)
  simp only [realizeBinaryUnc_pl] at hload
  rw [← hload, realizeArsoBinaryLoad_apply]
  ring

private lemma arsoDualObj_split_load [Fintype B] [Fintype L] [Fintype R] [Fintype S]
    (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
    (x : InvestmentPlan B) (w : S → B → Fin T → ℝ) (pl : B → Fin T → ℝ)
    (μ : S → AroDualVars B L T R) :
    arsoDualObj G sc x w pl μ =
      (∑ i : B, ∑ t : Fin T, (-(∑ s : S, (μ s).a i t)) * pl i t) +
        arsoDualObj G sc x w 0 μ := by
  rw [arsoDualObj_apply, arsoDualObj_apply]
  have hS : ∀ s : S,
      aroDualObj (G.withLoadAndScenarioPv pl sc s) x (w s) ⟨pl, sc.pvAvail s⟩ (μ s) =
      (∑ i : B, ∑ t : Fin T, (-(μ s).a i t) * pl i t) +
        aroDualObj (G.withLoadAndScenarioPv 0 sc s) x (w s) ⟨0, sc.pvAvail s⟩ (μ s) := fun s ↦ by
    rw [aroDualObj_apply, aroDualObj_apply]
    simp only [DistributionGrid.withLoadAndScenarioPv_loadQ,
      DistributionGrid.withLoadAndScenarioPv_genPmax,
      DistributionGrid.withLoadAndScenarioPv_genQmin,
      DistributionGrid.withLoadAndScenarioPv_genQmax,
      DistributionGrid.withLoadAndScenarioPv_voltMin,
      DistributionGrid.withLoadAndScenarioPv_voltMax,
      DistributionGrid.withLoadAndScenarioPv_angleMin,
      DistributionGrid.withLoadAndScenarioPv_angleMax,
      DistributionGrid.withLoadAndScenarioPv_socMin,
      DistributionGrid.withLoadAndScenarioPv_socMax,
      DistributionGrid.withLoadAndScenarioPv_maxBatPower,
      DistributionGrid.withLoadAndScenarioPv_lineSmax,
      DistributionGrid.withLoadAndScenarioPv_thermC,
      DistributionGrid.withLoadAndScenarioPv_socInit,
      Pi.zero_apply, zero_mul, neg_zero, zero_sub]
    have hSum : ∀ i : B,
        (∑ t : Fin T, (-(μ s).a i t) * pl i t +
        ∑ t : Fin T,
          (-sc.loadQ s i t * (μ s).b i t + G.genPmax i * (μ s).f i t +
            G.genQmin i * (μ s).gMin i t + G.genQmax i * (μ s).gMax i t +
            G.voltMin i * (μ s).hMin i t + G.voltMax i * (μ s).hMax i t +
            sc.pvAvail s t * x.gammaPv i * (μ s).iDual i t +
            G.socMin * x.gammaBat i * (μ s).kMin i t +
            G.socMax * x.gammaBat i * (μ s).kMax i t +
            G.maxBatPower * w s i t * (μ s).lDual i t +
            (G.maxBatPower * (1 - w s i t) - G.maxBatPower * (1 - x.nuBat i)) *
              (μ s).mDual i t +
            G.angleMin i * (μ s).nMin i t + G.angleMax i * (μ s).nMax i t)) =
        ∑ t : Fin T,
          (-pl i t * (μ s).a i t - sc.loadQ s i t * (μ s).b i t + G.genPmax i * (μ s).f i t +
            G.genQmin i * (μ s).gMin i t + G.genQmax i * (μ s).gMax i t +
            G.voltMin i * (μ s).hMin i t + G.voltMax i * (μ s).hMax i t +
            sc.pvAvail s t * x.gammaPv i * (μ s).iDual i t +
            G.socMin * x.gammaBat i * (μ s).kMin i t +
            G.socMax * x.gammaBat i * (μ s).kMax i t +
            G.maxBatPower * w s i t * (μ s).lDual i t +
            (G.maxBatPower * (1 - w s i t) - G.maxBatPower * (1 - x.nuBat i)) *
              (μ s).mDual i t +
            G.angleMin i * (μ s).nMin i t + G.angleMax i * (μ s).nMax i t) := fun i ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    have hRhsEq :
        (∑ i' : B, ∑ t : Fin T,
          (-(sc.loadQ s i' t * (μ s).b i' t) + G.genPmax i' * (μ s).f i' t +
            G.genQmin i' * (μ s).gMin i' t + G.genQmax i' * (μ s).gMax i' t +
            G.voltMin i' * (μ s).hMin i' t + G.voltMax i' * (μ s).hMax i' t +
            sc.pvAvail s t * x.gammaPv i' * (μ s).iDual i' t +
            G.socMin * x.gammaBat i' * (μ s).kMin i' t +
            G.socMax * x.gammaBat i' * (μ s).kMax i' t +
            G.maxBatPower * w s i' t * (μ s).lDual i' t +
            (G.maxBatPower * (1 - w s i' t) - G.maxBatPower * (1 - x.nuBat i')) *
              (μ s).mDual i' t +
            G.angleMin i' * (μ s).nMin i' t + G.angleMax i' * (μ s).nMax i' t)) =
        ∑ i : B, ∑ t : Fin T,
          (-sc.loadQ s i t * (μ s).b i t + G.genPmax i * (μ s).f i t +
            G.genQmin i * (μ s).gMin i t + G.genQmax i * (μ s).gMax i t +
            G.voltMin i * (μ s).hMin i t + G.voltMax i * (μ s).hMax i t +
            sc.pvAvail s t * x.gammaPv i * (μ s).iDual i t +
            G.socMin * x.gammaBat i * (μ s).kMin i t +
            G.socMax * x.gammaBat i * (μ s).kMax i t +
            G.maxBatPower * w s i t * (μ s).lDual i t +
            (G.maxBatPower * (1 - w s i t) - G.maxBatPower * (1 - x.nuBat i)) *
              (μ s).mDual i t +
            G.angleMin i * (μ s).nMin i t + G.angleMax i * (μ s).nMax i t) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hRhsEq]
    simp_rw [← hSum, Finset.sum_add_distrib]
    ring
  simp_rw [hS, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]

/-- Equivalence between maximizing the Big-$M$ linearized ARSO dual subproblem (Eq. `(18)` and
Appendix C) and jointly maximizing `arsoDualObj` over `decomposedLoadSet` and `M`-bounded
feasible ARSO dual multipliers. -/
theorem arsoBigMDsp_eq_sSup_boundedDual [Fintype B] [Fintype L] [Fintype R] [Fintype S]
    [DecidableEq B] (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
    (U : ForecastDeviation B T)
    (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (kpl : ℕ) (M : ℝ) (x : InvestmentPlan B) (w : S → B → Fin T → ℝ) :
    sSup ((arsoBigMDspObj G sc U x w ·) '' {sol | IsArsoBigMDspFeasible G sc kpl M sol}) =
      sSup ((fun p : (B → Fin T → ℝ) × (S → AroDualVars B L T R) ↦
        arsoDualObj G sc x w p.1 p.2) ''
          (decomposedLoadSet U (kpl : ℝ) ×ˢ
            {μ | ArsoDualFeasible G sc μ ∧ IsArsoDualBoundedByM M μ})) := by
  let U' : ForecastDeviation B T := { U with nomPV := fun _ ↦ 1, devPV := fun _ ↦ 1 }
  have hPV' : ∀ t, 0 < U'.devPV t ∧ U'.devPV t ≤ U'.nomPV t := fun _ ↦ by norm_num
  have hPL' : ∀ i t, 0 < U'.devPL i t ∧ U'.devPL i t ≤ U'.nomPL i t := hPL
  refine sSup_eq_of_subset_and_dom ?_ ?_
  · rintro _ ⟨sol, hsol, rfl⟩
    rw [Set.mem_ofPred_eq] at hsol
    obtain ⟨hObj, hBdd⟩ := arsoBigMDspObj_eq_arsoDualObj G sc U kpl M x w sol hsol
    rw [isArsoBigMDspFeasible_iff] at hsol
    have hc : IsBudgetedBinaryChoice (kpl : ℝ) ((0 : ℕ) : ℝ) ⟨0, 0, sol.vPlus, sol.vMinus⟩ := by
      rw [isBudgetedBinaryChoice_iff]
      exact ⟨fun _ ↦ Optimization.isBinary_zero, fun _ ↦ Optimization.isBinary_zero,
        hsol.2.1, hsol.2.2.1, fun _ ↦ by norm_num, hsol.2.2.2.1, by simp, hsol.2.2.2.2.1⟩
    have hMem : realizeArsoBinaryLoad U sol ∈ decomposedLoadSet U (kpl : ℝ) := by
      have h := (mem_decomposedBudgetedSet_iff.mp
        (realizeBinaryUnc_mem_decomposedBudgetedSet hPL' hPV' hc)).1
      rw [mem_decomposedLoadSet_iff] at h ⊢
      simpa only [U', realizeBinaryUnc_pl, realizeArsoBinaryLoad_apply] using h
    exact ⟨(realizeArsoBinaryLoad U sol, sol.dual), ⟨hMem, hsol.1, hBdd⟩, hObj.symm⟩
  · rintro _ ⟨⟨pl, μ⟩, ⟨hpl, hμ, hM⟩, rfl⟩
    dsimp only at hpl hμ hM ⊢
    have hu'Mem : (⟨pl, U'.nomPV⟩ : UncertaintyPoint B T) ∈
        decomposedBudgetedSet U' (kpl : ℝ) ((0 : ℕ) : ℝ) := by
      rw [mem_decomposedBudgetedSet_iff]
      refine ⟨?_, ?_⟩
      · rw [mem_decomposedLoadSet_iff] at hpl ⊢
        exact hpl
      · rw [mem_decomposedPvSet_iff]
        exact ⟨fun _ ↦ zero_le_one, fun _ ↦ by simp [U'], by simp [U']⟩
    obtain ⟨c, hc, hle⟩ := exists_binaryUncChoice_ge hPL' hPV' kpl 0
      (fun i t ↦ -(∑ s : S, (μ s).a i t)) (fun _ _ ↦ 0) hu'Mem
    have hc' := (isBudgetedBinaryChoice_iff).mp hc
    let sol : ArsoBigMDspSol B L T R S := {
      dual := μ
      vPlus := c.vPlus
      vMinus := c.vMinus
      aPlus := fun s i t ↦ c.vPlus i t * (μ s).a i t
      aMinus := fun s i t ↦ c.vMinus i t * (μ s).a i t }
    have hsolFeas : IsArsoBigMDspFeasible G sc kpl M sol := by
      rw [isArsoBigMDspFeasible_iff]
      refine ⟨hμ, hc'.2.2.1, hc'.2.2.2.1, hc'.2.2.2.2.2.1, hc'.2.2.2.2.2.2.2, fun s i t ↦ ?_⟩
      exact (isBigMLinearized_iff_eq_mul (hc'.2.2.1 i t) (hc'.2.2.2.1 i t) (hM s i t)).mpr
        ⟨rfl, rfl⟩
    refine ⟨arsoBigMDspObj G sc U x w sol, ⟨sol, hsolFeas, rfl⟩, ?_⟩
    rw [(arsoBigMDspObj_eq_arsoDualObj G sc U kpl M x w sol hsolFeas).1]
    rw [arsoDualObj_split_load G sc x w pl μ,
      arsoDualObj_split_load G sc x w (realizeArsoBinaryLoad U sol) μ]
    refine add_le_add_left ?_ _
    simpa only [zero_mul, add_zero, realizeBinaryUnc_pl, realizeArsoBinaryLoad_apply, U'] using hle

/-- Exactness of the Big-$M$ linearized ARSO dual subproblem: whenever `M` bounds a scenario-dual
optimizer across `decomposedLoadSet`, `arsoLpRecourse` equals the optimal value of Eq. `(18)` /
Appendix C. -/
theorem arsoLpRecourse_eq_sSup_bigMDsp [Fintype B] [Fintype L] [Fintype R] [Fintype S]
    [DecidableEq B] (G : DistributionGrid B L T R) (sc : ScenarioEnsemble B S T)
    (U : ForecastDeviation B T)
    (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (kpl : ℕ) (M : ℝ) (x : InvestmentPlan B) (w : S → B → Fin T → ℝ)
    (hProb : ∀ s : S, 0 ≤ sc.prob s)
    (hP : ∀ pl ∈ decomposedLoadSet U (kpl : ℝ), ∀ s : S,
      ∃ y : DispatchSchedule B L T,
        IsContinuousDispatchFeasible (G.withLoadAndScenarioPv pl sc s) x y ∧ y.w = w s)
    (hCov : ∀ pl ∈ decomposedLoadSet U (kpl : ℝ),
      ∃ μ : S → AroDualVars B L T R, ArsoDualFeasible G sc μ ∧ IsArsoDualBoundedByM M μ ∧
        (∑ s : S, sc.prob s * lpRecourse (G.withLoadAndScenarioPv pl sc s) x (w s)) ≤
          arsoDualObj G sc x w pl μ) :
    arsoLpRecourse G sc U (kpl : ℝ) x w =
      sSup ((arsoBigMDspObj G sc U x w ·) '' {sol | IsArsoBigMDspFeasible G sc kpl M sol}) := by
  rw [arsoLpRecourse_eq_sSup_dualObj G sc U (kpl : ℝ) x w hProb hP,
    arsoBigMDsp_eq_sSup_boundedDual G sc U hPL kpl M x w]
  refine (sSup_eq_of_subset_and_dom ?_ ?_).symm
  · rintro _ ⟨⟨pl, μ⟩, ⟨hpl, hμ, _⟩, rfl⟩
    exact ⟨(pl, μ), ⟨hpl, hμ⟩, rfl⟩
  · rintro _ ⟨⟨pl, μ⟩, ⟨hpl, hμ⟩, rfl⟩
    obtain ⟨μ', hμ', hM', hle⟩ := hCov pl hpl
    have hweak : arsoDualObj G sc x w pl μ ≤
        ∑ s : S, sc.prob s * lpRecourse (G.withLoadAndScenarioPv pl sc s) x (w s) := by
      rw [arsoDualObj_apply]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rcases (hProb s).eq_or_lt with hp0 | hpPos
      · obtain ⟨y, hy, hyw⟩ := hP pl hpl s
        have hw := arso_scenario_weak_duality G sc s x (w s) pl y (μ s) hy hyw (hμ s)
        rw [← hp0, zero_mul] at hw ⊢; exact hw
      · rw [← div_le_iff₀' hpPos]
        refine le_lpRecourse (hP pl hpl s) fun y hy hyw ↦ ?_
        rw [div_le_iff₀' hpPos]
        exact arso_scenario_weak_duality G sc s x (w s) pl y (μ s) hy hyw (hμ s)
    exact ⟨arsoDualObj G sc x w pl μ', ⟨(pl, μ'), ⟨hpl, hμ', hM'⟩, rfl⟩, hweak.trans hle⟩

end ArsoBigMDsp

/-! ### 3. Section 5.2 Big-M Bound and Appendix B Literal Discrepancy Witnesses -/

section BigMAndAppendixBErrata

variable {B L : Type*} {T : ℕ} {R : Type*}

/-- Literal Appendix B ARO dual objective, which omits the dual
multiplier `s.dual.iDual i t` on `U.nomPV t` and omits `-G.maxBatPower * (1 - x.nuBat i)` in the
`s.dual.mDual i t` coefficient (while retaining phase-angle bound dual terms `nMin`, `nMax`). -/
def literalAppendixBAroDualObj [Fintype B] [Fintype L] [Fintype R]
    (G : DistributionGrid B L T R) (U : ForecastDeviation B T) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (s : AroBigMDspSol B L T R) : ℝ :=
  (∑ i : B, ∑ t : Fin T,
    (-(U.nomPL i t * s.dual.a i t + U.devPL i t * (s.aPlus i t - s.aMinus i t)) -
      G.loadQ i t * s.dual.b i t + G.genPmax i * s.dual.f i t +
      G.genQmin i * s.dual.gMin i t + G.genQmax i * s.dual.gMax i t +
      G.voltMin i * s.dual.hMin i t + G.voltMax i * s.dual.hMax i t +
      (U.nomPV t + U.devPV t * (s.iPlus i t - s.iMinus i t)) * x.gammaPv i +
      G.socMin * x.gammaBat i * s.dual.kMin i t + G.socMax * x.gammaBat i * s.dual.kMax i t +
      G.maxBatPower * w i t * s.dual.lDual i t +
      G.maxBatPower * (1 - w i t) * s.dual.mDual i t +
      G.angleMin i * s.dual.nMin i t + G.angleMax i * s.dual.nMax i t)) -
  (∑ l : L, ∑ t : Fin T, ∑ r : R, G.lineSmax l * G.thermC r * s.dual.e l t r) +
  (if ht : 0 < T then ∑ i : B, G.socInit * x.gammaBat i * s.dual.j i ⟨0, ht⟩ else 0)

theorem literalAppendixBAroDualObj_def [Fintype B] [Fintype L] [Fintype R]
    (G : DistributionGrid B L T R) (U : ForecastDeviation B T) (x : InvestmentPlan B)
    (w : B → Fin T → ℝ) (s : AroBigMDspSol B L T R) :
    literalAppendixBAroDualObj G U x w s =
      (∑ i : B, ∑ t : Fin T,
        (-(U.nomPL i t * s.dual.a i t + U.devPL i t * (s.aPlus i t - s.aMinus i t)) -
          G.loadQ i t * s.dual.b i t + G.genPmax i * s.dual.f i t +
          G.genQmin i * s.dual.gMin i t + G.genQmax i * s.dual.gMax i t +
          G.voltMin i * s.dual.hMin i t + G.voltMax i * s.dual.hMax i t +
          (U.nomPV t + U.devPV t * (s.iPlus i t - s.iMinus i t)) * x.gammaPv i +
          G.socMin * x.gammaBat i * s.dual.kMin i t +
          G.socMax * x.gammaBat i * s.dual.kMax i t +
          G.maxBatPower * w i t * s.dual.lDual i t +
          G.maxBatPower * (1 - w i t) * s.dual.mDual i t +
          G.angleMin i * s.dual.nMin i t + G.angleMax i * s.dual.nMax i t)) -
      (∑ l : L, ∑ t : Fin T, ∑ r : R, G.lineSmax l * G.thermC r * s.dual.e l t r) +
      (if ht : 0 < T then ∑ i : B, G.socInit * x.gammaBat i * s.dual.j i ⟨0, ht⟩ else 0) :=
  rfl

/-- Literal Appendix B dual feasibility constraints, keeping the
nonnegativity/nonpositivity bounds (including `nMin ≥ 0`, `nMax ≤ 0`) while literally reproducing
the `≤ 0` voltage-balance sign reversal (`fromBus` minus `toBus`) and reversed angle-balance
incidence signs (`toBus` minus `fromBus`). -/
def LiteralAppendixBAroDualFeasible [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (μ : AroDualVars B L T R) : Prop :=
  (∀ l t r, μ.e l t r ≤ 0) ∧ (∀ i t, μ.f i t ≤ 0) ∧
  (∀ i t, 0 ≤ μ.gMin i t) ∧ (∀ i t, μ.gMax i t ≤ 0) ∧
  (∀ i t, 0 ≤ μ.hMin i t) ∧ (∀ i t, μ.hMax i t ≤ 0) ∧
  (∀ i t, μ.iDual i t ≤ 0) ∧ (∀ i t, 0 ≤ μ.kMin i t) ∧
  (∀ i t, μ.kMax i t ≤ 0) ∧ (∀ i t, μ.lDual i t ≤ 0) ∧
  (∀ i t, μ.mDual i t ≤ 0) ∧ (∀ i t, 0 ≤ μ.nMin i t) ∧
  (∀ i t, μ.nMax i t ≤ 0) ∧
  (∀ i t, -μ.a i t + μ.f i t ≤ G.gridPrice i t) ∧
  (∀ i t, -μ.a i t + μ.iDual i t ≤ G.pvOpCost) ∧
  (∀ i t, (G.deltaT / G.effDs) * μ.j i t - μ.a i t + μ.mDual i t ≤ G.batOpCost) ∧
  (∀ i t, μ.a i t - (G.effCh * G.deltaT) * μ.j i t + μ.lDual i t ≤ 0) ∧
  (∀ i (t : Fin T), μ.j i t -
    (if h : t.val + 1 < T then μ.j i ⟨t.val + 1, h⟩ else 0) + μ.kMin i t + μ.kMax i t ≤ 0) ∧
  (∀ i t, -μ.b i t + μ.gMin i t + μ.gMax i t = 0) ∧
  (∀ i t, μ.hMin i t + μ.hMax i t +
    (∑ l : L with G.fromBus l = i, μ.c l t) - (∑ l : L with G.toBus l = i, μ.c l t) ≤ 0) ∧
  (∀ i t, μ.nMin i t + μ.nMax i t +
    (∑ l : L with G.toBus l = i, μ.d l t) - (∑ l : L with G.fromBus l = i, μ.d l t) = 0) ∧
  (∀ l t, μ.a (G.fromBus l) t - μ.a (G.toBus l) t +
    2 * G.lineRes l * μ.c l t - G.lineReact l * μ.d l t + ∑ r : R, G.thermA r * μ.e l t r = 0) ∧
  (∀ l t, μ.b (G.fromBus l) t - μ.b (G.toBus l) t +
    2 * G.lineReact l * μ.c l t + G.lineRes l * μ.d l t + ∑ r : R, G.thermB r * μ.e l t r = 0)

theorem literalAppendixBAroDualFeasible_def [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (μ : AroDualVars B L T R) :
    LiteralAppendixBAroDualFeasible G μ =
      ((∀ l t r, μ.e l t r ≤ 0) ∧ (∀ i t, μ.f i t ≤ 0) ∧
       (∀ i t, 0 ≤ μ.gMin i t) ∧ (∀ i t, μ.gMax i t ≤ 0) ∧
       (∀ i t, 0 ≤ μ.hMin i t) ∧ (∀ i t, μ.hMax i t ≤ 0) ∧
       (∀ i t, μ.iDual i t ≤ 0) ∧ (∀ i t, 0 ≤ μ.kMin i t) ∧
       (∀ i t, μ.kMax i t ≤ 0) ∧ (∀ i t, μ.lDual i t ≤ 0) ∧
       (∀ i t, μ.mDual i t ≤ 0) ∧ (∀ i t, 0 ≤ μ.nMin i t) ∧
       (∀ i t, μ.nMax i t ≤ 0) ∧
       (∀ i t, -μ.a i t + μ.f i t ≤ G.gridPrice i t) ∧
       (∀ i t, -μ.a i t + μ.iDual i t ≤ G.pvOpCost) ∧
       (∀ i t, (G.deltaT / G.effDs) * μ.j i t - μ.a i t + μ.mDual i t ≤ G.batOpCost) ∧
       (∀ i t, μ.a i t - (G.effCh * G.deltaT) * μ.j i t + μ.lDual i t ≤ 0) ∧
       (∀ i (t : Fin T), μ.j i t -
         (if h : t.val + 1 < T then μ.j i ⟨t.val + 1, h⟩ else 0) + μ.kMin i t + μ.kMax i t ≤ 0) ∧
       (∀ i t, -μ.b i t + μ.gMin i t + μ.gMax i t = 0) ∧
       (∀ i t, μ.hMin i t + μ.hMax i t +
         (∑ l : L with G.fromBus l = i, μ.c l t) - (∑ l : L with G.toBus l = i, μ.c l t) ≤ 0) ∧
       (∀ i t, μ.nMin i t + μ.nMax i t +
         (∑ l : L with G.toBus l = i, μ.d l t) - (∑ l : L with G.fromBus l = i, μ.d l t) = 0) ∧
       (∀ l t, μ.a (G.fromBus l) t - μ.a (G.toBus l) t +
         2 * G.lineRes l * μ.c l t - G.lineReact l * μ.d l t +
         ∑ r : R, G.thermA r * μ.e l t r = 0) ∧
       (∀ l t, μ.b (G.fromBus l) t - μ.b (G.toBus l) t +
         2 * G.lineReact l * μ.c l t + G.lineRes l * μ.d l t +
         ∑ r : R, G.thermB r * μ.e l t r = 0)) := rfl

/-- Counterexample showing Appendix B's omitted multiplier `iDual` on `nomPV` produces an invalid
dual objective `literalAppendixBAroDualObj = 5 > 0 = totalOpCost` on a feasible dispatch schedule
and differs strictly from `aroBigMDspObj`. -/
theorem exists_literalAppendixBAroDualObj_neq_aroBigMDspObj :
    ∃ (G : DistributionGrid (Fin 1) (Fin 0) 1 (Fin 1)) (U : ForecastDeviation (Fin 1) 1)
      (x : InvestmentPlan (Fin 1)) (w : Fin 1 → Fin 1 → ℝ)
      (s : AroBigMDspSol (Fin 1) (Fin 0) 1 (Fin 1))
      (y : DispatchSchedule (Fin 1) (Fin 0) 1),
      IsInvestmentFeasible G x ∧
      IsAroBigMDspFeasible G 0 0 1 s ∧
      IsContinuousDispatchFeasible (G.withLoadsAndPv U.nomPL U.nomPV) x y ∧ y.w = w ∧
      literalAppendixBAroDualObj G U x w s ≠ aroBigMDspObj G U x w s ∧
      totalOpCost (G.withLoadsAndPv U.nomPL U.nomPV) y < literalAppendixBAroDualObj G U x w s := by
  let G : DistributionGrid (Fin 1) (Fin 0) 1 (Fin 1) := {
    fromBus := Fin.elim0, toBus := Fin.elim0, lineRes := Fin.elim0, lineReact := Fin.elim0,
    thermA := ![0], thermB := ![0], thermC := ![0], lineSmax := Fin.elim0,
    loadP := ![![1]], loadQ := ![![0]], genPmax := ![10],
    genQmin := ![0], genQmax := ![0], voltMin := ![1], voltMax := ![1],
    angleMin := ![0], angleMax := ![0], pvAvail := ![1],
    socMin := 0, socMax := 0, socInit := 0, effCh := 1, effDs := 1,
    maxBatPower := 0, deltaT := 1, capMin := 0, capMax := 5,
    maxPvCount := 1, maxBatCount := 0, pvMargCost := ![0], pvInstCost := ![0],
    batMargCost := ![0], batInstCost := ![0], gridPrice := ![![10]],
    pvOpCost := 0, batOpCost := 0 }
  let U : ForecastDeviation (Fin 1) 1 := {
    nomPL := ![![1]], devPL := ![![1]], nomPV := ![1], devPV := ![1] }
  let x : InvestmentPlan (Fin 1) := {
    nuPv := ![1], nuBat := ![0], gammaPv := ![5], gammaBat := ![0] }
  let w : Fin 1 → Fin 1 → ℝ := ![![0]]
  let s : AroBigMDspSol (Fin 1) (Fin 0) 1 (Fin 1) := {
    dual := {
      a := 0, b := 0, c := 0, d := 0, e := 0, f := 0, gMin := 0, gMax := 0,
      hMin := 0, hMax := 0, iDual := 0, j := 0, kMin := 0, kMax := 0, lDual := 0, mDual := 0,
      nMin := 0, nMax := 0 }
    choice := ⟨0, 0, 0, 0⟩, aPlus := 0, aMinus := 0, iPlus := 0, iMinus := 0 }
  let y : DispatchSchedule (Fin 1) (Fin 0) 1 := {
    pg := ![![0]], pv := ![![1]], ch := 0, ds := 0, soc := 0, v := 1, angle := 0, w := w,
    qg := 0, lineP := Fin.elim0, lineQ := Fin.elim0 }
  have hx : IsInvestmentFeasible G x := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i; exact Optimization.isBinary_one
    · fin_cases i; exact Optimization.isBinary_zero
    · fin_cases i; simp [G, x]
    · simp [G, x]
    · fin_cases i; simp [G, x]
    · simp [G, x]
  have hs : IsAroBigMDspFeasible G 0 0 1 s := by
    rw [isAroBigMDspFeasible_iff]
    refine ⟨?_, ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
    · rw [aroDualFeasible_iff]
      refine ⟨fun _ _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
        fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
        fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
        fun _ _ ↦ le_rfl,
        fun _ _ ↦ by simp [G, s], fun _ _ ↦ by simp [G, s], fun _ _ ↦ by simp [G, s],
        fun _ _ ↦ by simp [s], fun _ _ ↦ by split_ifs <;> simp [s],
        fun _ _ ↦ by simp [s], fun _ _ ↦ by simp [s], fun _ _ ↦ by simp [s],
        fun _ _ ↦ by simp [s], fun _ _ ↦ by simp [s]⟩
    · rw [isBudgetedBinaryChoice_iff]
      exact ⟨fun _ ↦ Optimization.isBinary_zero, fun _ ↦ Optimization.isBinary_zero,
        fun _ _ ↦ Optimization.isBinary_zero, fun _ _ ↦ Optimization.isBinary_zero,
        fun _ ↦ by simp [s], fun _ _ ↦ by simp [s], by simp [s], fun _ ↦ by simp [s]⟩
    · exact (isBigMLinearized_iff_eq_mul Optimization.isBinary_zero Optimization.isBinary_zero
        (by simp [s])).mpr ⟨by simp [s], by simp [s]⟩
    · exact (isBigMLinearized_iff_eq_mul Optimization.isBinary_zero Optimization.isBinary_zero
        (by simp [s])).mpr ⟨by simp [s], by simp [s]⟩
  have hy : IsContinuousDispatchFeasible (G.withLoadsAndPv U.nomPL U.nomPV) x y := by
    rw [isContinuousDispatchFeasible_iff]
    refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, fun i t ↦ ?_,
      fun i t ↦ ?_, fun i _ ↦ ?_, fun i t ht ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_⟩
    · fin_cases i; fin_cases t
      simp [DistributionGrid.withLoadsAndPv_def, G, U, y, netActiveInj_apply]
    · fin_cases i; fin_cases t
      simp [DistributionGrid.withLoadsAndPv_def, G, y, netReactiveInj_apply]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, G, y]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, G, y]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, G, y]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, G, y]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, U, x, y]
    · fin_cases i; simp [DistributionGrid.withLoadsAndPv_def, G, x, y]
    · omega
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, G, x, y]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, G, y, w]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, G, x, y, w]
    · fin_cases i; fin_cases t; simp [y, w, x]
    · fin_cases i; fin_cases t; simp [y]
    · fin_cases i; fin_cases t; simp [y]
    · simp [y]
    · simp [y]
    · simp [y]
    · fin_cases i; fin_cases t; norm_num [y, w]
  have hLit : literalAppendixBAroDualObj G U x w s = 5 := by
    rw [literalAppendixBAroDualObj_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [G, U, x, w, s]
  have hTrue : aroBigMDspObj G U x w s = 0 := by
    rw [aroBigMDspObj_apply, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [G, U, x, w, s]
  have hCost : totalOpCost (G.withLoadsAndPv U.nomPL U.nomPV) y = 0 := by
    rw [totalOpCost_eq, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [slotOpCost_apply, G, y]
  exact ⟨G, U, x, w, s, y, hx, hs, hy, rfl, by linarith, by linarith⟩

/-- Counterexample showing Appendix B's sign-reversed `≤ 0` voltage dual balance
(`LiteralAppendixBAroDualFeasible`) admits multipliers with nonzero branch voltage dual `c = -5`
that violate `AroDualFeasible` and directly break weak/strong LP duality
(`totalOpCost = 0 < 1/2 = aroDualObj`) on a primal/investment-feasible 2-bus resistive network. -/
theorem exists_literalAppendixBAroDualFeasible_not_aroDualFeasible :
    ∃ (G : DistributionGrid (Fin 2) (Fin 1) 1 (Fin 1)) (x : InvestmentPlan (Fin 2))
      (w : Fin 2 → Fin 1 → ℝ) (y : DispatchSchedule (Fin 2) (Fin 1) 1)
      (μ : AroDualVars (Fin 2) (Fin 1) 1 (Fin 1)),
      IsInvestmentFeasible G x ∧
      IsContinuousDispatchFeasible G x y ∧ y.w = w ∧
      LiteralAppendixBAroDualFeasible G μ ∧ ¬ AroDualFeasible G μ ∧
      totalOpCost G y < aroDualObj G x w ⟨G.loadP, G.pvAvail⟩ μ := by
  let G : DistributionGrid (Fin 2) (Fin 1) 1 (Fin 1) := {
    fromBus := ![0], toBus := ![1], lineRes := ![1 / 10], lineReact := ![0],
    thermA := ![0], thermB := ![0], thermC := ![0], lineSmax := ![10],
    loadP := ![![0], ![1]], loadQ := ![![0], ![0]], genPmax := ![10, 0],
    genQmin := ![0, 0], genQmax := ![0, 0], voltMin := ![9 / 10, 4 / 5], voltMax := ![1, 1],
    angleMin := ![0, 0], angleMax := ![0, 0], pvAvail := ![0],
    socMin := 0, socMax := 0, socInit := 0, effCh := 1, effDs := 1,
    maxBatPower := 0, deltaT := 1, capMin := 0, capMax := 0,
    maxPvCount := 0, maxBatCount := 0, pvMargCost := ![0, 0], pvInstCost := ![0, 0],
    batMargCost := ![0, 0], batInstCost := ![0, 0], gridPrice := ![![0], ![0]],
    pvOpCost := 0, batOpCost := 0 }
  let x : InvestmentPlan (Fin 2) := { nuPv := 0, nuBat := 0, gammaPv := 0, gammaBat := 0 }
  let w : Fin 2 → Fin 1 → ℝ := 0
  let y : DispatchSchedule (Fin 2) (Fin 1) 1 := {
    pg := ![![1], ![0]], pv := 0, ch := 0, ds := 0, soc := 0, v := ![![1], ![4 / 5]],
    angle := 0, w := w, qg := 0, lineP := ![![1]], lineQ := ![![0]] }
  let μ : AroDualVars (Fin 2) (Fin 1) 1 (Fin 1) := {
    a := ![![0], ![-1]], b := 0, c := ![![-5]], d := 0, e := 0, f := ![![0], ![-1]],
    gMin := 0, gMax := 0, hMin := ![![5], ![0]], hMax := ![![0], ![-5]],
    iDual := ![![0], ![-1]], j := 0, kMin := 0, kMax := 0, lDual := 0,
    mDual := ![![0], ![-1]], nMin := 0, nMax := 0 }
  have hx : IsInvestmentFeasible G x := by
    refine ⟨fun _ ↦ Optimization.isBinary_zero, fun _ ↦ Optimization.isBinary_zero,
      fun i ↦ by fin_cases i <;> simp [G, x], by simp [G, x],
      fun i ↦ by fin_cases i <;> simp [G, x], by simp [G, x]⟩
  have hy : IsContinuousDispatchFeasible G x y := by
    rw [isContinuousDispatchFeasible_iff]
    refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun l t ↦ ?_, fun l t r ↦ ?_, fun l t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i _ ↦ ?_,
      fun i t ht ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_⟩
    · fin_cases i <;> fin_cases t <;> simp [G, y, netActiveInj_apply]
    · fin_cases i <;> fin_cases t <;> simp [G, y, netReactiveInj_apply]
    · fin_cases i <;> fin_cases t <;> simp [G, y]
    · fin_cases i <;> fin_cases t <;> simp [G, y]
    · fin_cases i <;> fin_cases t <;> simp [G, y] <;> norm_num
    · fin_cases l; fin_cases t; simp [G, y]; norm_num
    · fin_cases l; fin_cases t; fin_cases r; simp [G, y]
    · fin_cases l; fin_cases t; simp [G, y]
    · fin_cases i <;> fin_cases t <;> simp [G, y]
    · fin_cases i <;> fin_cases t <;> simp [G, x, y]
    · fin_cases i <;> simp [G, x, y]
    · omega
    · fin_cases i <;> fin_cases t <;> simp [G, x, y]
    · fin_cases i <;> fin_cases t <;> simp [G, w, y]
    · fin_cases i <;> fin_cases t <;> simp [G, x, w, y]
    · fin_cases i <;> fin_cases t <;> simp [x, w, y]
    all_goals (fin_cases i <;> fin_cases t <;> simp [w, y])
  have hLit : LiteralAppendixBAroDualFeasible G μ := by
    rw [literalAppendixBAroDualFeasible_def]
    refine ⟨fun _ _ _ ↦ le_rfl,
      fun i t ↦ by fin_cases i <;> fin_cases t <;> norm_num [μ],
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun i t ↦ by fin_cases i <;> fin_cases t <;> norm_num [μ],
      fun i t ↦ by fin_cases i <;> fin_cases t <;> norm_num [μ],
      fun i t ↦ by fin_cases i <;> fin_cases t <;> norm_num [μ],
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun i t ↦ by fin_cases i <;> fin_cases t <;> norm_num [μ],
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun i t ↦ by fin_cases i <;> fin_cases t <;> simp [G, μ],
      fun i t ↦ by fin_cases i <;> fin_cases t <;> simp [G, μ],
      fun i t ↦ by fin_cases i <;> fin_cases t <;> simp [G, μ],
      fun i t ↦ by fin_cases i <;> fin_cases t <;> simp [G, μ],
      fun _ _ ↦ by split_ifs <;> simp [μ],
      fun _ _ ↦ by simp [μ],
      fun i t ↦ by fin_cases i <;> fin_cases t <;> simp [G, μ],
      fun _ _ ↦ by simp [μ],
      fun l t ↦ by fin_cases l; fin_cases t; simp [G, μ]; norm_num,
      fun l t ↦ by fin_cases l; fin_cases t; simp [G, μ]⟩
  have hNotAro : ¬ AroDualFeasible G μ := by
    intro hFeas
    rw [aroDualFeasible_iff] at hFeas
    have hV := hFeas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 0
    simp [μ, G] at hV
  have hCost0 : totalOpCost G y = 0 := by
    rw [totalOpCost_eq, Fin.sum_univ_two]
    simp [slotOpCost_apply, G, y]
  have hDualPos : aroDualObj G x w ⟨G.loadP, G.pvAvail⟩ μ = 1 / 2 := by
    rw [aroDualObj_apply, Fin.sum_univ_two]
    simp [G, x, w, μ]
    norm_num
  exact ⟨G, x, w, y, μ, hx, hy, rfl, hLit, hNotAro, by linarith⟩

/-- Counterexample showing Section 5.2 Eq. `(17)`'s `primalBigMBound` (`M = 2`) strictly
underestimates `aroLpRecourse` (`sSup ≤ 4 < 200 ≤ aroLpRecourse`) when used in Big-$M$ dual
linearization `(16c)-(16j)`. -/
theorem exists_primalBigMBound_too_small :
    ∃ (G : DistributionGrid (Fin 1) (Fin 0) 1 (Fin 1)) (U : ForecastDeviation (Fin 1) 1)
      (x : InvestmentPlan (Fin 1)) (w : Fin 1 → Fin 1 → ℝ),
      (∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t) ∧
      (∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t) ∧
      IsInvestmentFeasible G x ∧
      (∀ u ∈ decomposedBudgetedSet U (1 : ℝ) (0 : ℝ),
        ∃ y : DispatchSchedule (Fin 1) (Fin 0) 1,
          IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x y ∧ y.w = w) ∧
      sSup ((aroBigMDspObj G U x w ·) ''
        {s | IsAroBigMDspFeasible G 1 0 (primalBigMBound U (by decide)) s}) <
        aroLpRecourse G U 1 0 x w := by
  let G : DistributionGrid (Fin 1) (Fin 0) 1 (Fin 1) := {
    fromBus := Fin.elim0, toBus := Fin.elim0, lineRes := Fin.elim0, lineReact := Fin.elim0,
    thermA := ![0], thermB := ![0], thermC := ![0], lineSmax := Fin.elim0,
    loadP := ![![1]], loadQ := ![![0]], genPmax := ![10],
    genQmin := ![0], genQmax := ![0], voltMin := ![1], voltMax := ![1],
    angleMin := ![0], angleMax := ![0], pvAvail := ![1],
    socMin := 0, socMax := 0, socInit := 0, effCh := 1, effDs := 1,
    maxBatPower := 0, deltaT := 1, capMin := 0, capMax := 0,
    maxPvCount := 0, maxBatCount := 0, pvMargCost := ![0], pvInstCost := ![0],
    batMargCost := ![0], batInstCost := ![0], gridPrice := ![![100]],
    pvOpCost := 0, batOpCost := 0 }
  let U : ForecastDeviation (Fin 1) 1 := {
    nomPL := ![![1]], devPL := ![![1]], nomPV := ![1], devPV := ![1] }
  let x : InvestmentPlan (Fin 1) := {
    nuPv := ![0], nuBat := ![0], gammaPv := ![0], gammaBat := ![0] }
  let w : Fin 1 → Fin 1 → ℝ := ![![0]]
  have hPL : ∀ (i : Fin 1) (t : Fin 1), 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t := by
    intro i t; fin_cases i; fin_cases t; simp [U]
  have hPV : ∀ t : Fin 1, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t := by
    intro t; fin_cases t; simp [U]
  have hx : IsInvestmentFeasible G x := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i; exact Optimization.isBinary_zero
    · fin_cases i; exact Optimization.isBinary_zero
    · fin_cases i; simp [G, x]
    · simp [G, x]
    · fin_cases i; simp [G, x]
    · simp [G, x]
  have hFeas : ∀ u ∈ decomposedBudgetedSet U (1 : ℝ) (0 : ℝ),
      ∃ y : DispatchSchedule (Fin 1) (Fin 0) 1,
        IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x y ∧ y.w = w := by
    intro u hu
    rw [mem_decomposedBudgetedSet_iff, mem_decomposedLoadSet_iff] at hu
    have hBox : u.pl 0 0 ≤ 2 := by
      have h := (abs_le.mp (hu.1.2.1 0 0)).2; simp only [U] at h; norm_num at h; linarith
    let y : DispatchSchedule (Fin 1) (Fin 0) 1 := {
      pg := u.pl, pv := 0, ch := 0, ds := 0, soc := 0, v := 1, angle := 0, w := w, qg := 0,
      lineP := Fin.elim0, lineQ := Fin.elim0 }
    refine ⟨y, ?_, rfl⟩
    rw [isContinuousDispatchFeasible_iff]
    refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, fun i t ↦ ?_,
      fun i t ↦ ?_, fun i _ ↦ ?_, fun i t ht ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ?_⟩
    · fin_cases i; fin_cases t; simp [y, netActiveInj_apply]
    · fin_cases i; fin_cases t
      simp [DistributionGrid.withLoadsAndPv_def, G, y, netReactiveInj_apply]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, G, y]; linarith
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, G, y]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, G, y]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, G, y]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, x, y]
    · fin_cases i; simp [DistributionGrid.withLoadsAndPv_def, G, x, y]
    · omega
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, G, x, y]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, G, y, w]
    · fin_cases i; fin_cases t; simp [DistributionGrid.withLoadsAndPv_def, G, x, y, w]
    · fin_cases i; fin_cases t; simp [y, w, x]
    · exact hu.1.1 i t
    · simp [y]
    · simp [y]
    · simp [y]
    · simp [y]
    · fin_cases i; fin_cases t; norm_num [y, w]
  have hM : primalBigMBound U (by decide) = 2 := by
    rw [primalBigMBound_def]; dsimp only
    have h1 : ((Finset.univ : Finset (Fin 1 × Fin 1)).sup' Finset.univ_nonempty
        fun p ↦ U.nomPL p.1 p.2 + U.devPL p.1 p.2) = 2 := by
      refine le_antisymm (Finset.sup'_le _ _ fun ⟨i, t⟩ _ ↦ by
        fin_cases i; fin_cases t; simp [U]; norm_num) ?_
      have hle := Finset.le_sup' (fun p : Fin 1 × Fin 1 ↦ U.nomPL p.1 p.2 + U.devPL p.1 p.2)
        (Finset.mem_univ ((0 : Fin 1), (0 : Fin 1)))
      have hval : U.nomPL 0 0 + U.devPL 0 0 = 2 := by simp [U]; norm_num
      linarith
    have h2 : ((Finset.univ : Finset (Fin 1)).sup' Finset.univ_nonempty
        fun t ↦ U.nomPV t + U.devPV t) = 2 := by
      refine le_antisymm (Finset.sup'_le _ _ fun t _ ↦ by fin_cases t; simp [U]; norm_num) ?_
      have hle := Finset.le_sup' (fun t : Fin 1 ↦ U.nomPV t + U.devPV t)
        (Finset.mem_univ (0 : Fin 1))
      have hval : U.nomPV 0 + U.devPV 0 = 2 := by simp [U]; norm_num
      linarith
    rw [h1, h2, max_self]
  let s₀ : AroBigMDspSol (Fin 1) (Fin 0) 1 (Fin 1) := {
    dual := {
      a := 0, b := 0, c := 0, d := 0, e := 0, f := 0, gMin := 0, gMax := 0,
      hMin := 0, hMax := 0, iDual := 0, j := 0, kMin := 0, kMax := 0, lDual := 0, mDual := 0,
      nMin := 0, nMax := 0 }
    choice := ⟨0, 0, 0, 0⟩, aPlus := 0, aMinus := 0, iPlus := 0, iMinus := 0 }
  have hs₀ : IsAroBigMDspFeasible G 1 0 (primalBigMBound U (by decide)) s₀ := by
    rw [hM, isAroBigMDspFeasible_iff]
    refine ⟨?_, ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
    · rw [aroDualFeasible_iff]
      refine ⟨fun _ _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
        fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
        fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
        fun _ _ ↦ le_rfl,
        fun _ _ ↦ by simp [G, s₀], fun _ _ ↦ by simp [G, s₀], fun _ _ ↦ by simp [G, s₀],
        fun _ _ ↦ by simp [s₀], fun _ _ ↦ by split_ifs <;> simp [s₀],
        fun _ _ ↦ by simp [s₀], fun _ _ ↦ by simp [s₀], fun _ _ ↦ by simp [s₀],
        fun _ _ ↦ by simp [s₀], fun _ _ ↦ by simp [s₀]⟩
    · rw [isBudgetedBinaryChoice_iff]
      exact ⟨fun _ ↦ Optimization.isBinary_zero, fun _ ↦ Optimization.isBinary_zero,
        fun _ _ ↦ Optimization.isBinary_zero, fun _ _ ↦ Optimization.isBinary_zero,
        fun _ ↦ by simp [s₀], fun _ _ ↦ by simp [s₀], by simp [s₀], fun _ ↦ by simp [s₀]⟩
    · exact (isBigMLinearized_iff_eq_mul Optimization.isBinary_zero Optimization.isBinary_zero
        (by simp [s₀])).mpr ⟨by simp [s₀], by simp [s₀]⟩
    · exact (isBigMLinearized_iff_eq_mul Optimization.isBinary_zero Optimization.isBinary_zero
        (by simp [s₀])).mpr ⟨by simp [s₀], by simp [s₀]⟩
  have hSupLe : sSup ((aroBigMDspObj G U x w ·) ''
      {s | IsAroBigMDspFeasible G 1 0 (primalBigMBound U (by decide)) s}) ≤ 4 := by
    refine csSup_le ⟨_, s₀, hs₀, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [Set.mem_ofPred_eq] at hs
    dsimp only
    obtain ⟨hObj, hBdd⟩ := aroBigMDspObj_eq_aroDualObj G U 1 0
      (primalBigMBound U (by decide)) x w s hs
    rw [hObj, aroDualObj_apply, Fin.sum_univ_one, Fin.sum_univ_one]
    have hDualFeas := ((isAroBigMDspFeasible_iff _ _ _ _ _).mp hs).1
    rw [aroDualFeasible_iff] at hDualFeas
    have huMem := realizeBinaryUnc_mem_decomposedBudgetedSet hPL hPV
      ((isAroBigMDspFeasible_iff _ _ _ _ _).mp hs).2.1
    rw [mem_decomposedBudgetedSet_iff, mem_decomposedLoadSet_iff] at huMem
    have hPl0 : 0 ≤ (realizeBinaryUnc U s.choice).pl 0 0 := huMem.1.1 0 0
    have hPl2 : (realizeBinaryUnc U s.choice).pl 0 0 ≤ 2 := by
      have h := (abs_le.mp (huMem.1.2.1 0 0)).2
      have hval : U.nomPL 0 0 = 1 ∧ U.devPL 0 0 = 1 := by simp [U]
      linarith
    have haAbs : |s.dual.a 0 0| ≤ 2 := hM ▸ hBdd.1 0 0
    have haNeg : -(realizeBinaryUnc U s.choice).pl 0 0 * s.dual.a 0 0 ≤ 4 := by
      have h1 : -((realizeBinaryUnc U s.choice).pl 0 0 * s.dual.a 0 0) ≤
          |(realizeBinaryUnc U s.choice).pl 0 0 * s.dual.a 0 0| := neg_le_abs _
      rw [abs_mul, abs_of_nonneg hPl0] at h1
      nlinarith
    have hf0 : s.dual.f 0 0 ≤ 0 := hDualFeas.2.1 0 0
    have hhEq : s.dual.hMin 0 0 + s.dual.hMax 0 0 = 0 := by
      simpa using hDualFeas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 0
    rw [Finset.sum_eq_zero (fun l _ ↦ Fin.elim0 l)]
    simp only [G, x, w, Matrix.cons_val_zero, zero_mul, sub_zero, one_mul, mul_zero, add_zero,
      Finset.sum_const, smul_zero, ↓reduceDIte, Nat.lt_one_iff, pos_of_gt, sub_self]
    linarith
  let uMax : UncertaintyPoint (Fin 1) 1 := ⟨![![2]], ![1]⟩
  have huMax : uMax ∈ decomposedBudgetedSet U (1 : ℝ) (0 : ℝ) := by
    rw [mem_decomposedBudgetedSet_iff, mem_decomposedLoadSet_iff, mem_decomposedPvSet_iff]
    refine ⟨⟨fun i t ↦ by fin_cases i; fin_cases t; norm_num [uMax],
        fun i t ↦ by fin_cases i; fin_cases t; simp [uMax, U]; norm_num,
        fun i ↦ by fin_cases i; simp [uMax, U]; norm_num⟩,
      ⟨fun t ↦ by fin_cases t; norm_num [uMax],
        fun t ↦ by fin_cases t; simp [uMax, U],
        by simp [uMax, U]⟩⟩
  have hRecGe : 200 ≤ aroLpRecourse G U 1 0 x w := by
    have hCost : ∀ y : DispatchSchedule (Fin 1) (Fin 0) 1,
        IsContinuousDispatchFeasible (G.withLoadsAndPv uMax.pl uMax.pv) x y → y.w = w →
        totalOpCost (G.withLoadsAndPv uMax.pl uMax.pv) y = 200 := by
      intro y hy _
      rw [isContinuousDispatchFeasible_iff] at hy
      rcases hy with ⟨hp, -, -, -, -, -, -, -, -, hpv, -, -, -, hch, hds, -, -, hpv0, hch0, hds0,
        -, _⟩
      have hpvEq : y.pv 0 0 = 0 := by
        have h1 := hpv 0 0; have h2 := hpv0 0 0
        simp only [DistributionGrid.withLoadsAndPv_pvAvail, x, Matrix.cons_val_zero, mul_zero] at h1
        linarith
      have hchEq : y.ch 0 0 = 0 := by
        have h1 := hch 0 0; have h2 := hch0 0 0
        simp only [G, DistributionGrid.withLoadsAndPv_maxBatPower, zero_mul] at h1; linarith
      have hdsEq : y.ds 0 0 = 0 := by
        have h1 := hds 0 0; have h2 := hds0 0 0
        simp only [G, DistributionGrid.withLoadsAndPv_maxBatPower, zero_mul, sub_zero] at h1
        linarith
      have hpgEq : y.pg 0 0 = 2 := by
        have h := hp 0 0
        rw [Finset.sum_eq_zero (fun l _ ↦ Fin.elim0 l),
          Finset.sum_eq_zero (fun l _ ↦ Fin.elim0 l)] at h
        simp only [netActiveInj_apply, DistributionGrid.withLoadsAndPv_loadP, hpvEq, hchEq, hdsEq,
          uMax, Matrix.cons_val_zero] at h
        linarith
      rw [totalOpCost_eq, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [slotOpCost_apply, DistributionGrid.withLoadsAndPv_gridPrice,
        DistributionGrid.withLoadsAndPv_pvOpCost, DistributionGrid.withLoadsAndPv_batOpCost, G,
        hpgEq, hpvEq, hdsEq, Matrix.cons_val_zero, mul_zero, add_zero]
      norm_num
    have hLpGe : 200 ≤ lpRecourse (G.withLoadsAndPv uMax.pl uMax.pv) x w :=
      le_lpRecourse (hFeas uMax huMax) fun y hy hyw ↦ (hCost y hy hyw).ge
    rw [aroLpRecourse_apply]
    exact hLpGe.trans (le_csSup (bddAbove_aroLpRecourse_image G U 1 0 x w) ⟨uMax, huMax, rfl⟩)
  exact ⟨G, U, x, w, hPL, hPV, hx, hFeas, by linarith⟩

end BigMAndAppendixBErrata

end Papers.arxiv_2503_17839
